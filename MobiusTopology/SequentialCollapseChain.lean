import MobiusTopology.SequentialSquareIndex

/-!
# Elementary Collapse Chain and Final Stage

Eleven declarations extracted verbatim from SequentialCollapses.lean.
All theorem statements and proof bodies are unchanged.
-/

namespace MobiusTopology

/-- Every canonical triangle-square pair is
    an elementary collapse pair at its stage. -/
theorem stage_pair_is_collapse_pair
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) (hk : k < n) :
    IsElementaryCollapsePair n
      (stageComplex n hn k)
      (triangleAt n hn ⟨k, hk⟩)
      (squareAt n hn ⟨k, hk⟩) := by
  have hsq :
      Function.Injective
        (fun i : Fin n => squareAt n hn i) :=
    squareAt_injective n hn
  have htri :
      Function.Injective
        (fun i : Fin n => triangleAt n hn i) :=
    triangleAt_injective_of_squareAt_injective
      n hn hsq
  apply stage_pair_collapse_of_distinct
    n hn k hk
  · intro i j hij
    apply htri
    exact Finset.coe_inj.mp hij
  · intro i j hij
    apply hsq
    exact Finset.coe_inj.mp hij
  · intro i j
    exact triangleAt_ne_squareAt n hn i j

/-- The elementary collapse at stage k
    produces exactly the faces of stage k+1. -/
theorem stage_succ_iff_collapsed
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) (hk : k < n)
    (s : Set (Vertex n)) :
    (collapsedComplex n
      (stageComplex n hn k)
      (triangleAt n hn ⟨k, hk⟩)
      (squareAt n hn ⟨k, hk⟩)
      (stage_pair_is_collapse_pair n hn k hk)
    ).IsFace s ↔
    (stageComplex n hn (k + 1)).IsFace s := by
  change
    (IsFaceAfterStage n hn k s ∧
      s ≠
        ((triangleAt n hn ⟨k, hk⟩) :
          Set (Vertex n)) ∧
      s ≠
        ((squareAt n hn ⟨k, hk⟩) :
          Set (Vertex n))) ↔
    IsFaceAfterStage n hn (k + 1) s
  exact (stage_succ_iff n hn k hk s).symm

/-- Two simplicial complexes are equal
    if they contain exactly the same faces. -/
private theorem cutComplex_eq_of_faces
    {n : ℕ}
    (K L : CutComplex n)
    (h : ∀ s : Set (Vertex n),
      K.IsFace s ↔ L.IsFace s) :
    K = L := by
  cases K with
  | mk f hf hd =>
    cases L with
    | mk g hg he =>
      have hfg : f = g := by
        funext s
        exact propext (h s)
      cases hfg
      rfl

/-- Each elementary collapse produces
    exactly the next stage complex. -/
theorem stage_succ_eq_collapsed
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) (hk : k < n) :
    collapsedComplex n
      (stageComplex n hn k)
      (triangleAt n hn ⟨k, hk⟩)
      (squareAt n hn ⟨k, hk⟩)
      (stage_pair_is_collapse_pair n hn k hk)
    =
    stageComplex n hn (k + 1) := by
  apply cutComplex_eq_of_faces
  intro s
  exact stage_succ_iff_collapsed n hn k hk s

/-- The initial stage is exactly
    the original Mobius dual complex. -/
theorem stage_zero_eq_dual
    (n : ℕ) (hn : n ≥ 4) :
    stageComplex n hn 0 =
      mobiusDualComplex n := by
  apply cutComplex_eq_of_faces
  intro s
  change
    IsFaceAfterStage n hn 0 s ↔
    IsDualFace n s
  exact stage_zero_iff n hn s

/-- K collapses to L by one
    elementary simplicial collapse. -/
def OneStepCollapse
    (n : ℕ)
    (K L : CutComplex n) : Prop :=
  ∃ (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ),
    collapsedComplex n K σ τ hp = L

/-- Every consecutive pair of stages is
    related by one elementary collapse. -/
theorem stage_one_step_collapse
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) (hk : k < n) :
    OneStepCollapse n
      (stageComplex n hn k)
      (stageComplex n hn (k + 1)) := by
  refine ⟨
    triangleAt n hn ⟨k, hk⟩,
    squareAt n hn ⟨k, hk⟩,
    stage_pair_is_collapse_pair n hn k hk,
    ?_
  ⟩
  exact stage_succ_eq_collapsed n hn k hk

/-- The Mobius dual complex collapses to
    the final stage through finitely many
    elementary simplicial collapses. -/
theorem stage_collapse_chain
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (mobiusDualComplex n)
      (stageComplex n hn n) := by
  have hchain :
      ∀ k : ℕ, k ≤ n →
        Relation.ReflTransGen (OneStepCollapse n)
          (stageComplex n hn 0)
          (stageComplex n hn k) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact Relation.ReflTransGen.refl
    | succ k ih =>
        intro hk
        have hkn : k < n := by
          omega
        exact Relation.ReflTransGen.tail
          (ih (by omega))
          (stage_one_step_collapse n hn k hkn)
  rw [← stage_zero_eq_dual n hn]
  exact hchain n le_rfl

/-- Characterization of all surviving faces
    after the complete collapse sequence. -/
theorem final_stage_iff
    (n : ℕ) (hn : n ≥ 4)
    (s : Set (Vertex n)) :
    (stageComplex n hn n).IsFace s ↔
      IsDualFace n s ∧
      ∀ i : Fin n,
        s ≠ ((triangleAt n hn i) :
          Set (Vertex n)) ∧
        s ≠ ((squareAt n hn i) :
          Set (Vertex n)) := by
  constructor
  · intro hs
    rcases hs with ⟨hdual, havoid⟩
    constructor
    · exact hdual
    · intro i
      exact havoid i i.isLt
  · intro hs
    rcases hs with ⟨hdual, havoid⟩
    constructor
    · exact hdual
    · intro i hi
      exact havoid i

/-- None of the canonical collapse faces
    survives in the final stage. -/
theorem final_stage_no_canonical_pairs
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    ¬ (stageComplex n hn n).IsFace
        ((triangleAt n hn i) : Set (Vertex n)) ∧
    ¬ (stageComplex n hn n).IsFace
        ((squareAt n hn i) : Set (Vertex n)) := by
  constructor
  · intro h
    have havoid :=
      ((final_stage_iff n hn
        ((triangleAt n hn i) :
          Set (Vertex n))).mp h).2 i
    exact havoid.1 rfl
  · intro h
    have havoid :=
      ((final_stage_iff n hn
        ((squareAt n hn i) :
          Set (Vertex n))).mp h).2 i
    exact havoid.2 rfl

/-- If every four-vertex dual face is an indexed
    square, no four-vertex face survives. -/
theorem final_stage_no_four_of_classification
    (n : ℕ) (hn : n ≥ 4)
    (hclass :
      ∀ s : Finset (Vertex n),
        IsDualFace n (s : Set (Vertex n)) →
        s.card = 4 →
        ∃ i : Fin n, s = squareAt n hn i)
    (s : Finset (Vertex n))
    (hs :
      (stageComplex n hn n).IsFace
        (s : Set (Vertex n))) :
    s.card ≠ 4 := by
  intro hcard
  have hdual :
      IsDualFace n (s : Set (Vertex n)) :=
    ((final_stage_iff n hn
      (s : Set (Vertex n))).mp hs).1
  obtain ⟨i, hi⟩ := hclass s hdual hcard
  have hstay :
      (stageComplex n hn n).IsFace
        ((squareAt n hn i) :
          Set (Vertex n)) := by
    simpa only [hi] using hs
  exact
    (final_stage_no_canonical_pairs n hn i).2
      hstay

end MobiusTopology
