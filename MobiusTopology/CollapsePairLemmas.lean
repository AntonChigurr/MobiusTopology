import MobiusTopology.CollapseFiltration
/-!
# Sequential Pair and Indexed Face Lemmas

These six declarations are extracted verbatim from
SequentialCollapses.lean. No proof body has been changed.
-/

namespace MobiusTopology

/-- A canonical collapse pair remains free
    at stage k, provided both faces survive. -/
theorem stage_pair_collapse_of_survives
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) (hk : k < n)
    (hσ : IsFaceAfterStage n hn k
      ((triangleAt n hn ⟨k, hk⟩) :
        Set (Vertex n)))
    (hτ : IsFaceAfterStage n hn k
      ((squareAt n hn ⟨k, hk⟩) :
        Set (Vertex n))) :
    IsElementaryCollapsePair n
      (stageComplex n hn k)
      (triangleAt n hn ⟨k, hk⟩)
      (squareAt n hn ⟨k, hk⟩) := by
  let σ : Finset (Vertex n) :=
    triangleAt n hn ⟨k, hk⟩
  let τ : Finset (Vertex n) :=
    squareAt n hn ⟨k, hk⟩
  have hp : IsDualCollapsePair n σ τ :=
    squareAt_is_collapse_pair n hn ⟨k, hk⟩
  change
    IsDualFace n (σ : Set (Vertex n)) ∧
    IsDualFace n (τ : Set (Vertex n)) ∧
    σ.Nonempty ∧
    σ ⊂ τ ∧
    τ.card = σ.card + 1 ∧
    (∀ ρ : Set (Vertex n),
      IsDualFace n ρ →
      (σ : Set (Vertex n)) ⊆ ρ →
      ρ = (σ : Set (Vertex n)) ∨
      ρ = (τ : Set (Vertex n))) at hp
  rcases hp with
    ⟨_, _, hne, hsub, hcard, hunique⟩
  change
    IsFaceAfterStage n hn k
      (σ : Set (Vertex n)) ∧
    IsFaceAfterStage n hn k
      (τ : Set (Vertex n)) ∧
    σ.Nonempty ∧
    σ ⊂ τ ∧
    τ.card = σ.card + 1 ∧
    (∀ ρ : Set (Vertex n),
      IsFaceAfterStage n hn k ρ →
      (σ : Set (Vertex n)) ⊆ ρ →
      ρ = (σ : Set (Vertex n)) ∨
      ρ = (τ : Set (Vertex n)))
  refine ⟨hσ, hτ, hne, hsub, hcard, ?_⟩
  intro ρ hρ hsubset
  exact hunique ρ hρ.1 hsubset

/-- Injectivity of the indexed face families
    and separation of their dimensions imply
    that every indexed pair is free at its stage. -/
theorem stage_pair_collapse_of_distinct
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) (hk : k < n)
    (htri_inj :
      Function.Injective
        (fun i : Fin n =>
          ((triangleAt n hn i) : Set (Vertex n))))
    (hsq_inj :
      Function.Injective
        (fun i : Fin n =>
          ((squareAt n hn i) : Set (Vertex n))))
    (hcross :
      ∀ i j : Fin n,
        ((triangleAt n hn i) : Set (Vertex n)) ≠
        ((squareAt n hn j) : Set (Vertex n))) :
    IsElementaryCollapsePair n
      (stageComplex n hn k)
      (triangleAt n hn ⟨k, hk⟩)
      (squareAt n hn ⟨k, hk⟩) := by
  let j : Fin n := ⟨k, hk⟩
  have hj_ne (i : Fin n) (hik : i.val < k) :
      j ≠ i := by
    intro h
    have hv : k = i.val :=
      congrArg Fin.val h
    omega
  have hσ :
      IsFaceAfterStage n hn k
        ((triangleAt n hn j) : Set (Vertex n)) := by
    constructor
    · exact triangleAt_is_dual_face n hn j
    · intro i hik
      constructor
      · intro heq
        exact hj_ne i hik (htri_inj heq)
      · exact hcross j i
  have hτ :
      IsFaceAfterStage n hn k
        ((squareAt n hn j) : Set (Vertex n)) := by
    constructor
    · exact squareAt_is_dual_face n hn j
    · intro i hik
      constructor
      · intro heq
        exact (hcross i j) heq.symm
      · intro heq
        exact hj_ne i hik (hsq_inj heq)
  exact stage_pair_collapse_of_survives
    n hn k hk hσ hτ

/-- All indexed triangles have equal
    cardinality, since they are rotations
    of the same canonical triangle. -/
theorem triangleAt_card_eq
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n) :
    (triangleAt n hn i).card =
    (triangleAt n hn j).card := by
  let σ : Finset (Vertex n) :=
    {squareIndexVertex n hn 0,
     squareIndexVertex n hn 1,
     squareIndexVertex n hn (n + 1)}
  have hi :
      σ.image (squareRotation n hn i) =
        triangleAt n hn i := by
    simpa only [σ] using
      (squareRotation_triangle_image n hn i)
  have hj :
      σ.image (squareRotation n hn j) =
        triangleAt n hn j := by
    simpa only [σ] using
      (squareRotation_triangle_image n hn j)
  rw [← hi, ← hj]
  rw [Finset.card_image_of_injective σ
        (squareRotation n hn i).injective,
      Finset.card_image_of_injective σ
        (squareRotation n hn j).injective]

/-- No indexed triangle equals any indexed square. -/
theorem triangleAt_ne_squareAt
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n) :
    ((triangleAt n hn i) : Set (Vertex n)) ≠
    ((squareAt n hn j) : Set (Vertex n)) := by
  intro heq
  have hfin :
      triangleAt n hn i =
      squareAt n hn j :=
    Finset.coe_inj.mp heq
  have hcard :
      (triangleAt n hn i).card =
      (squareAt n hn j).card :=
    congrArg Finset.card hfin
  have htri :
      (triangleAt n hn i).card =
      (triangleAt n hn j).card :=
    triangleAt_card_eq n hn i j
  have hstep :
      (squareAt n hn j).card =
      (triangleAt n hn j).card + 1 :=
    (triangleAt_squareAt_card_step n hn j).2
  omega

/-- Equal indexed triangles have equal
    uniquely determined square cofaces. -/
theorem triangleAt_eq_implies_squareAt_eq
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n)
    (heq :
      triangleAt n hn i =
      triangleAt n hn j) :
    squareAt n hn i =
    squareAt n hn j := by
  have hsubset :
      ((triangleAt n hn i) : Set (Vertex n)) ⊆
      ((squareAt n hn j) : Set (Vertex n)) := by
    intro v hv
    have hvj : v ∈ triangleAt n hn j := by
      change v ∈ triangleAt n hn i at hv
      rw [heq] at hv
      exact hv
    exact (triangleAt_subset_squareAt n hn j) hvj
  have hunique :=
    triangleAt_unique_coface
      n hn i
      ((squareAt n hn j) : Set (Vertex n))
      (squareAt_is_dual_face n hn j)
      hsubset
  rcases hunique with hbad | hgood
  · exact False.elim
      ((triangleAt_ne_squareAt n hn i j)
        hbad.symm)
  · exact Finset.coe_inj.mp hgood.symm

/-- Injectivity of indexed squares implies
    injectivity of indexed triangles. -/
theorem triangleAt_injective_of_squareAt_injective
    (n : ℕ) (hn : n ≥ 4)
    (hsq :
      Function.Injective
        (fun i : Fin n => squareAt n hn i)) :
    Function.Injective
      (fun i : Fin n => triangleAt n hn i) := by
  intro i j hij
  apply hsq
  exact triangleAt_eq_implies_squareAt_eq
    n hn i j hij

end MobiusTopology
