import MobiusTopology.TerminalStage6VertexTraceFinal
import MobiusTopology.CollapseChainHomotopyEquiv
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Stage 7 — Alexander duality, accelerated verified entry point

This module deliberately separates three mathematical statements:

1. The *Alexander dual* of the 3-cut complex is homotopy equivalent to
   the bouquet of circles constructed in Stage 6. This follows by composing
   the independently certified collapse-chain homotopy equivalence with
   the result of Stage 6.
2. The original 3-cut complex contains every face with at most three
   vertices. This follows from the established four-vertex bound for
   the Alexander dual, and supplies its complete 2-skeleton.
3. The actual homological Alexander duality and the homological Whitehead /
   Hurewicz steps are NOT yet formalized here. The two preceding facts DO NOT
   on their own prove a bouquet-of-higher-dimensional-spheres equivalence.

No `sorry`, `admit`, or extra axioms. Compile in the user's Lake project.
-/

namespace MobiusTopology

/-! ## 1. The real dual complex, not merely the terminal graph. -/

/-- The original combinatorial Alexander dual has the verified homotopy
    type of the terminal bouquet of circles. This is a genuine composition
    of two already constructed `ContinuousMap.HomotopyEquiv`s. -/
noncomputable def terminalStage7_dual_bouquet_homotopyEquiv
    (n : ℕ) (hn : n ≥ 4) :
    ContinuousMap.HomotopyEquiv
      (RealizedComplex n (mobiusDualComplex n))
      (terminalBouquetSpace n hn) :=
  (fifthStage_dual_graph_realization_homotopyEquiv n hn).trans
    (terminalStage6HomotopyEquiv_complete n hn)

/-- Existential form of the fully unconditional result for the dual. -/
theorem terminalStage7_dual_bouquet_equivalent
    (n : ℕ) (hn : n ≥ 4) :
    Nonempty
      (ContinuousMap.HomotopyEquiv
        (RealizedComplex n (mobiusDualComplex n))
        (terminalBouquetSpace n hn)) :=
  ⟨terminalStage7_dual_bouquet_homotopyEquiv n hn⟩

/-! ## 2. The face-level Alexander duality identity. -/

/-- The dual complex is *by definition* the combinatorial Alexander dual
    of the 3-cut complex. This is NOT the homological Alexander-duality theorem. -/
theorem terminalStage7_dual_face_iff_not_cut_complement
    (n : ℕ) (hn : n ≥ 4)
    (s : Set (Vertex n)) :
    (mobiusDualComplex n).IsFace s ↔
      ¬ (mobiusCutComplex n hn).IsFace sᶜ := by
  rfl

/-- The converse face-level formula, using double complementation
    and classical double-negation elimination. -/
theorem terminalStage7_cut_face_iff_not_dual_complement
    (n : ℕ) (hn : n ≥ 4)
    (s : Set (Vertex n)) :
    (mobiusCutComplex n hn).IsFace s ↔
      ¬ (mobiusDualComplex n).IsFace sᶜ := by
  change IsCutFace n s ↔ ¬ IsDualFace n sᶜ
  unfold IsDualFace
  simp only [compl_compl, not_not]

/-! ## 3. The full 2-skeleton of the original 3-cut complex. -/

/-- A finite face with at most three vertices cannot be missing from the
    original cut complex: its complementary set has at least five vertices,
    but the dual complex has no face with more than four vertices. -/
theorem terminalStage7_cut_has_every_small_face
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) (hs : s.card ≤ 3) :
    (mobiusCutComplex n hn).IsFace (s : Set (Vertex n)) := by
  classical
  by_contra hnot
  let t : Finset (Vertex n) := Finset.univ \ s
  have ht_set : (t : Set (Vertex n)) = (s : Set (Vertex n))ᶜ := by
    ext v
    simp [t]
  have hdual : IsDualFace n (t : Set (Vertex n)) := by
    rw [ht_set]
    change ¬ IsCutFace n ((s : Set (Vertex n))ᶜ)ᶜ
    rw [compl_compl]
    exact hnot
  have hbound : t.card ≤ 4 :=
    dual_face_card_le_four n hn t hdual
  have htcard : t.card = 2 * n - s.card := by
    dsimp [t]
    rw [Finset.card_univ_sdiff]
    simp only [Vertex, Fintype.card_fin]
  have hn8 : 8 ≤ 2 * n := by omega
  omega

/-- A uniform, n-parametric certificate for the complete 2-skeleton.
    This is a fact about the ACTUAL cut complex, not a toy predicate. -/
theorem terminalStage7_cut_full_two_skeleton
    (n : ℕ) (hn : n ≥ 4) :
    ∀ s : Finset (Vertex n), s.card ≤ 3 →
      (mobiusCutComplex n hn).IsFace (s : Set (Vertex n)) := by
  intro s hs
  exact terminalStage7_cut_has_every_small_face n hn s hs

/-! ## 4. Generic finite Alexander duality at the face level.
    This involution is algebraic, not a statement about homology. -/

/-- Combinatorial Alexander dual on finite face predicates. -/
def terminalStage7_finsetDual
    {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V → Prop) (s : Finset V) : Prop :=
  ¬ K (Finset.univ \ s)

/-- Taking combinatorial Alexander dual twice recovers the original
    face predicate, by finite-set double complementation. -/
theorem terminalStage7_finsetDual_involution
    {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V → Prop) (s : Finset V) :
    terminalStage7_finsetDual (terminalStage7_finsetDual K) s ↔ K s := by
  classical
  have hcompl :
      (Finset.univ \ (Finset.univ \ s)) = s := by
    ext x
    simp
  change (¬ ¬ K (Finset.univ \ (Finset.univ \ s))) ↔ K s
  rw [hcompl]
  exact not_not

/-- A downward-closed finite complex has a downward-closed
    combinatorial Alexander dual. -/
theorem terminalStage7_finsetDual_downward
    {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V → Prop)
    (hclosed : ∀ s t : Finset V, t ⊆ s → K s → K t)
    (s t : Finset V) (hts : t ⊆ s)
    (hs : terminalStage7_finsetDual K s) :
    terminalStage7_finsetDual K t := by
  unfold terminalStage7_finsetDual at hs ⊢
  intro hKt
  apply hs
  apply hclosed (Finset.univ \ t) (Finset.univ \ s) _ hKt
  intro v hv
  have hvs : v ∉ s := (Finset.mem_sdiff.mp hv).2
  have hvt : v ∉ t := by
    intro hmem
    exact hvs (hts hmem)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvt⟩

/-! ## 5. Diagnostic checks: only the dual half is presently closed. -/

#check fifthStage_dual_graph_realization_homotopyEquiv
#check terminalStage6HomotopyEquiv_complete
#check terminalStage7_dual_bouquet_homotopyEquiv
#check terminalStage7_dual_bouquet_equivalent
#check terminalStage7_dual_face_iff_not_cut_complement
#check terminalStage7_cut_face_iff_not_dual_complement
#check terminalStage7_cut_full_two_skeleton
#check terminalStage7_finsetDual_involution
#check terminalStage7_finsetDual_downward

#print axioms terminalStage7_dual_bouquet_homotopyEquiv
#print axioms terminalStage7_cut_full_two_skeleton
#print axioms terminalStage7_finsetDual_involution
#print axioms terminalStage7_finsetDual_downward

end MobiusTopology
