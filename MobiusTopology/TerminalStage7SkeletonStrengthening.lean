import MobiusTopology.TerminalStage7AlexanderDuality

/-!
# Stage 7: maximal guaranteed skeleton of the 3-cut complex

The Alexander dual is already proved to have no faces with more than
four vertices. Its finite Alexander-duality definition therefore gives
more than the complete two-skeleton from the preceding file:

For n ≥ 4, EVERY set of at most 2*n-5 vertices is a cut-complex face.
Equivalently, every missing face has at least 2*n-4 vertices.

This is a genuine combinatorial theorem about the original cut complex.
It is a useful input for connectivity, Hurewicz and Whitehead arguments,
BUT it is NOT a proof of homological Alexander duality or of connectivity.

The code introduces no new axioms, sorry, admit, or assumed data.
-/

namespace MobiusTopology

/-- Strengthening: the original 3-cut complex contains the complete
    (2*n-6)-skeleton (dimension of a face is its number of vertices minus 1).
    The key input is the existing theorem `dual_face_card_le_four`. -/
theorem terminalStage7_cut_contains_large_skeleton
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) (hs : s.card ≤ 2 * n - 5) :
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
    change ¬ IsCutFace n (s : Set (Vertex n)) at hnot
    simpa using hnot
  have hbound : t.card ≤ 4 :=
    dual_face_card_le_four n hn t hdual
  have htcard : t.card = 2 * n - s.card := by
    dsimp [t]
    rw [Finset.card_univ_sdiff]
    simp only [Vertex, Fintype.card_fin]
  omega

/-- Contrapositive: a missing cut-complex face must have at least
    2*n-4 vertices. -/
theorem terminalStage7_missing_cut_face_card_lower_bound
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n))
    (hs : ¬ (mobiusCutComplex n hn).IsFace (s : Set (Vertex n))) :
    2 * n - 4 ≤ s.card := by
  by_contra hlt
  have hsmall : s.card ≤ 2 * n - 5 := by omega
  exact hs (terminalStage7_cut_contains_large_skeleton n hn s hsmall)

/-- Version without an explicit face argument, suitable for a connectivity
    theorem about the full lower skeleton. -/
theorem terminalStage7_cut_lower_skeleton_universal
    (n : ℕ) (hn : n ≥ 4) :
    ∀ s : Finset (Vertex n), s.card ≤ 2 * n - 5 →
      (mobiusCutComplex n hn).IsFace (s : Set (Vertex n)) := by
  intro s hs
  exact terminalStage7_cut_contains_large_skeleton n hn s hs

/-- Recovery of the previous two-skeleton statement from the stronger
    bound, as a consistency check for all n ≥ 4. -/
theorem terminalStage7_cut_two_skeleton_from_bound
    (n : ℕ) (hn : n ≥ 4) :
    ∀ s : Finset (Vertex n), s.card ≤ 3 →
      (mobiusCutComplex n hn).IsFace (s : Set (Vertex n)) := by
  intro s hs
  apply terminalStage7_cut_contains_large_skeleton n hn
  omega

#check terminalStage7_cut_contains_large_skeleton
#check terminalStage7_missing_cut_face_card_lower_bound
#check terminalStage7_cut_lower_skeleton_universal
#check terminalStage7_cut_two_skeleton_from_bound

#print axioms terminalStage7_cut_contains_large_skeleton
#print axioms terminalStage7_missing_cut_face_card_lower_bound

end MobiusTopology
