import MobiusTopology.RimCollapseSequence

/-!
# Exact triangle count after the rim chain
Theorems and proof bodies were transferred unchanged from the submitted
`RimCollapseCandidates_completed.lean`.
-/

namespace MobiusTopology

/-- A removed three-vertex face is exactly
    one of the selected rim triangles. -/
theorem secondStageFourthRimRemoved_card_three_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hc : u.card = 3) :
    u ∈ secondStageFourthRimRemoved
      n hn Finset.univ ↔
    u ∈ secondStageFourthRimTriangles n hn := by
  classical
  constructor
  · intro h
    obtain ⟨i, _, heq⟩ :=
      (mem_secondStageFourthRimRemoved_iff
        n hn Finset.univ u).mp h
    rcases heq with hedge | htriangle
    · have htwo :=
        secondStageFourthRimEdge_card_two n hn i
      rw [← hedge] at htwo
      omega
    · unfold secondStageFourthRimTriangles
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_univ i, htriangle.symm⟩
  · intro h
    unfold secondStageFourthRimTriangles at h
    obtain ⟨i, _, heq⟩ :=
      Finset.mem_image.mp h
    apply
      (mem_secondStageFourthRimRemoved_iff
        n hn Finset.univ u).2
    exact ⟨i, Finset.mem_univ i, Or.inr heq.symm⟩

/-- The remaining triangles after
    all indexed rim collapses. -/
noncomputable def secondStageFourthRimRemainingTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  secondStageThirdCycleFinalTriangles n hn \
    secondStageFourthRimTriangles n hn

/-- Exact membership in the remaining
    triangle family after rim collapses. -/
theorem mem_secondStageFourthRimRemainingTriangles_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    u ∈ secondStageFourthRimRemainingTriangles n hn ↔
      u.card = 3 ∧
      (secondStageFourthRimAfter
        n hn Finset.univ).IsFace
          (u : Set (Vertex n)) := by
  classical
  unfold secondStageFourthRimRemainingTriangles
  constructor
  · intro h
    obtain ⟨hbefore, hnot⟩ :=
      Finset.mem_sdiff.mp h
    obtain ⟨hc, hf⟩ :=
      (mem_secondStageThirdCycleFinalTriangles_iff
        n hn u).mp hbefore
    refine ⟨hc, ?_⟩
    apply
      (secondStageFourthRimAfter_isFace_iff
        n hn Finset.univ u).2
    refine ⟨hf, ?_⟩
    intro hr
    exact hnot
      ((secondStageFourthRimRemoved_card_three_iff
        n hn u hc).mp hr)
  · rintro ⟨hc, hf⟩
    obtain ⟨hbefore, hnot⟩ :=
      (secondStageFourthRimAfter_isFace_iff
        n hn Finset.univ u).mp hf
    apply Finset.mem_sdiff.mpr
    constructor
    · exact
        (mem_secondStageThirdCycleFinalTriangles_iff
          n hn u).2 ⟨hc, hbefore⟩
    · intro himage
      exact hnot
        ((secondStageFourthRimRemoved_card_three_iff
          n hn u hc).mpr himage)

/-- Exactly 2n triangles remain after
    the complete indexed rim family. -/
theorem secondStageFourthRimRemainingTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFourthRimRemainingTriangles
      n hn).card = 2 * n := by
  classical
  unfold secondStageFourthRimRemainingTriangles
  have hcount :=
    Finset.card_sdiff_add_card_eq_card
      (secondStageFourthRimTriangles_subset_final
        n hn)
  rw [
    secondStageFourthRimTriangles_card n hn,
    secondStageThirdCycleFinalTriangles_card n hn
  ] at hcount
  omega

end MobiusTopology
