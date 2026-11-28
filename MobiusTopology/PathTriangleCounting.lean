import MobiusTopology.PathCollapseChain

/-!
# Remaining triangles after the indexed path collapses

Extracted from `SecondStageCollapses.lean` lines 1499-1784.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- All three-vertex faces after
    the first n second-stage collapses. -/
noncomputable def secondStageFinalTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    ((Finset.univ : Finset (Vertex n)).powersetCard 3).filter
      (fun u =>
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)))

/-- The actual final triangles are exactly
    the previously counted remaining ones. -/
theorem secondStageFinalTriangles_eq_remaining
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFinalTriangles n hn =
      secondStageRemainingTriangles n hn := by
  classical
  ext u
  simp only [
    secondStageFinalTriangles,
    Finset.mem_filter,
    Finset.mem_powersetCard,
    Finset.subset_univ,
    true_and,
    mem_secondStageRemainingTriangles_iff
  ]

/-- Exactly 4n three-vertex faces
    remain in the resulting complex. -/
theorem secondStageFinalTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFinalTriangles n hn).card =
      4 * n := by
  rw [secondStageFinalTriangles_eq_remaining n hn]
  exact secondStageRemainingTriangles_card n hn

/-- Every remaining triangle has a center
    in the Mobius ladder. -/
theorem secondStageFinalTriangles_has_center
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hu : u ∈ secondStageFinalTriangles n hn) :
    ∃ v : Vertex n,
      u ∈ mobiusCenteredTriples n v := by
  classical
  have hr :
      u ∈ secondStageRemainingTriangles n hn := by
    rw [← secondStageFinalTriangles_eq_remaining n hn]
    exact hu
  have hs :
      u ∈ survivingTriangles n hn :=
    (Finset.mem_sdiff.mp hr).1
  have hd :
      u ∈ dualTriangles n hn := by
    rw [dualTriangles_eq_surviving_union_canonical n hn]
    exact Finset.mem_union.mpr (Or.inl hs)
  have hc :
      u ∈ allMobiusCenteredTriples n := by
    rw [← dualTriangles_eq_allMobiusCenteredTriples n hn]
    exact hd
  exact
    (mem_allMobiusCenteredTriples_iff n u).mp hc

/-- Every remaining triangle has
    exactly one center. -/
theorem secondStageFinalTriangles_unique_center
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hu : u ∈ secondStageFinalTriangles n hn) :
    ∃! v : Vertex n,
      u ∈ mobiusCenteredTriples n v := by
  classical
  obtain ⟨v, hv⟩ :=
    secondStageFinalTriangles_has_center
      n hn u hu
  refine ⟨v, hv, ?_⟩
  intro w hw
  exact
    mobiusCenteredTriple_unique_center
      n hn w v u hw hv

/-- Remaining triangles with a fixed center. -/
noncomputable def secondStageCenteredRemaining
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    Finset (Finset (Vertex n)) :=
  (secondStageFinalTriangles n hn).filter
    (fun u => u ∈ mobiusCenteredTriples n v)

/-- Membership in the centered family. -/
theorem mem_secondStageCenteredRemaining_iff
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (u : Finset (Vertex n)) :
    u ∈ secondStageCenteredRemaining n hn v ↔
      u ∈ secondStageFinalTriangles n hn ∧
      u ∈ mobiusCenteredTriples n v := by
  simp [secondStageCenteredRemaining]

/-- All remaining triangles are covered
    by the centered families. -/
theorem secondStageFinalTriangles_eq_centered_union
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFinalTriangles n hn =
      (Finset.univ : Finset (Vertex n)).biUnion
        (secondStageCenteredRemaining n hn) := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨v, hv⟩ :=
      secondStageFinalTriangles_has_center
        n hn u hu
    apply Finset.mem_biUnion.mpr
    exact ⟨v, Finset.mem_univ v,
      (mem_secondStageCenteredRemaining_iff
        n hn v u).mpr ⟨hu, hv⟩⟩
  · intro hu
    obtain ⟨v, _, hv⟩ :=
      Finset.mem_biUnion.mp hu
    exact
      ((mem_secondStageCenteredRemaining_iff
        n hn v u).mp hv).1

/-- Different centers give disjoint
    families of remaining triangles. -/
theorem secondStageCenteredRemaining_disjoint
    (n : ℕ) (hn : n ≥ 4)
    (v w : Vertex n)
    (hvw : v ≠ w) :
    Disjoint
      (secondStageCenteredRemaining n hn v)
      (secondStageCenteredRemaining n hn w) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u huv huw
  have hv :=
    ((mem_secondStageCenteredRemaining_iff
      n hn v u).mp huv).2
  have hw :=
    ((mem_secondStageCenteredRemaining_iff
      n hn w u).mp huw).2
  exact hvw
    (mobiusCenteredTriple_unique_center
      n hn v w u hv hw)

/-- The total number of remaining triangles
    is the sum of the centered family sizes. -/
theorem secondStageCenteredRemaining_card_sum
    (n : ℕ) (hn : n ≥ 4) :
    (∑ v : Vertex n,
      (secondStageCenteredRemaining n hn v).card) =
        4 * n := by
  classical
  have hdisj :
      ((Finset.univ : Finset (Vertex n)) :
        Set (Vertex n)).PairwiseDisjoint
          (fun v =>
            secondStageCenteredRemaining n hn v) := by
    intro v _ w _ hvw
    exact secondStageCenteredRemaining_disjoint
      n hn v w hvw
  have hcount :
      (secondStageFinalTriangles n hn).card =
        ∑ v : Vertex n,
          (secondStageCenteredRemaining n hn v).card := by
    rw [secondStageFinalTriangles_eq_centered_union n hn]
    exact Finset.card_biUnion hdisj
  rw [secondStageFinalTriangles_card n hn] at hcount
  exact hcount.symm

/-- Remaining triples at a center are
    exactly its original centered triples,
    excluding both removed families. -/
theorem secondStageCenteredRemaining_eq_sdiff
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    secondStageCenteredRemaining n hn v =
      mobiusCenteredTriples n v \
        (canonicalTriangles n hn ∪
          secondStageRemovedTriangles n hn) := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨hfinal, hcenter⟩ :=
      (mem_secondStageCenteredRemaining_iff
        n hn v u).mp hu
    rw [secondStageFinalTriangles_eq_remaining n hn]
      at hfinal
    obtain ⟨hsurv, hnotRemoved⟩ :=
      Finset.mem_sdiff.mp hfinal
    have hnotCanon :
        u ∉ canonicalTriangles n hn := by
      intro hc
      exact
        (Finset.disjoint_left.mp
          (survivingTriangles_disjoint_canonicalTriangles
            n hn)) hsurv hc
    apply Finset.mem_sdiff.mpr
    refine ⟨hcenter, ?_⟩
    intro hu'
    rcases Finset.mem_union.mp hu' with hc | hr
    · exact hnotCanon hc
    · exact hnotRemoved hr
  · intro hu
    obtain ⟨hcenter, hnot⟩ :=
      Finset.mem_sdiff.mp hu
    have hnotCanon :
        u ∉ canonicalTriangles n hn := by
      intro hc
      exact hnot (Finset.mem_union.mpr (Or.inl hc))
    have hnotRemoved :
        u ∉ secondStageRemovedTriangles n hn := by
      intro hr
      exact hnot (Finset.mem_union.mpr (Or.inr hr))
    have hdual :
        u ∈ dualTriangles n hn := by
      rw [dualTriangles_eq_allMobiusCenteredTriples n hn]
      exact
        (mem_allMobiusCenteredTriples_iff n u).2
          ⟨v, hcenter⟩
    rw [dualTriangles_eq_surviving_union_canonical n hn]
      at hdual
    have hsurv :
        u ∈ survivingTriangles n hn := by
      rcases Finset.mem_union.mp hdual with hs | hc
      · exact hs
      · exact False.elim (hnotCanon hc)
    have hrem :
        u ∈ secondStageRemainingTriangles n hn :=
      Finset.mem_sdiff.mpr
        ⟨hsurv, hnotRemoved⟩
    have hfinal :
        u ∈ secondStageFinalTriangles n hn := by
      rw [secondStageFinalTriangles_eq_remaining n hn]
      exact hrem
    exact
      (mem_secondStageCenteredRemaining_iff
        n hn v u).2 ⟨hfinal, hcenter⟩

/-- Removed triangles belonging to
    a particular center. -/
noncomputable def secondStageCenteredRemoved
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    Finset (Finset (Vertex n)) :=
  mobiusCenteredTriples n v ∩
    (canonicalTriangles n hn ∪
      secondStageRemovedTriangles n hn)

/-- At each center, the number of remaining
    plus removed triangles is exactly three. -/
theorem secondStageCentered_card_add_removed
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    (secondStageCenteredRemaining n hn v).card +
      (secondStageCenteredRemoved n hn v).card =
        3 := by
  classical
  have hsub :
      secondStageCenteredRemoved n hn v ⊆
        mobiusCenteredTriples n v := by
    intro u hu
    exact (Finset.mem_inter.mp hu).1
  have hsdiff :
      mobiusCenteredTriples n v \
          secondStageCenteredRemoved n hn v =
        secondStageCenteredRemaining n hn v := by
    rw [secondStageCenteredRemaining_eq_sdiff n hn v]
    ext u
    simp only [
      secondStageCenteredRemoved,
      Finset.mem_sdiff,
      Finset.mem_inter
    ]
    tauto
  have hcount :=
    Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff,
      mobiusCenteredTriples_card_three n hn v]
    at hcount
  exact hcount

end MobiusTopology
