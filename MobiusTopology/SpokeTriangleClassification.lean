import MobiusTopology.SpokeTriangleSurvival

/-!
# Disjointness and completeness of spoke families
Theorems and proof bodies were transferred unchanged from the submitted
`RimCollapseCandidates_completed.lean`.
-/

namespace MobiusTopology

/-- The opposite vertex is never a vertex
    of its designated rim triangle. -/
theorem secondStageFourthSpoke_not_mem_rim
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthSpokeVertex n hn i ∉
      secondStageFourthRimTriangle n hn i := by
  classical
  have hsc :
      secondStageFourthSpokeVertex n hn i ≠
        secondStageFourthRimCenter n hn i :=
    secondStageFourthSpoke_ne_center n hn i
  have hsl :
      secondStageFourthSpokeVertex n hn i ≠
        secondStageFourthRimLeft n hn i := by
    intro h
    have hv := congrArg Fin.val h
    rw [
      secondStageFourthSpokeVertex_val n hn i,
      secondStageFourthRimLeft_val n hn i
    ] at hv
    split_ifs at hv <;> omega
  have hsr :
      secondStageFourthSpokeVertex n hn i ≠
        secondStageFourthRimRight n hn i := by
    intro h
    have hv := congrArg Fin.val h
    rw [
      secondStageFourthSpokeVertex_val n hn i,
      secondStageFourthRimRight_val n hn i
    ] at hv
    split_ifs at hv <;> omega
  change
    secondStageFourthSpokeVertex n hn i ∉
      ({secondStageFourthRimCenter n hn i,
        secondStageFourthRimRight n hn i,
        secondStageFourthRimLeft n hn i} :
          Finset (Vertex n))
  simp only [
    Finset.mem_insert,
    Finset.mem_singleton,
    not_or
  ]
  exact ⟨hsc, hsr, hsl⟩

/-- A centered triangle containing the
    opposite vertex cannot equal any
    indexed rim triangle. -/
private theorem fourthSpoke_centered_ne_rim
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n)
    (t : Finset (Vertex n))
    (hc :
      t ∈ mobiusCenteredTriples n
        (secondStageFourthRimCenter n hn i))
    (hs :
      secondStageFourthSpokeVertex n hn i ∈ t) :
    t ≠ secondStageFourthRimTriangle n hn j := by
  intro heq
  have hj :
      t ∈ mobiusCenteredTriples n
        (secondStageFourthRimCenter n hn j) := by
    rw [heq]
    exact secondStageFourthRimTriangle_centered
      n hn j
  have hcenters :
      secondStageFourthRimCenter n hn i =
        secondStageFourthRimCenter n hn j :=
    mobiusCenteredTriple_unique_center
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimCenter n hn j)
      t hc hj
  have hij : i = j :=
    secondStageFourthRimCenter_injective
      n hn hcenters
  subst j
  have hrim :
      secondStageFourthSpokeVertex n hn i ∈
        secondStageFourthRimTriangle n hn i := by
    rw [← heq]
    exact hs
  exact secondStageFourthSpoke_not_mem_rim
    n hn i hrim

/-- The left and right spoke families
    are disjoint from the previously
    removed rim triangle family. -/
theorem secondStageFourthSpokeTriangles_disjoint_rim
    (n : ℕ) (hn : n ≥ 4) :
    Disjoint
      (secondStageFourthSpokeTriangles n hn)
      (secondStageFourthRimTriangles n hn) := by
  classical
  apply Finset.disjoint_left.mpr
  intro t htsp htrim
  have hrim :
      ∃ j : Fin n,
        t = secondStageFourthRimTriangle n hn j := by
    unfold secondStageFourthRimTriangles at htrim
    obtain ⟨j, _, hj⟩ :=
      Finset.mem_image.mp htrim
    exact ⟨j, hj.symm⟩
  obtain ⟨j, hj⟩ := hrim
  rcases
    (mem_secondStageFourthSpokeTriangles_iff
      n hn t).mp htsp with
    ⟨i, hi⟩ | ⟨i, hi⟩
  · have hnot :=
      fourthSpoke_centered_ne_rim
        n hn i j
        (secondStageFourthLeftTriangle n hn i)
        (secondStageFourthLeftTriangle_centered
          n hn i)
        (by simp [secondStageFourthLeftTriangle])
    exact hnot (hi.symm.trans hj)
  · have hnot :=
      fourthSpoke_centered_ne_rim
        n hn i j
        (secondStageFourthRightTriangle n hn i)
        (secondStageFourthRightTriangle_centered
          n hn i)
        (by simp [secondStageFourthRightTriangle])
    exact hnot (hi.symm.trans hj)

/-- Every spoke triangle survives
    the first n fourth-stage collapses. -/
theorem secondStageFourthSpokeTriangles_subset_remaining
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthSpokeTriangles n hn ⊆
      secondStageFourthRimRemainingTriangles n hn := by
  classical
  intro u hu
  unfold secondStageFourthRimRemainingTriangles
  apply Finset.mem_sdiff.mpr
  constructor
  · exact
      secondStageFourthSpokeTriangles_subset_thirdFinal
        n hn hu
  · exact
      (Finset.disjoint_left.mp
        (secondStageFourthSpokeTriangles_disjoint_rim
          n hn)) hu

/-- Every left spoke triangle survives
    the first fourth-stage collapse family. -/
theorem secondStageFourthLeftTriangle_isFace_afterRim
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimAfter n hn Finset.univ).IsFace
      (secondStageFourthLeftTriangle n hn i :
        Set (Vertex n)) := by
  have hm :
      secondStageFourthLeftTriangle n hn i ∈
        secondStageFourthRimRemainingTriangles n hn := by
    apply secondStageFourthSpokeTriangles_subset_remaining
      n hn
    apply
      (mem_secondStageFourthSpokeTriangles_iff
        n hn
        (secondStageFourthLeftTriangle n hn i)).2
    exact Or.inl ⟨i, rfl⟩
  exact
    ((mem_secondStageFourthRimRemainingTriangles_iff
      n hn
      (secondStageFourthLeftTriangle n hn i)).mp hm).2

/-- Every right spoke triangle survives
    the first fourth-stage collapse family. -/
theorem secondStageFourthRightTriangle_isFace_afterRim
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimAfter n hn Finset.univ).IsFace
      (secondStageFourthRightTriangle n hn i :
        Set (Vertex n)) := by
  have hm :
      secondStageFourthRightTriangle n hn i ∈
        secondStageFourthRimRemainingTriangles n hn := by
    apply secondStageFourthSpokeTriangles_subset_remaining
      n hn
    apply
      (mem_secondStageFourthSpokeTriangles_iff
        n hn
        (secondStageFourthRightTriangle n hn i)).2
    exact Or.inr ⟨i, rfl⟩
  exact
    ((mem_secondStageFourthRimRemainingTriangles_iff
      n hn
      (secondStageFourthRightTriangle n hn i)).mp hm).2

/-- Different indices give different
    left spoke triangles. -/
theorem secondStageFourthLeftTriangle_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStageFourthLeftTriangle n hn) := by
  intro i j hij
  have hi :=
    secondStageFourthLeftTriangle_centered n hn i
  have hj :
      secondStageFourthLeftTriangle n hn i ∈
        mobiusCenteredTriples n
          (secondStageFourthRimCenter n hn j) := by
    rw [hij]
    exact secondStageFourthLeftTriangle_centered n hn j
  have hc :
      secondStageFourthRimCenter n hn i =
        secondStageFourthRimCenter n hn j :=
    mobiusCenteredTriple_unique_center
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimCenter n hn j)
      (secondStageFourthLeftTriangle n hn i)
      hi hj
  exact secondStageFourthRimCenter_injective n hn hc

/-- Different indices give different
    right spoke triangles. -/
theorem secondStageFourthRightTriangle_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStageFourthRightTriangle n hn) := by
  intro i j hij
  have hi :=
    secondStageFourthRightTriangle_centered n hn i
  have hj :
      secondStageFourthRightTriangle n hn i ∈
        mobiusCenteredTriples n
          (secondStageFourthRimCenter n hn j) := by
    rw [hij]
    exact secondStageFourthRightTriangle_centered n hn j
  have hc :
      secondStageFourthRimCenter n hn i =
        secondStageFourthRimCenter n hn j :=
    mobiusCenteredTriple_unique_center
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimCenter n hn j)
      (secondStageFourthRightTriangle n hn i)
      hi hj
  exact secondStageFourthRimCenter_injective n hn hc

/-- The left family consists of
    exactly n distinct triangles. -/
theorem secondStageFourthLeftTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (Finset.univ.image
      (secondStageFourthLeftTriangle n hn)).card = n := by
  classical
  rw [Finset.card_image_of_injective _
    (secondStageFourthLeftTriangle_injective n hn)]
  simp

/-- The right family consists of
    exactly n distinct triangles. -/
theorem secondStageFourthRightTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (Finset.univ.image
      (secondStageFourthRightTriangle n hn)).card = n := by
  classical
  rw [Finset.card_image_of_injective _
    (secondStageFourthRightTriangle_injective n hn)]
  simp

/-- At each index, the left and right
    spoke triangles are distinct. -/
theorem secondStageFourthLeftRightTriangle_ne
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthLeftTriangle n hn i ≠
      secondStageFourthRightTriangle n hn i := by
  classical
  let c := secondStageFourthRimCenter n hn i
  let l := secondStageFourthRimLeft n hn i
  let r := secondStageFourthRimRight n hn i
  let s := secondStageFourthSpokeVertex n hn i
  have hlc : l ≠ c := by
    intro h
    have hv := congrArg Fin.val h
    rw [
      secondStageFourthRimLeft_val n hn i,
      secondStageFourthRimCenter_val n hn i
    ] at hv
    split_ifs at hv <;> omega
  have hlr : l ≠ r := by
    intro h
    have hv := congrArg Fin.val h
    rw [
      secondStageFourthRimLeft_val n hn i,
      secondStageFourthRimRight_val n hn i
    ] at hv
    split_ifs at hv <;> omega
  have hls : l ≠ s := by
    intro h
    have hm :
        l ∈ secondStageFourthRimTriangle n hn i := by
      simp [secondStageFourthRimTriangle, l]
    rw [h] at hm
    exact secondStageFourthSpoke_not_mem_rim
      n hn i hm
  intro heq
  have hm :
      l ∈ secondStageFourthRightTriangle n hn i := by
    rw [← heq]
    simp [secondStageFourthLeftTriangle, l]
  change l ∈ ({c, r, s} : Finset (Vertex n)) at hm
  simp only [
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hm
  rcases hm with h | h | h
  · exact hlc h
  · exact hlr h
  · exact hls h

/-- The complete left and right
    spoke families are disjoint. -/
theorem secondStageFourthLeftRightTriangles_disjoint
    (n : ℕ) (hn : n ≥ 4) :
    Disjoint
      (Finset.univ.image
        (secondStageFourthLeftTriangle n hn))
      (Finset.univ.image
        (secondStageFourthRightTriangle n hn)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro t htleft htright
  obtain ⟨i, _, hi⟩ :=
    Finset.mem_image.mp htleft
  obtain ⟨j, _, hj⟩ :=
    Finset.mem_image.mp htright
  have ht :
      secondStageFourthLeftTriangle n hn i =
        secondStageFourthRightTriangle n hn j :=
    hi.trans hj.symm
  have hc :
      secondStageFourthRimCenter n hn i =
        secondStageFourthRimCenter n hn j := by
    apply mobiusCenteredTriple_unique_center
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimCenter n hn j)
      (secondStageFourthLeftTriangle n hn i)
    · exact secondStageFourthLeftTriangle_centered
        n hn i
    · rw [ht]
      exact secondStageFourthRightTriangle_centered
        n hn j
  have hij : i = j :=
    secondStageFourthRimCenter_injective
      n hn hc
  subst j
  exact
    (secondStageFourthLeftRightTriangle_ne
      n hn i) ht

/-- The complete spoke family contains
    exactly 2n distinct triangles. -/
theorem secondStageFourthSpokeTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFourthSpokeTriangles n hn).card =
      2 * n := by
  classical
  unfold secondStageFourthSpokeTriangles
  rw [
    Finset.card_union_of_disjoint
      (secondStageFourthLeftRightTriangles_disjoint
        n hn)
  ]
  rw [
    secondStageFourthLeftTriangles_card n hn,
    secondStageFourthRightTriangles_card n hn
  ]
  omega

/-- The left and right spoke families
    are exactly all triangles remaining
    after the first n rim collapses. -/
theorem secondStageFourthSpokeTriangles_eq_remaining
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthSpokeTriangles n hn =
      secondStageFourthRimRemainingTriangles n hn := by
  classical
  apply Finset.eq_of_subset_of_card_le
    (secondStageFourthSpokeTriangles_subset_remaining
      n hn)
  rw [
    secondStageFourthSpokeTriangles_card n hn,
    secondStageFourthRimRemainingTriangles_card n hn
  ]

end MobiusTopology
