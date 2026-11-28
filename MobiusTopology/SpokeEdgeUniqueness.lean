import MobiusTopology.SpokeEdgeCriteria

/-!
# Unique containment of adjusted spoke edges
Theorems and proof bodies were transferred unchanged from the submitted
`RimCollapseCandidates_completed.lean`.
-/

namespace MobiusTopology

private theorem fourthSpoke_left_membership_values
    (n : ℕ) (hn : n ≥ 4)
    (j : Fin n) (x : Vertex n)
    (hx : x ∈ secondStageFourthLeftTriangle n hn j) :
    x.val = (if j.val = 0 then 0 else n + j.val) ∨
    x.val = (if j.val = 0 then 2 * n - 1 else n + j.val - 1) ∨
    x.val = (if j.val = 0 then n else j.val) := by
  change x ∈ ({secondStageFourthRimCenter n hn j,
    secondStageFourthRimLeft n hn j,
    secondStageFourthSpokeVertex n hn j} : Finset (Vertex n)) at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h
  · left
    exact (congrArg Fin.val h).trans
      (secondStageFourthRimCenter_val n hn j)
  · right
    left
    exact (congrArg Fin.val h).trans
      (secondStageFourthRimLeft_val n hn j)
  · right
    right
    exact (congrArg Fin.val h).trans
      (secondStageFourthSpokeVertex_val n hn j)

private theorem fourthSpoke_right_membership_values
    (n : ℕ) (hn : n ≥ 4)
    (j : Fin n) (x : Vertex n)
    (hx : x ∈ secondStageFourthRightTriangle n hn j) :
    x.val = (if j.val = 0 then 0 else n + j.val) ∨
    x.val = (if j.val = 0 then 1 else
      if j.val + 1 = n then 0 else n + j.val + 1) ∨
    x.val = (if j.val = 0 then n else j.val) := by
  change x ∈ ({secondStageFourthRimCenter n hn j,
    secondStageFourthRimRight n hn j,
    secondStageFourthSpokeVertex n hn j} : Finset (Vertex n)) at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h
  · left
    exact (congrArg Fin.val h).trans
      (secondStageFourthRimCenter_val n hn j)
  · right
    left
    exact (congrArg Fin.val h).trans
      (secondStageFourthRimRight_val n hn j)
  · right
    right
    exact (congrArg Fin.val h).trans
      (secondStageFourthSpokeVertex_val n hn j)

private theorem fourthSpoke_adjusted_left_has_left
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    secondStageFourthRimLeft n hn i ∈
      secondStageFourthLeftEdgeAdjusted n hn i := by
  classical
  by_cases hi : i.val = 1
  · simp [secondStageFourthLeftEdgeAdjusted, hi]
  · simp [secondStageFourthLeftEdgeAdjusted,
      secondStageFourthLeftEdge, hi]

private theorem fourthSpoke_adjusted_right_has_right
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    secondStageFourthRimRight n hn i ∈
      secondStageFourthRightEdgeAdjusted n hn i := by
  classical
  by_cases hi : i.val = 0
  · simp [secondStageFourthRightEdgeAdjusted, hi]
  · simp [secondStageFourthRightEdgeAdjusted,
      secondStageFourthRightEdge, hi]

/-- An adjusted left edge cannot be contained in a left triangle
    of a different index. -/
theorem fourthSpoke_leftEdge_left_forces_index
    (n : ℕ) (hn : n ≥ 4) (i j : Fin n)
    (hsub : secondStageFourthLeftEdgeAdjusted n hn i ⊆
      secondStageFourthLeftTriangle n hn j) :
    i = j := by
  have hleft := fourthSpoke_left_membership_values n hn j
    (secondStageFourthRimLeft n hn i)
    (hsub (fourthSpoke_adjusted_left_has_left n hn i))
  rw [secondStageFourthRimLeft_val n hn i] at hleft
  have hiBound : i.val < n := i.isLt
  have hjBound : j.val < n := j.isLt
  by_cases hi : i.val = 1
  · have hcenter := fourthSpoke_left_membership_values n hn j
      (secondStageFourthRimCenter n hn i)
      (hsub (by
        simp [secondStageFourthLeftEdgeAdjusted, hi]))
    rw [secondStageFourthRimCenter_val n hn i] at hcenter
    have hval : i.val = j.val := by
      rcases hleft with hleft | hleft | hleft <;>
      rcases hcenter with hcenter | hcenter | hcenter <;>
      split_ifs at hleft hcenter <;> omega
    exact Fin.ext hval
  · have hspoke := fourthSpoke_left_membership_values n hn j
      (secondStageFourthSpokeVertex n hn i)
      (hsub (by
        simp [secondStageFourthLeftEdgeAdjusted,
          secondStageFourthLeftEdge, hi]))
    rw [secondStageFourthSpokeVertex_val n hn i] at hspoke
    have hval : i.val = j.val := by
      rcases hleft with hleft | hleft | hleft <;>
      rcases hspoke with hspoke | hspoke | hspoke <;>
      split_ifs at hleft hspoke <;> omega
    exact Fin.ext hval

/-- An adjusted left edge is not contained in any right triangle. -/
theorem fourthSpoke_leftEdge_not_subset_right
    (n : ℕ) (hn : n ≥ 4) (i j : Fin n) :
    ¬ secondStageFourthLeftEdgeAdjusted n hn i ⊆
      secondStageFourthRightTriangle n hn j := by
  intro hsub
  have hleft := fourthSpoke_right_membership_values n hn j
    (secondStageFourthRimLeft n hn i)
    (hsub (fourthSpoke_adjusted_left_has_left n hn i))
  rw [secondStageFourthRimLeft_val n hn i] at hleft
  have hiBound : i.val < n := i.isLt
  have hjBound : j.val < n := j.isLt
  by_cases hi : i.val = 1
  · have hcenter := fourthSpoke_right_membership_values n hn j
      (secondStageFourthRimCenter n hn i)
      (hsub (by
        simp [secondStageFourthLeftEdgeAdjusted, hi]))
    rw [secondStageFourthRimCenter_val n hn i] at hcenter
    rcases hleft with hleft | hleft | hleft <;>
    rcases hcenter with hcenter | hcenter | hcenter <;>
    split_ifs at hleft hcenter <;> omega
  · have hspoke := fourthSpoke_right_membership_values n hn j
      (secondStageFourthSpokeVertex n hn i)
      (hsub (by
        simp [secondStageFourthLeftEdgeAdjusted,
          secondStageFourthLeftEdge, hi]))
    rw [secondStageFourthSpokeVertex_val n hn i] at hspoke
    rcases hleft with hleft | hleft | hleft <;>
    rcases hspoke with hspoke | hspoke | hspoke <;>
    split_ifs at hleft hspoke <;> omega

/-- An adjusted right edge cannot be contained in a right triangle
    of a different index. -/
theorem fourthSpoke_rightEdge_right_forces_index
    (n : ℕ) (hn : n ≥ 4) (i j : Fin n)
    (hsub : secondStageFourthRightEdgeAdjusted n hn i ⊆
      secondStageFourthRightTriangle n hn j) :
    i = j := by
  have hright := fourthSpoke_right_membership_values n hn j
    (secondStageFourthRimRight n hn i)
    (hsub (fourthSpoke_adjusted_right_has_right n hn i))
  rw [secondStageFourthRimRight_val n hn i] at hright
  have hiBound : i.val < n := i.isLt
  have hjBound : j.val < n := j.isLt
  by_cases hi : i.val = 0
  · have hcenter := fourthSpoke_right_membership_values n hn j
      (secondStageFourthRimCenter n hn i)
      (hsub (by
        simp [secondStageFourthRightEdgeAdjusted, hi]))
    rw [secondStageFourthRimCenter_val n hn i] at hcenter
    have hval : i.val = j.val := by
      rcases hright with hright | hright | hright <;>
      rcases hcenter with hcenter | hcenter | hcenter <;>
      split_ifs at hright hcenter <;> omega
    exact Fin.ext hval
  · have hspoke := fourthSpoke_right_membership_values n hn j
      (secondStageFourthSpokeVertex n hn i)
      (hsub (by
        simp [secondStageFourthRightEdgeAdjusted,
          secondStageFourthRightEdge, hi]))
    rw [secondStageFourthSpokeVertex_val n hn i] at hspoke
    have hval : i.val = j.val := by
      rcases hright with hright | hright | hright <;>
      rcases hspoke with hspoke | hspoke | hspoke <;>
      split_ifs at hright hspoke <;> omega
    exact Fin.ext hval

/-- An adjusted right edge is not contained in any left triangle. -/
theorem fourthSpoke_rightEdge_not_subset_left
    (n : ℕ) (hn : n ≥ 4) (i j : Fin n) :
    ¬ secondStageFourthRightEdgeAdjusted n hn i ⊆
      secondStageFourthLeftTriangle n hn j := by
  intro hsub
  have hright := fourthSpoke_left_membership_values n hn j
    (secondStageFourthRimRight n hn i)
    (hsub (fourthSpoke_adjusted_right_has_right n hn i))
  rw [secondStageFourthRimRight_val n hn i] at hright
  have hiBound : i.val < n := i.isLt
  have hjBound : j.val < n := j.isLt
  by_cases hi : i.val = 0
  · have hcenter := fourthSpoke_left_membership_values n hn j
      (secondStageFourthRimCenter n hn i)
      (hsub (by
        simp [secondStageFourthRightEdgeAdjusted, hi]))
    rw [secondStageFourthRimCenter_val n hn i] at hcenter
    rcases hright with hright | hright | hright <;>
    rcases hcenter with hcenter | hcenter | hcenter <;>
    split_ifs at hright hcenter <;> omega
  · have hspoke := fourthSpoke_left_membership_values n hn j
      (secondStageFourthSpokeVertex n hn i)
      (hsub (by
        simp [secondStageFourthRightEdgeAdjusted,
          secondStageFourthRightEdge, hi]))
    rw [secondStageFourthSpokeVertex_val n hn i] at hspoke
    rcases hright with hright | hright | hright <;>
    rcases hspoke with hspoke | hspoke | hspoke <;>
    split_ifs at hright hspoke <;> omega

/-- The adjusted left edge belongs to only its designated triangle
    among all remaining fourth-stage triangles. -/
theorem fourthSpoke_leftEdge_unique
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    ∀ u ∈ secondStageFourthSpokeTriangles n hn,
      secondStageFourthLeftEdgeAdjusted n hn i ⊆ u →
      u = secondStageFourthLeftTriangle n hn i := by
  apply secondStageFourth_spoke_unique_of_cases
    n hn
    (secondStageFourthLeftEdgeAdjusted n hn i)
    (secondStageFourthLeftTriangle n hn i)
  · intro j hsub
    have hij := fourthSpoke_leftEdge_left_forces_index
      n hn i j hsub
    subst j
    rfl
  · intro j hsub
    exact False.elim
      (fourthSpoke_leftEdge_not_subset_right n hn i j hsub)

/-- The adjusted right edge belongs to only its designated triangle
    among all remaining fourth-stage triangles. -/
theorem fourthSpoke_rightEdge_unique
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    ∀ u ∈ secondStageFourthSpokeTriangles n hn,
      secondStageFourthRightEdgeAdjusted n hn i ⊆ u →
      u = secondStageFourthRightTriangle n hn i := by
  apply secondStageFourth_spoke_unique_of_cases
    n hn
    (secondStageFourthRightEdgeAdjusted n hn i)
    (secondStageFourthRightTriangle n hn i)
  · intro j hsub
    exact False.elim
      (fourthSpoke_rightEdge_not_subset_left n hn i j hsub)
  · intro j hsub
    have hij := fourthSpoke_rightEdge_right_forces_index
      n hn i j hsub
    subst j
    rfl

/-- Left adjusted pairs are free in the intermediate complex. -/
theorem fourthSpoke_left_final_pair
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    IsElementaryCollapsePair n
      (secondStageFourthRimAfter n hn Finset.univ)
      (secondStageFourthLeftEdgeAdjusted n hn i)
      (secondStageFourthLeftTriangle n hn i) := by
  exact secondStageFourth_free_of_unique_spoke n hn
    (secondStageFourthLeftEdgeAdjusted n hn i)
    (secondStageFourthLeftTriangle n hn i)
    (secondStageFourthLeftEdgeAdjusted_card_two n hn i)
    (mobiusCenteredTriple_card_three n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthLeftTriangle n hn i)
      (secondStageFourthLeftTriangle_centered n hn i))
    (secondStageFourthLeftTriangle_isFace_afterRim n hn i)
    (secondStageFourthLeftEdgeAdjusted_subset n hn i)
    (fourthSpoke_leftEdge_unique n hn i)

/-- Right adjusted pairs are free in the intermediate complex. -/
theorem fourthSpoke_right_final_pair
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    IsElementaryCollapsePair n
      (secondStageFourthRimAfter n hn Finset.univ)
      (secondStageFourthRightEdgeAdjusted n hn i)
      (secondStageFourthRightTriangle n hn i) := by
  exact secondStageFourth_free_of_unique_spoke n hn
    (secondStageFourthRightEdgeAdjusted n hn i)
    (secondStageFourthRightTriangle n hn i)
    (secondStageFourthRightEdgeAdjusted_card_two n hn i)
    (mobiusCenteredTriple_card_three n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRightTriangle n hn i)
      (secondStageFourthRightTriangle_centered n hn i))
    (secondStageFourthRightTriangle_isFace_afterRim n hn i)
    (secondStageFourthRightEdgeAdjusted_subset n hn i)
    (fourthSpoke_rightEdge_unique n hn i)

end MobiusTopology
