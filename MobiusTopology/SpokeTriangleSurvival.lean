import MobiusTopology.SpokeCandidateGeometry

/-!
# Survival and centeredness of spoke triangles
Theorems and proof bodies were transferred unchanged from the submitted
`RimCollapseCandidates_completed.lean`.
-/

namespace MobiusTopology

/-- Any centered triple with an unused
    center survives the third collapse cycle. -/
theorem secondStageFourthUnusedCentered_isFace
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (u : Finset (Vertex n))
    (hv : v ∉ secondStageUsedCenters n hn)
    (hu : u ∈ mobiusCenteredTriples n v) :
    (secondStageThirdCycleFinal n hn).IsFace
      (u : Set (Vertex n)) := by
  classical
  have hremaining :
      u ∈ secondStageCenteredRemaining n hn v := by
    rw [secondStageCenteredRemaining_unused_eq
      n hn v hv]
    exact hu
  have hfamily :
      u ∈ secondStageFinalTriangles n hn :=
    ((mem_secondStageCenteredRemaining_iff
      n hn v u).mp hremaining).1
  rw [secondStageFinalTriangles_eq_remaining
    n hn] at hfamily
  have hbase :
      (secondStagePathChain n hn n).IsFace
        (u : Set (Vertex n)) :=
    ((mem_secondStageRemainingTriangles_iff
      n hn u).mp hfamily).2
  have hcard : u.card = 3 :=
    mobiusCenteredTriple_card_three
      n hn v u hu
  have hnot :
      u ∉ secondStageThirdTriangles n hn := by
    intro h
    unfold secondStageThirdTriangles at h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hjcenter :
        u ∈ mobiusCenteredTriples n
          (squareIndexVertex n hn (j.val + 1)) := by
      rw [← hj]
      exact secondStageThirdTriangle_centered n hn j
    have hcenters :
        v = squareIndexVertex n hn (j.val + 1) :=
      mobiusCenteredTriple_unique_center
        n hn v
        (squareIndexVertex n hn (j.val + 1))
        u hu hjcenter
    have hjused :
        squareIndexVertex n hn (j.val + 1) ∈
          secondStageUsedCenters n hn := by
      unfold secondStageUsedCenters
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_univ j, rfl⟩
    apply hv
    rw [hcenters]
    exact hjused
  exact
    (secondStageThirdCycleFinal_triangle_isFace_iff
      n hn u hcard).2
      ⟨hbase, hnot⟩

/-- Exact index of each left rim neighbor. -/
theorem secondStageFourthRimLeft_val
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimLeft n hn i).val =
      if i.val = 0 then 2 * n - 1
      else n + i.val - 1 := by
  change
    (if i.val = 0 then 2 * n - 1
     else n + i.val - 1) % (2 * n) =
    if i.val = 0 then 2 * n - 1
    else n + i.val - 1
  by_cases hz : i.val = 0
  · simp only [ite_eq_left hz]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [ite_eq_right hz]
    exact Nat.mod_eq_of_lt (by omega)

/-- Every left spoke triangle is centered
    at its designated fourth-stage center. -/
theorem secondStageFourthLeftTriangle_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthLeftTriangle n hn i ∈
      mobiusCenteredTriples n
        (secondStageFourthRimCenter n hn i) := by
  classical
  let v := secondStageFourthRimCenter n hn i
  let a := secondStageFourthRimLeft n hn i
  let b := secondStageFourthSpokeVertex n hn i
  have hibound : i.val < n := i.isLt
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change
      (secondStageFourthRimLeft n hn i).val =
      (secondStageFourthSpokeVertex n hn i).val
      at hv
    rw [
      secondStageFourthRimLeft_val n hn i,
      secondStageFourthSpokeVertex_val n hn i
    ] at hv
    split_ifs at hv <;> omega
  have hva : Adjacent n v a := by
    unfold Adjacent
    rw [
      secondStageFourthRimCenter_val n hn i,
      secondStageFourthRimLeft_val n hn i
    ]
    constructor
    · omega
    · by_cases hz : i.val = 0
      · simp only [ite_eq_left hz]
        exact Or.inr (Or.inr
          (Or.inl ⟨trivial, by omega⟩))
      · simp only [ite_eq_right hz]
        exact Or.inr (Or.inl (by omega))
  have hvb : Adjacent n v b :=
    secondStageFourthSpoke_adjacent n hn i
  change
    secondStageFourthLeftTriangle n hn i ∈
      mobiusCenteredTriples n v
  apply
    (centeredTriple_iff_two_neighbors n v
      (secondStageFourthLeftTriangle n hn i)).2
  refine ⟨a, b, hab, hva, hvb, ?_⟩
  ext x
  simp [secondStageFourthLeftTriangle, v, a, b]
  tauto

/-- Every left spoke triangle survives
    the complete third collapse cycle. -/
theorem secondStageFourthLeftTriangle_isFace_final
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageThirdCycleFinal n hn).IsFace
      (secondStageFourthLeftTriangle n hn i :
        Set (Vertex n)) := by
  exact
    secondStageFourthUnusedCentered_isFace
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthLeftTriangle n hn i)
      (secondStageFourthRimCenter_unused n hn i)
      (secondStageFourthLeftTriangle_centered n hn i)

/-- Exact value of each right rim neighbor,
    including the wraparound at 2n. -/
theorem secondStageFourthRimRight_val
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimRight n hn i).val =
      if i.val = 0 then 1
      else if i.val + 1 = n then 0
      else n + i.val + 1 := by
  change
    (if i.val = 0 then 1
     else n + i.val + 1) % (2 * n) =
    if i.val = 0 then 1
    else if i.val + 1 = n then 0
    else n + i.val + 1
  by_cases hz : i.val = 0
  · simp only [ite_eq_left hz]
    exact Nat.mod_eq_of_lt (by omega)
  · by_cases hl : i.val + 1 = n
    · simp only [
        ite_eq_right hz,
        ite_eq_left hl
      ]
      have h : n + i.val + 1 = 2 * n := by
        omega
      rw [h]
      simp
    · simp only [
        ite_eq_right hz,
        ite_eq_right hl
      ]
      exact Nat.mod_eq_of_lt (by omega)

/-- Every right spoke triangle is centered
    at its designated fourth-stage center. -/
theorem secondStageFourthRightTriangle_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRightTriangle n hn i ∈
      mobiusCenteredTriples n
        (secondStageFourthRimCenter n hn i) := by
  classical
  let v := secondStageFourthRimCenter n hn i
  let a := secondStageFourthRimRight n hn i
  let b := secondStageFourthSpokeVertex n hn i
  have hibound : i.val < n := i.isLt
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change
      (secondStageFourthRimRight n hn i).val =
      (secondStageFourthSpokeVertex n hn i).val
      at hv
    rw [
      secondStageFourthRimRight_val n hn i,
      secondStageFourthSpokeVertex_val n hn i
    ] at hv
    split_ifs at hv <;> omega
  have hstep :
      a.val = v.val + 1 ∨
      (a.val = 0 ∧ v.val + 1 = 2 * n) := by
    dsimp only [a, v]
    rw [
      secondStageFourthRimRight_val n hn i,
      secondStageFourthRimCenter_val n hn i
    ]
    by_cases hz : i.val = 0
    · simp only [ite_eq_left hz]
      left
      trivial
    · by_cases hl : i.val + 1 = n
      · simp only [
          ite_eq_right hz,
          ite_eq_left hl
        ]
        right
        exact ⟨trivial, by omega⟩
      · simp only [
          ite_eq_right hz,
          ite_eq_right hl
        ]
        left
        trivial
  have hva : Adjacent n v a := by
    unfold Adjacent
    refine ⟨by omega, ?_⟩
    rcases hstep with hnormal | hwrap
    · exact Or.inl hnormal
    · exact Or.inr
        (Or.inr (Or.inr (Or.inl hwrap)))
  have hvb : Adjacent n v b :=
    secondStageFourthSpoke_adjacent n hn i
  change
    secondStageFourthRightTriangle n hn i ∈
      mobiusCenteredTriples n v
  apply
    (centeredTriple_iff_two_neighbors n v
      (secondStageFourthRightTriangle n hn i)).2
  refine ⟨a, b, hab, hva, hvb, ?_⟩
  ext x
  simp [secondStageFourthRightTriangle, v, a, b]
  tauto

/-- Every right spoke triangle survives
    the complete third collapse cycle. -/
theorem secondStageFourthRightTriangle_isFace_final
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageThirdCycleFinal n hn).IsFace
      (secondStageFourthRightTriangle n hn i :
        Set (Vertex n)) := by
  exact
    secondStageFourthUnusedCentered_isFace
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRightTriangle n hn i)
      (secondStageFourthRimCenter_unused n hn i)
      (secondStageFourthRightTriangle_centered n hn i)

/-- Every left spoke triangle belongs
    to the third-cycle final triangle family. -/
theorem secondStageFourthLeftTriangle_mem_thirdFinal
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthLeftTriangle n hn i ∈
      secondStageThirdCycleFinalTriangles n hn := by
  apply
    (mem_secondStageThirdCycleFinalTriangles_iff
      n hn
      (secondStageFourthLeftTriangle n hn i)).2
  constructor
  · exact
      mobiusCenteredTriple_card_three
        n hn
        (secondStageFourthRimCenter n hn i)
        (secondStageFourthLeftTriangle n hn i)
        (secondStageFourthLeftTriangle_centered n hn i)
  · exact
      secondStageFourthLeftTriangle_isFace_final
        n hn i

/-- Every right spoke triangle belongs
    to the third-cycle final triangle family. -/
theorem secondStageFourthRightTriangle_mem_thirdFinal
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRightTriangle n hn i ∈
      secondStageThirdCycleFinalTriangles n hn := by
  apply
    (mem_secondStageThirdCycleFinalTriangles_iff
      n hn
      (secondStageFourthRightTriangle n hn i)).2
  constructor
  · exact
      mobiusCenteredTriple_card_three
        n hn
        (secondStageFourthRimCenter n hn i)
        (secondStageFourthRightTriangle n hn i)
        (secondStageFourthRightTriangle_centered n hn i)
  · exact
      secondStageFourthRightTriangle_isFace_final
        n hn i

/-- The complete spoke candidate family
    belongs to the third-cycle final
    triangle family. -/
theorem secondStageFourthSpokeTriangles_subset_thirdFinal
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthSpokeTriangles n hn ⊆
      secondStageThirdCycleFinalTriangles n hn := by
  classical
  intro u hu
  rcases
    (mem_secondStageFourthSpokeTriangles_iff
      n hn u).mp hu with
    ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [hi]
    exact
      secondStageFourthLeftTriangle_mem_thirdFinal
        n hn i
  · rw [hi]
    exact
      secondStageFourthRightTriangle_mem_thirdFinal
        n hn i

end MobiusTopology
