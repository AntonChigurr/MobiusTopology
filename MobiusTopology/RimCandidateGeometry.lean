import MobiusTopology.SurvivingEdgeAccounting

/-!
# New free-edge candidate and its vertex geometry

Extracted from `SecondStageCollapses.lean` lines 6076-6315.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- Every face remaining after the third
    collapse cycle has at most 3 vertices. -/
theorem secondStageFourthCycle_card_le_three
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hu :
      (secondStageThirdCycleFinal n hn).IsFace
        (u : Set (Vertex n))) :
    u.card ≤ 3 := by
  have hbase :=
    ((secondStageThirdCycleFinal_isFace_iff
      n hn u).mp hu).1
  exact secondStagePathChain_card_le_three
    n hn u hbase

/-- The complex after the third cycle
    still contains a triangle. -/
theorem secondStageFourthCycle_has_triangle
    (n : ℕ) (hn : n ≥ 4) :
    ∃ u : Finset (Vertex n),
      u.card = 3 ∧
      (secondStageThirdCycleFinal n hn).IsFace
        (u : Set (Vertex n)) := by
  classical
  have hpos :
      0 <
        (secondStageThirdCycleFinalTriangles
          n hn).card := by
    rw [secondStageThirdCycleFinalTriangles_card
      n hn]
    omega
  obtain ⟨u, hu⟩ :=
    Finset.card_pos.mp hpos
  exact ⟨u,
    (mem_secondStageThirdCycleFinalTriangles_iff
      n hn u).mp hu⟩

/-- Candidate edge for the next
    elementary collapse. -/
noncomputable def secondStageFourthCycleCandidateEdge
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Vertex n) :=
  {squareIndexVertex n hn 1,
   squareIndexVertex n hn (2 * n - 1)}

/-- Candidate triangle centered
    at vertex zero. -/
noncomputable def secondStageFourthCycleCandidateTriangle
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Vertex n) :=
  {squareIndexVertex n hn 0,
   squareIndexVertex n hn 1,
   squareIndexVertex n hn (2 * n - 1)}

/-- The candidate edge has
    exactly two vertices. -/
theorem secondStageFourthCycleCandidateEdge_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFourthCycleCandidateEdge
      n hn).card = 2 := by
  classical
  have h1 :
      (squareIndexVertex n hn 1).val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hl :
      (squareIndexVertex n hn (2 * n - 1)).val =
        2 * n - 1 := by
    change
      (2 * n - 1) % (2 * n) =
        2 * n - 1
    exact Nat.mod_eq_of_lt (by omega)
  have hne :
      squareIndexVertex n hn 1 ≠
        squareIndexVertex n hn (2 * n - 1) := by
    intro h
    have hv := congrArg Fin.val h
    rw [h1, hl] at hv
    omega
  simp [secondStageFourthCycleCandidateEdge, hne]

/-- The candidate edge is contained
    in its selected triangle. -/
theorem secondStageFourthCycleCandidateEdge_subset
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthCycleCandidateEdge n hn ⊆
      secondStageFourthCycleCandidateTriangle
        n hn := by
  classical
  intro x hx
  simp only [
    secondStageFourthCycleCandidateEdge,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hx
  rcases hx with rfl | rfl
  · simp [secondStageFourthCycleCandidateTriangle]
  · simp [secondStageFourthCycleCandidateTriangle]

/-- The endpoints of the fourth-cycle
    candidate edge are not adjacent. -/
theorem secondStageFourthCycleCandidateEdge_nonadjacent
    (n : ℕ) (hn : n ≥ 4) :
    ¬ Adjacent n
      (squareIndexVertex n hn 1)
      (squareIndexVertex n hn (2 * n - 1)) := by
  have h1 :
      (squareIndexVertex n hn 1).val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hl :
      (squareIndexVertex n hn (2 * n - 1)).val =
        2 * n - 1 := by
    change (2 * n - 1) % (2 * n) = 2 * n - 1
    exact Nat.mod_eq_of_lt (by omega)
  intro h
  unfold Adjacent at h
  rw [h1, hl] at h
  omega

/-- Vertex zero is the only common
    neighbor of the two endpoints. -/
theorem secondStageFourthCycleCandidateEdge_common_neighbor
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (ha : Adjacent n v
      (squareIndexVertex n hn 1))
    (hb : Adjacent n v
      (squareIndexVertex n hn (2 * n - 1))) :
    v = squareIndexVertex n hn 0 := by
  have h1 :
      (squareIndexVertex n hn 1).val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hl :
      (squareIndexVertex n hn (2 * n - 1)).val =
        2 * n - 1 := by
    change (2 * n - 1) % (2 * n) = 2 * n - 1
    exact Nat.mod_eq_of_lt (by omega)
  have h0 :
      (squareIndexVertex n hn 0).val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hbound : v.val < 2 * n := v.isLt
  unfold Adjacent at ha hb
  rw [h1] at ha
  rw [hl] at hb
  have hv : v.val = 0 := by
    rcases ha with ⟨_, ha⟩
    rcases hb with ⟨_, hb⟩
    omega
  apply Fin.ext
  rw [h0]
  exact hv

/-- The candidate triangle contains
    exactly three distinct vertices. -/
theorem secondStageFourthCycleCandidateTriangle_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFourthCycleCandidateTriangle
      n hn).card = 3 := by
  classical
  let a := squareIndexVertex n hn 0
  let b := squareIndexVertex n hn 1
  let c := squareIndexVertex n hn (2 * n - 1)
  have ha : a.val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hb : b.val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hc : c.val = 2 * n - 1 := by
    change (2 * n - 1) % (2 * n) = 2 * n - 1
    exact Nat.mod_eq_of_lt (by omega)
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    rw [ha, hb] at hv
    omega
  have hac : a ≠ c := by
    intro h
    have hv := congrArg Fin.val h
    rw [ha, hc] at hv
    omega
  have hbc : b ≠ c := by
    intro h
    have hv := congrArg Fin.val h
    rw [hb, hc] at hv
    omega
  change ({a, b, c} : Finset (Vertex n)).card = 3
  simp [hab, hac, hbc]

/-- The candidate triangle is
    centered at vertex zero. -/
theorem secondStageFourthCycleCandidateTriangle_centered
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthCycleCandidateTriangle n hn ∈
      mobiusCenteredTriples n
        (squareIndexVertex n hn 0) := by
  classical
  let a := squareIndexVertex n hn 1
  let b := squareIndexVertex n hn (2 * n - 1)
  let v := squareIndexVertex n hn 0
  have ha : a.val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hb : b.val = 2 * n - 1 := by
    change (2 * n - 1) % (2 * n) = 2 * n - 1
    exact Nat.mod_eq_of_lt (by omega)
  have hv : v.val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hab : a ≠ b := by
    intro h
    have hval := congrArg Fin.val h
    rw [ha, hb] at hval
    omega
  have hva : Adjacent n v a := by
    unfold Adjacent
    rw [ha, hv]
    constructor
    · omega
    · left
      omega
  have hvb : Adjacent n v b := by
    unfold Adjacent
    rw [hb, hv]
    constructor
    · omega
    · right
      right
      left
      exact ⟨rfl, by omega⟩
  apply
    (centeredTriple_iff_two_neighbors n v
      (secondStageFourthCycleCandidateTriangle n hn)).2
  refine ⟨a, b, hab, hva, hvb, ?_⟩
  ext x
  simp [secondStageFourthCycleCandidateTriangle, a, b, v]; tauto

end MobiusTopology
