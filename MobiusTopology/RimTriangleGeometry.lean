import MobiusTopology.RimPairDefinitions

/-!
# Centered rim triangles and their survival
Theorems and proof bodies were transferred unchanged from the submitted
`RimCollapseCandidates_completed.lean`.
-/

namespace MobiusTopology

/-- Every indexed rim triangle is centered
    at its designated vertex. -/
theorem secondStageFourthRimTriangle_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRimTriangle n hn i ∈
      mobiusCenteredTriples n
        (secondStageFourthRimCenter n hn i) := by
  classical
  by_cases hzero : i.val = 0
  · have hi :
        i = (⟨0, by omega⟩ : Fin n) := by
      apply Fin.ext
      exact hzero
    rw [hi]
    change
      secondStageFourthCycleCandidateTriangle n hn ∈
        mobiusCenteredTriples n
          (squareIndexVertex n hn 0)
    exact
      secondStageFourthCycleCandidateTriangle_centered
        n hn
  let v := secondStageFourthRimCenter n hn i
  let a := secondStageFourthRimRight n hn i
  let b := secondStageFourthRimLeft n hn i
  have hv : v.val = n + i.val := by
    change
      (if i.val = 0 then 0 else n + i.val) %
        (2 * n) = n + i.val
    rw [ite_eq_right hzero]
    exact Nat.mod_eq_of_lt (by omega)
  have hb : b.val = n + i.val - 1 := by
    change
      (if i.val = 0 then 2 * n - 1
       else n + i.val - 1) % (2 * n) =
        n + i.val - 1
    rw [ite_eq_right hzero]
    exact Nat.mod_eq_of_lt (by omega)
  have ha_cases :
      (i.val + 1 = n ∧ a.val = 0) ∨
      (i.val + 1 < n ∧
        a.val = n + i.val + 1) := by
    by_cases hlast : i.val + 1 = n
    · left
      refine ⟨hlast, ?_⟩
      change
        (if i.val = 0 then 1
         else n + i.val + 1) % (2 * n) = 0
      rw [ite_eq_right hzero]
      have ht : n + i.val + 1 = 2 * n := by
        omega
      rw [ht]
      simp
    · right
      refine ⟨by omega, ?_⟩
      change
        (if i.val = 0 then 1
         else n + i.val + 1) % (2 * n) =
          n + i.val + 1
      rw [ite_eq_right hzero]
      exact Nat.mod_eq_of_lt (by omega)
  have hab : a ≠ b := by
    intro h
    have heq := congrArg Fin.val h
    rcases ha_cases with ⟨_, ha⟩ | ⟨_, ha⟩
    · rw [ha, hb] at heq
      omega
    · rw [ha, hb] at heq
      omega
  have hva : Adjacent n v a := by
    rcases ha_cases with
      ⟨hlast, ha⟩ | ⟨hbefore, ha⟩
    · unfold Adjacent
      rw [hv, ha]
      refine ⟨by omega, ?_⟩
      right
      right
      right
      left
      exact ⟨rfl, by omega⟩
    · unfold Adjacent
      rw [hv, ha]
      exact ⟨by omega, Or.inl (by omega)⟩
  have hvb : Adjacent n v b := by
    unfold Adjacent
    rw [hv, hb]
    exact ⟨by omega, Or.inr (Or.inl (by omega))⟩
  change
    secondStageFourthRimTriangle n hn i ∈
      mobiusCenteredTriples n v
  apply
    (centeredTriple_iff_two_neighbors
      n v
      (secondStageFourthRimTriangle n hn i)).2
  refine ⟨a, b, hab, hva, hvb, ?_⟩
  change
    ({v, a, b} : Finset (Vertex n)) =
      ({a, b, v} : Finset (Vertex n))
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Every indexed rim triangle survives
    the complete third collapse cycle. -/
theorem secondStageFourthRimTriangle_isFace
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageThirdCycleFinal n hn).IsFace
      (secondStageFourthRimTriangle n hn i :
        Set (Vertex n)) := by
  exact
    secondStageFourthRimTriangle_isFace_of_centered
      n hn i
      (secondStageFourthRimTriangle_centered n hn i)

/-- Every indexed rim triangle belongs
    to the complete surviving family. -/
theorem secondStageFourthRimTriangle_mem_final
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRimTriangle n hn i ∈
      secondStageThirdCycleFinalTriangles n hn := by
  apply
    (mem_secondStageThirdCycleFinalTriangles_iff
      n hn
      (secondStageFourthRimTriangle n hn i)).2
  constructor
  · exact
      mobiusCenteredTriple_card_three
        n hn
        (secondStageFourthRimCenter n hn i)
        (secondStageFourthRimTriangle n hn i)
        (secondStageFourthRimTriangle_centered n hn i)
  · exact secondStageFourthRimTriangle_isFace n hn i

/-- Every indexed rim triangle belongs
    to the surviving triangle family. -/
theorem secondStageFourthRimTriangles_subset_final
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthRimTriangles n hn ⊆
      secondStageThirdCycleFinalTriangles n hn := by
  classical
  intro t ht
  unfold secondStageFourthRimTriangles at ht
  obtain ⟨i, hi, heq⟩ :=
    Finset.mem_image.mp ht
  rw [← heq]
  exact secondStageFourthRimTriangle_mem_final
    n hn i

/-- Every indexed rim edge is a face
    after the complete third cycle. -/
theorem secondStageFourthRimEdge_isFace_final
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageThirdCycleFinal n hn).IsFace
      (secondStageFourthRimEdge n hn i :
        Set (Vertex n)) := by
  have ht :=
    secondStageFourthRimTriangle_isFace
      n hn i
  apply
    (secondStageThirdCycleFinal n hn).downward_closed
      (secondStageFourthRimTriangle n hn i :
        Set (Vertex n))
      (secondStageFourthRimEdge n hn i :
        Set (Vertex n))
  · intro x hx
    exact secondStageFourthRimEdge_subset
      n hn i hx
  · exact ht

/-- Every indexed rim triangle was
    already a face before the third cycle. -/
theorem secondStageFourthRimTriangle_isFace_base
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStagePathChain n hn n).IsFace
      (secondStageFourthRimTriangle n hn i :
        Set (Vertex n)) := by
  exact
    ((secondStageThirdCycleFinal_isFace_iff
      n hn
      (secondStageFourthRimTriangle n hn i)).mp
      (secondStageFourthRimTriangle_isFace
        n hn i)).1

/-- Each indexed rim edge contains
    exactly two distinct vertices. -/
theorem secondStageFourthRimEdge_card_two
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimEdge n hn i).card = 2 := by
  classical
  let v := secondStageFourthRimCenter n hn i
  let a := secondStageFourthRimRight n hn i
  let b := secondStageFourthRimLeft n hn i
  have htri :
      ({v, a, b} : Finset (Vertex n)).card = 3 := by
    change
      (secondStageFourthRimTriangle n hn i).card = 3
    exact
      mobiusCenteredTriple_card_three
        n hn v
        (secondStageFourthRimTriangle n hn i)
        (secondStageFourthRimTriangle_centered n hn i)
  have hab : a ≠ b := by
    intro h
    have hc := htri
    rw [h] at hc
    by_cases hvb : v = b
    · simp [hvb] at hc
    · simp [hvb] at hc
  change ({a, b} : Finset (Vertex n)).card = 2
  simp [hab]

/-- The endpoints of any indexed rim
    edge are not adjacent in the ladder. -/
theorem secondStageFourthRimEdge_nonadjacent
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    ¬ Adjacent n
      (secondStageFourthRimRight n hn i)
      (secondStageFourthRimLeft n hn i) := by
  classical
  let v := secondStageFourthRimCenter n hn i
  let a := secondStageFourthRimRight n hn i
  let b := secondStageFourthRimLeft n hn i
  have hcenter :=
    secondStageFourthRimTriangle_centered n hn i
  have htri :
      ({v, a, b} : Finset (Vertex n)).card = 3 := by
    change
      (secondStageFourthRimTriangle n hn i).card = 3
    exact
      mobiusCenteredTriple_card_three
        n hn v
        (secondStageFourthRimTriangle n hn i)
        hcenter
  have hane : a ≠ v := by
    intro h
    have hc := htri
    rw [h] at hc
    by_cases hvb : v = b
    · simp [hvb] at hc
    · simp [hvb] at hc
  have hbne : b ≠ v := by
    intro h
    have hc := htri
    rw [h] at hc
    by_cases hva : v = a
    · simp [hva] at hc
    · simp [hane] at hc
  have ha :
      a ∈ secondStageFourthRimTriangle n hn i := by
    change a ∈ ({v, a, b} : Finset (Vertex n))
    simp
  have hb :
      b ∈ secondStageFourthRimTriangle n hn i := by
    change b ∈ ({v, a, b} : Finset (Vertex n))
    simp
  have hva : Adjacent n v a :=
    mobiusCenteredTriple_neighbor_of_mem
      n v a
      (secondStageFourthRimTriangle n hn i)
      hcenter ha hane
  have hvb : Adjacent n v b :=
    mobiusCenteredTriple_neighbor_of_mem
      n v b
      (secondStageFourthRimTriangle n hn i)
      hcenter hb hbne
  intro hab
  exact
    (mobius_triangle_free n hn v a b)
      ⟨hva, hab, adjacent_symmetric n v b hvb⟩

/-- Every indexed rim edge belongs
    to the surviving edge family. -/
theorem secondStageFourthRimEdge_mem_final
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRimEdge n hn i ∈
      secondStageThirdCycleFinalEdges n hn := by
  apply
    (mem_secondStageThirdCycleFinalEdges_iff
      n hn (secondStageFourthRimEdge n hn i)).2
  exact ⟨
    secondStageFourthRimEdge_card_two n hn i,
    secondStageFourthRimEdge_isFace_final n hn i⟩

/-- All indexed rim edges belong
    to the complete final edge family. -/
theorem secondStageFourthRimEdges_subset_final
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthRimEdges n hn ⊆
      secondStageThirdCycleFinalEdges n hn := by
  classical
  intro e he
  unfold secondStageFourthRimEdges at he
  obtain ⟨i, _, heq⟩ := Finset.mem_image.mp he
  rw [← heq]
  exact secondStageFourthRimEdge_mem_final n hn i

end MobiusTopology
