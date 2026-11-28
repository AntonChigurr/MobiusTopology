import MobiusTopology.RimCandidateGeometry

/-!
# Survival of the rim candidate in the reduced complex

Extracted from `SecondStageCollapses.lean` lines 6316-6513.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- The fourth-cycle candidate triangle
    belongs to the triangle family
    before the third cycle. -/
theorem secondStageFourthCycleCandidateTriangle_in_base
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthCycleCandidateTriangle n hn ∈
      secondStageFinalTriangles n hn := by
  classical
  let v : Vertex n :=
    squareIndexVertex n hn 0
  have hvunused :
      v ∉ secondStageUsedCenters n hn := by
    exact secondStageZero_unused n hn
  have hrem :
      secondStageFourthCycleCandidateTriangle n hn ∈
        secondStageCenteredRemaining n hn v := by
    rw [secondStageCenteredRemaining_unused_eq
      n hn v hvunused]
    exact
      secondStageFourthCycleCandidateTriangle_centered
        n hn
  exact
    ((mem_secondStageCenteredRemaining_iff
      n hn v
      (secondStageFourthCycleCandidateTriangle n hn)
      ).mp hrem).1

/-- The candidate triangle is a face
    of the complex before the third cycle. -/
theorem secondStageFourthCycleCandidateTriangle_isFace_base
    (n : ℕ) (hn : n ≥ 4) :
    (secondStagePathChain n hn n).IsFace
      ((secondStageFourthCycleCandidateTriangle n hn)
        : Set (Vertex n)) := by
  have hmem :=
    secondStageFourthCycleCandidateTriangle_in_base
      n hn
  rw [secondStageFinalTriangles_eq_remaining
    n hn] at hmem
  exact
    ((mem_secondStageRemainingTriangles_iff
      n hn
      (secondStageFourthCycleCandidateTriangle n hn)
    ).mp hmem).2

/-- The candidate edge is a face
    before the third cycle. -/
theorem secondStageFourthCycleCandidateEdge_isFace_base
    (n : ℕ) (hn : n ≥ 4) :
    (secondStagePathChain n hn n).IsFace
      ((secondStageFourthCycleCandidateEdge n hn)
        : Set (Vertex n)) := by
  have ht :=
    secondStageFourthCycleCandidateTriangle_isFace_base
      n hn
  have hs :
      (secondStageFourthCycleCandidateEdge n hn :
        Set (Vertex n)) ⊆
      (secondStageFourthCycleCandidateTriangle n hn :
        Set (Vertex n)) := by
    intro x hx
    exact
      secondStageFourthCycleCandidateEdge_subset
        n hn hx
  exact
    (secondStagePathChain n hn n).downward_closed
      (secondStageFourthCycleCandidateTriangle n hn :
        Set (Vertex n))
      (secondStageFourthCycleCandidateEdge n hn :
        Set (Vertex n))
      hs ht

/-- The candidate triangle was not
    selected for the third cycle. -/
theorem secondStageFourthCycleCandidateTriangle_not_selected
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthCycleCandidateTriangle n hn ∉
      secondStageThirdTriangles n hn := by
  classical
  intro hselected
  obtain ⟨v, hv, hunique⟩ :=
    secondStageFinalTriangles_unique_center
      n hn
      (secondStageFourthCycleCandidateTriangle n hn)
      (secondStageFourthCycleCandidateTriangle_in_base
        n hn)
  have hc0 :
      secondStageFourthCycleCandidateTriangle n hn ∈
        mobiusCenteredTriples n
          (squareIndexVertex n hn 0) :=
    secondStageFourthCycleCandidateTriangle_centered
      n hn
  unfold secondStageThirdTriangles at hselected
  obtain ⟨i, _, hti⟩ :=
    Finset.mem_image.mp hselected
  have hci :
      secondStageFourthCycleCandidateTriangle n hn ∈
        mobiusCenteredTriples n
          (squareIndexVertex n hn (i.val + 1)) := by
    rw [← hti]
    exact secondStageThirdTriangle_centered n hn i
  have hcenters :
      squareIndexVertex n hn 0 =
        squareIndexVertex n hn (i.val + 1) := by
    calc
      squareIndexVertex n hn 0 = v :=
        hunique _ hc0
      _ = squareIndexVertex n hn (i.val + 1) :=
        (hunique _ hci).symm
  have h0 :
      (squareIndexVertex n hn 0).val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hiBound : i.val < n := i.isLt
  have hiVal :
      (squareIndexVertex n hn (i.val + 1)).val =
        i.val + 1 := by
    change
      (i.val + 1) % (2 * n) = i.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hv := congrArg Fin.val hcenters
  rw [h0, hiVal] at hv
  omega

/-- The candidate triangle survives
    the complete third cycle. -/
theorem secondStageFourthCycleCandidateTriangle_isFace_final
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleFinal n hn).IsFace
      ((secondStageFourthCycleCandidateTriangle n hn)
        : Set (Vertex n)) := by
  apply
    (secondStageThirdCycleFinal_triangle_isFace_iff
      n hn
      (secondStageFourthCycleCandidateTriangle n hn)
      (secondStageFourthCycleCandidateTriangle_card
        n hn)).2
  constructor
  · exact
      secondStageFourthCycleCandidateTriangle_isFace_base
        n hn
  · exact
      secondStageFourthCycleCandidateTriangle_not_selected
        n hn

/-- The candidate edge also survives
    the complete third cycle. -/
theorem secondStageFourthCycleCandidateEdge_isFace_final
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleFinal n hn).IsFace
      ((secondStageFourthCycleCandidateEdge n hn)
        : Set (Vertex n)) := by
  have ht :=
    secondStageFourthCycleCandidateTriangle_isFace_final
      n hn
  have hs :
      (secondStageFourthCycleCandidateEdge n hn :
        Set (Vertex n)) ⊆
      (secondStageFourthCycleCandidateTriangle n hn :
        Set (Vertex n)) := by
    intro x hx
    exact
      secondStageFourthCycleCandidateEdge_subset
        n hn hx
  exact
    (secondStageThirdCycleFinal n hn).downward_closed
      (secondStageFourthCycleCandidateTriangle n hn :
        Set (Vertex n))
      (secondStageFourthCycleCandidateEdge n hn :
        Set (Vertex n))
      hs ht

/-- The candidate belongs to the complete
    final triangle and edge families. -/
theorem secondStageFourthCycleCandidate_membership
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthCycleCandidateTriangle n hn ∈
      secondStageThirdCycleFinalTriangles n hn ∧
    secondStageFourthCycleCandidateEdge n hn ∈
      secondStageThirdCycleFinalEdges n hn := by
  constructor
  · apply
      (mem_secondStageThirdCycleFinalTriangles_iff
        n hn
        (secondStageFourthCycleCandidateTriangle n hn)).2
    exact ⟨
      secondStageFourthCycleCandidateTriangle_card n hn,
      secondStageFourthCycleCandidateTriangle_isFace_final
        n hn⟩
  · apply
      (mem_secondStageThirdCycleFinalEdges_iff
        n hn
        (secondStageFourthCycleCandidateEdge n hn)).2
    exact ⟨
      secondStageFourthCycleCandidateEdge_card n hn,
      secondStageFourthCycleCandidateEdge_isFace_final
        n hn⟩

end MobiusTopology
