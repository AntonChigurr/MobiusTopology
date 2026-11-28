import MobiusTopology.RimCandidateFreePair

/-!
# First rim collapse and remaining triangle count

Extracted from `SecondStageCollapses.lean` lines 6702-6817.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- The complex after the first
    fourth-stage elementary collapse. -/
noncomputable def secondStageFourthCycleFirst
    (n : ℕ) (hn : n ≥ 4) :
    CutComplex n :=
  collapsedComplex n
    (secondStageThirdCycleFinal n hn)
    (secondStageFourthCycleCandidateEdge n hn)
    (secondStageFourthCycleCandidateTriangle n hn)
    (secondStageFourthCycleCandidate_final_pair n hn)

/-- The first fourth-stage reduction
    is an elementary collapse. -/
theorem secondStageFourthCycleFirst_step
    (n : ℕ) (hn : n ≥ 4) :
    OneStepCollapse n
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthCycleFirst n hn) := by
  exact secondStageFourthCycleCandidate_one_step n hn

/-- The new complex is reachable
    from the original third-cycle input. -/
theorem secondStageFourthCycleFirst_reachable
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStagePathChain n hn n)
      (secondStageFourthCycleFirst n hn) := by
  exact Relation.ReflTransGen.tail
    (secondStageThirdCycle_reaches_final n hn)
    (secondStageFourthCycleFirst_step n hn)

/-- Exact face characterization
    after the first fourth-stage collapse. -/
theorem secondStageFourthCycleFirst_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    (secondStageFourthCycleFirst n hn).IsFace
      (u : Set (Vertex n)) ↔
    (secondStageThirdCycleFinal n hn).IsFace
      (u : Set (Vertex n)) ∧
    u ≠ secondStageFourthCycleCandidateEdge n hn ∧
    u ≠ secondStageFourthCycleCandidateTriangle n hn := by
  classical
  change
    ((secondStageThirdCycleFinal n hn).IsFace
      (u : Set (Vertex n)) ∧
     (u : Set (Vertex n)) ≠
       (secondStageFourthCycleCandidateEdge n hn :
         Set (Vertex n)) ∧
     (u : Set (Vertex n)) ≠
       (secondStageFourthCycleCandidateTriangle n hn :
         Set (Vertex n))) ↔ _
  simp only [ne_eq, Finset.coe_inj]

/-- Triangle family after
    the first fourth-stage collapse. -/
noncomputable def secondStageFourthCycleFirstTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    (secondStageThirdCycleFinalTriangles n hn).erase
      (secondStageFourthCycleCandidateTriangle n hn)

/-- The triangle family contains exactly
    all three-vertex faces of the new complex. -/
theorem mem_secondStageFourthCycleFirstTriangles_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    u ∈ secondStageFourthCycleFirstTriangles n hn ↔
      u.card = 3 ∧
      (secondStageFourthCycleFirst n hn).IsFace
        (u : Set (Vertex n)) := by
  classical
  unfold secondStageFourthCycleFirstTriangles
  rw [Finset.mem_erase]
  constructor
  · rintro ⟨hne, hu⟩
    obtain ⟨hc, hf⟩ :=
      (mem_secondStageThirdCycleFinalTriangles_iff
        n hn u).mp hu
    refine ⟨hc, ?_⟩
    apply
      (secondStageFourthCycleFirst_isFace_iff
        n hn u).2
    refine ⟨hf, ?_, hne⟩
    intro he
    have htwo :=
      secondStageFourthCycleCandidateEdge_card n hn
    rw [← he] at htwo
    omega
  · rintro ⟨hc, hf⟩
    obtain ⟨hprev, _, hne⟩ :=
      (secondStageFourthCycleFirst_isFace_iff
        n hn u).mp hf
    exact ⟨hne,
      (mem_secondStageThirdCycleFinalTriangles_iff
        n hn u).2 ⟨hc, hprev⟩⟩

/-- Exactly one triangle was removed
    by the first fourth-stage collapse. -/
theorem secondStageFourthCycleFirstTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFourthCycleFirstTriangles n hn).card +
      1 = 3 * n := by
  classical
  unfold secondStageFourthCycleFirstTriangles
  have hmem :=
    (secondStageFourthCycleCandidate_membership
      n hn).1
  have hcount :=
    Finset.card_erase_add_one hmem
  rw [secondStageThirdCycleFinalTriangles_card
    n hn] at hcount
  exact hcount

end MobiusTopology
