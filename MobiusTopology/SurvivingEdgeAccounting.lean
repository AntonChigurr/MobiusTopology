import MobiusTopology.RemovedEdgeAccounting

/-!
# Complete surviving-edge family and cardinality relations

Extracted from `SecondStageCollapses.lean` lines 5912-6075.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- All edges in the complex before
    the third cycle of collapses. -/
noncomputable def secondStageThirdCycleBaseEdges
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    (Finset.univ :
      Finset (Finset (Vertex n))).filter
        (fun e =>
          e.card = 2 ∧
          (secondStagePathChain n hn n).IsFace
            (e : Set (Vertex n)))

/-- Exact membership in the base
    edge family. -/
theorem mem_secondStageThirdCycleBaseEdges_iff
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n)) :
    e ∈ secondStageThirdCycleBaseEdges n hn ↔
      e.card = 2 ∧
      (secondStagePathChain n hn n).IsFace
        (e : Set (Vertex n)) := by
  classical
  simp [secondStageThirdCycleBaseEdges]

/-- Every edge removed during the
    third cycle was an edge of the
    complex before that cycle. -/
theorem secondStageThirdCycleAllRemovedEdges_subset_base
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdCycleAllRemovedEdges n hn ⊆
      secondStageThirdCycleBaseEdges n hn := by
  classical
  intro e he
  rcases
    (mem_secondStageThirdCycleAllRemovedEdges_iff
      n hn e).mp he with hlast | hselected
  · rw [hlast]
    apply
      (mem_secondStageThirdCycleBaseEdges_iff
        n hn (secondStageLastEdge n hn)).2
    constructor
    · exact secondStageLastEdge_card_two n hn
    · exact
        (secondStageLastEdge_base_collapse_pair
          n hn).1
  · obtain ⟨i, hi, heq⟩ := hselected
    rw [heq]
    apply
      (mem_secondStageThirdCycleBaseEdges_iff
        n hn
        (secondStageThirdCycleEdge n hn i)).2
    constructor
    · exact
        secondStageThirdCycleEdge_card_two
          n hn i
    · exact
        secondStageThirdCycleEdge_isFace
          n hn i

/-- The final edge family is exactly
    the base edge family minus all
    edges removed in the third cycle. -/
theorem secondStageThirdCycleFinalEdges_eq_sdiff
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdCycleFinalEdges n hn =
      secondStageThirdCycleBaseEdges n hn \
        secondStageThirdCycleAllRemovedEdges
          n hn := by
  classical
  ext e
  rw [
    mem_secondStageThirdCycleFinalEdges_precise_iff
      n hn e,
    Finset.mem_sdiff,
    mem_secondStageThirdCycleBaseEdges_iff
      n hn e
  ]
  tauto

/-- The number of surviving edges
    plus n equals the number of
    edges before the third cycle. -/
theorem secondStageThirdCycleFinalEdges_card_add
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleFinalEdges n hn).card +
      n =
    (secondStageThirdCycleBaseEdges n hn).card := by
  classical
  rw [
    secondStageThirdCycleFinalEdges_eq_sdiff
      n hn
  ]
  have hcount :=
    Finset.card_sdiff_add_card_eq_card
      (secondStageThirdCycleAllRemovedEdges_subset_base
        n hn)
  rw [
    secondStageThirdCycleAllRemovedEdges_card
      n hn
  ] at hcount
  exact hcount

/-- Every base edge either survives
    or belongs to the removed family. -/
theorem secondStageThirdCycleBaseEdge_cases
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n)) :
    e ∈ secondStageThirdCycleBaseEdges n hn ↔
      e ∈ secondStageThirdCycleFinalEdges n hn ∨
      e ∈ secondStageThirdCycleAllRemovedEdges n hn := by
  classical
  constructor
  · intro he
    by_cases hr :
        e ∈ secondStageThirdCycleAllRemovedEdges n hn
    · exact Or.inr hr
    · left
      rw [secondStageThirdCycleFinalEdges_eq_sdiff]
      exact Finset.mem_sdiff.mpr ⟨he, hr⟩
  · intro h
    rcases h with hf | hr
    · rw [secondStageThirdCycleFinalEdges_eq_sdiff] at hf
      exact (Finset.mem_sdiff.mp hf).1
    · exact
        secondStageThirdCycleAllRemovedEdges_subset_base
          n hn hr

/-- No removed edge can also
    be a surviving edge. -/
theorem secondStageThirdCycleFinalEdges_disjoint_removed
    (n : ℕ) (hn : n ≥ 4) :
    Disjoint
      (secondStageThirdCycleFinalEdges n hn)
      (secondStageThirdCycleAllRemovedEdges n hn) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e hf hr
  rw [secondStageThirdCycleFinalEdges_eq_sdiff] at hf
  exact (Finset.mem_sdiff.mp hf).2 hr

/-- Exact edge-count difference. -/
theorem secondStageThirdCycleFinalEdges_card_sub
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleFinalEdges n hn).card =
      (secondStageThirdCycleBaseEdges n hn).card - n := by
  have h :=
    secondStageThirdCycleFinalEdges_card_add n hn
  omega

/-- Once the base-edge count is known,
    the final edge-count formula follows. -/
theorem secondStageThirdCycleFinalEdges_count_of_base
    (n : ℕ) (hn : n ≥ 4)
    (hbase :
      (secondStageThirdCycleBaseEdges n hn).card +
        2 * n = 2 * n * n) :
    (secondStageThirdCycleFinalEdges n hn).card +
      3 * n = 2 * n * n := by
  have h :=
    secondStageThirdCycleFinalEdges_card_add n hn
  omega

end MobiusTopology
