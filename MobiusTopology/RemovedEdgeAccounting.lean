import MobiusTopology.SurvivingEdgeClassification

/-!
# Counting all removed edges of the cycle

Extracted from `SecondStageCollapses.lean` lines 5768-5911.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- Edges selected by the first
    n-1 third-cycle collapses. -/
noncomputable def secondStageThirdCycleSelectedEdges
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  (secondStageThirdCycleIndices n).image
    (secondStageThirdCycleEdge n hn)

/-- Exactly n-1 distinct edges
    are selected before the final
    third-cycle collapse. -/
theorem secondStageThirdCycleSelectedEdges_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleSelectedEdges
      n hn).card = n - 1 := by
  classical
  unfold secondStageThirdCycleSelectedEdges
  calc
    ((secondStageThirdCycleIndices n).image
      (secondStageThirdCycleEdge n hn)).card =
        (secondStageThirdCycleIndices n).card := by
          exact Finset.card_image_of_injective _
            (secondStageThirdCycleEdge_injective n hn)
    _ = n - 1 :=
      secondStageThirdCycleIndices_card n hn

/-- Membership in the selected edge family. -/
theorem mem_secondStageThirdCycleSelectedEdges_iff
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n)) :
    e ∈ secondStageThirdCycleSelectedEdges n hn ↔
      ∃ i ∈ secondStageThirdCycleIndices n,
        e = secondStageThirdCycleEdge n hn i := by
  classical
  unfold secondStageThirdCycleSelectedEdges
  constructor
  · intro he
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp he
    exact ⟨i, hi, h.symm⟩
  · rintro ⟨i, hi, he⟩
    exact Finset.mem_image.mpr
      ⟨i, hi, he.symm⟩

/-- The last edge is not among
    the previously selected edges. -/
theorem secondStageLastEdge_not_mem_selected
    (n : ℕ) (hn : n ≥ 4) :
    secondStageLastEdge n hn ∉
      secondStageThirdCycleSelectedEdges n hn := by
  classical
  intro h
  obtain ⟨i, hi, heq⟩ :=
    (mem_secondStageThirdCycleSelectedEdges_iff
      n hn (secondStageLastEdge n hn)).mp h
  exact (secondStageLastEdge_ne_selected
    n hn i hi) heq

/-- All edges removed during
    the complete third collapse cycle. -/
noncomputable def secondStageThirdCycleAllRemovedEdges
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  insert (secondStageLastEdge n hn)
    (secondStageThirdCycleSelectedEdges n hn)

/-- Exact membership in the complete
    removed edge family. -/
theorem mem_secondStageThirdCycleAllRemovedEdges_iff
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n)) :
    e ∈ secondStageThirdCycleAllRemovedEdges n hn ↔
      e = secondStageLastEdge n hn ∨
      ∃ i ∈ secondStageThirdCycleIndices n,
        e = secondStageThirdCycleEdge n hn i := by
  classical
  unfold secondStageThirdCycleAllRemovedEdges
  rw [Finset.mem_insert]
  rw [mem_secondStageThirdCycleSelectedEdges_iff]

/-- Exactly n distinct edges are
    removed during the third cycle. -/
theorem secondStageThirdCycleAllRemovedEdges_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleAllRemovedEdges
      n hn).card = n := by
  classical
  unfold secondStageThirdCycleAllRemovedEdges
  rw [Finset.card_insert_of_notMem
    (secondStageLastEdge_not_mem_selected n hn)]
  rw [secondStageThirdCycleSelectedEdges_card n hn]
  omega

/-- An edge survives the complete
    third cycle exactly when it is
    an original edge not selected
    for removal. -/
theorem mem_secondStageThirdCycleFinalEdges_precise_iff
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n)) :
    e ∈ secondStageThirdCycleFinalEdges n hn ↔
      e.card = 2 ∧
      (secondStagePathChain n hn n).IsFace
        (e : Set (Vertex n)) ∧
      e ∉ secondStageThirdCycleAllRemovedEdges
        n hn := by
  classical
  rw [mem_secondStageThirdCycleFinalEdges_iff]
  constructor
  · rintro ⟨hc, hf⟩
    obtain ⟨hb, hnotRem, hnotLast⟩ :=
      (secondStageThirdCycleFinal_edge_isFace_iff
        n hn e hc).mp hf
    refine ⟨hc, hb, ?_⟩
    intro hmem
    rcases
      (mem_secondStageThirdCycleAllRemovedEdges_iff
        n hn e).mp hmem with hl | ⟨i, hi, heq⟩
    · exact hnotLast hl
    · apply hnotRem
      apply
        (secondStageThirdCycleRemoved_card_two_iff
          n hn e hc).2
      exact ⟨i, hi, heq⟩
  · rintro ⟨hc, hb, hnot⟩
    refine ⟨hc, ?_⟩
    apply
      (secondStageThirdCycleFinal_edge_isFace_iff
        n hn e hc).2
    refine ⟨hb, ?_, ?_⟩
    · intro hr
      apply hnot
      apply
        (mem_secondStageThirdCycleAllRemovedEdges_iff
          n hn e).2
      right
      exact
        (secondStageThirdCycleRemoved_card_two_iff
          n hn e hc).mp hr
    · intro hl
      apply hnot
      exact
        (mem_secondStageThirdCycleAllRemovedEdges_iff
          n hn e).2 (Or.inl hl)

end MobiusTopology
