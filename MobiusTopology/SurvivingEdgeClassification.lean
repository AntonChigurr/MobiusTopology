import MobiusTopology.SurvivingTriangleAccounting

/-!
# Classification of surviving and deleted two-vertex faces

Extracted from `SecondStageCollapses.lean` lines 5646-5767.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- All two-vertex faces of the
    complex after the complete
    third-cycle collapse sequence. -/
noncomputable def secondStageThirdCycleFinalEdges
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    (Finset.univ :
      Finset (Finset (Vertex n))).filter
        (fun e =>
          e.card = 2 ∧
          (secondStageThirdCycleFinal n hn).IsFace
            (e : Set (Vertex n)))

/-- Exact characterization of the
    remaining edges in the final
    third-cycle complex. -/
theorem mem_secondStageThirdCycleFinalEdges_iff
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n)) :
    e ∈ secondStageThirdCycleFinalEdges n hn ↔
      e.card = 2 ∧
      (secondStageThirdCycleFinal n hn).IsFace
        (e : Set (Vertex n)) := by
  classical
  simp [secondStageThirdCycleFinalEdges]

/-- A two-vertex face survives the
    complete third-cycle collapse
    exactly when it belongs to the
    starting complex and was not removed. -/
theorem secondStageThirdCycleFinal_edge_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n))
    (hcard : e.card = 2) :
    (secondStageThirdCycleFinal n hn).IsFace
      (e : Set (Vertex n)) ↔
    (secondStagePathChain n hn n).IsFace
      (e : Set (Vertex n)) ∧
    e ∉ secondStageThirdCycleRemoved n hn
      (secondStageThirdCycleIndices n) ∧
    e ≠ secondStageLastEdge n hn := by
  classical
  have hne :
      e ≠ secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n) := by
    intro heq
    have htri :=
      secondStageThirdTriangle_card_three
        n hn
        (⟨n - 1, by omega⟩ : Fin n)
    rw [← heq] at htri
    omega
  rw [secondStageThirdCycleFinal_isFace_iff
    n hn e]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · rintro ⟨hface, hnotRemoved, hnotLastEdge⟩
    exact ⟨hface, hnotRemoved, hnotLastEdge, hne⟩

/-- A removed face of cardinality two
    must be one of the selected
    third-cycle edges. -/
theorem secondStageThirdCycleRemoved_card_two_iff
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n))
    (hcard : e.card = 2) :
    e ∈ secondStageThirdCycleRemoved n hn
      (secondStageThirdCycleIndices n) ↔
    ∃ i ∈ secondStageThirdCycleIndices n,
      e = secondStageThirdCycleEdge n hn i := by
  classical
  rw [mem_secondStageThirdCycleRemoved_iff]
  constructor
  · rintro ⟨i, hi, heq⟩
    refine ⟨i, hi, ?_⟩
    rcases heq with hedge | htriangle
    · exact hedge
    · have htri :=
        secondStageThirdTriangle_card_three
          n hn i
      rw [htriangle] at hcard
      omega
  · rintro ⟨i, hi, hedge⟩
    exact ⟨i, hi, Or.inl hedge⟩

/-- The final selected edge is distinct
    from every edge removed during
    the first n-1 third-cycle collapses. -/
theorem secondStageLastEdge_ne_selected
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (hi :
      i ∈ secondStageThirdCycleIndices n) :
    secondStageLastEdge n hn ≠
      secondStageThirdCycleEdge n hn i := by
  classical
  have hface :=
    secondStageLastEdge_isFace_full_chain
      n hn
  have hnotRemoved :
      secondStageLastEdge n hn ∉
        secondStageThirdCycleRemoved n hn
          (secondStageThirdCycleIndices n) :=
    ((secondStageThirdCycleAfter_isFace_iff
      n hn
      (secondStageThirdCycleIndices n)
      (by
        intro j hj
        exact hj)
      (secondStageLastEdge n hn)).mp hface).2
  intro heq
  apply hnotRemoved
  exact
    (mem_secondStageThirdCycleRemoved_iff
      n hn
      (secondStageThirdCycleIndices n)
      (secondStageLastEdge n hn)).2
      ⟨i, hi, Or.inl heq⟩

end MobiusTopology
