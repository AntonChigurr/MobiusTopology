import MobiusTopology.LastEdgeGeometry

/-!
# Final elementary collapse and resulting complex

Extracted from `SecondStageCollapses.lean` lines 5105-5358.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- The last candidate edge is contained
    in exactly one triangle of the
    second-stage final triangle family. -/
theorem secondStageLastEdge_unique_triangle
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hu :
      u ∈ secondStageFinalTriangles n hn)
    (hsub :
      secondStageLastEdge n hn ⊆ u) :
    u = secondStageThirdTriangle n hn
      (⟨n - 1, by omega⟩ : Fin n) := by
  classical
  obtain ⟨v, hv⟩ :=
    secondStageFinalTriangles_has_center
      n hn u hu
  have hcases :=
    secondStageLastEdge_center_cases
      n hn u v hv hsub
  rcases hcases with hfirst | hlast
  · -- The center cannot be vertex 1.
    rw [hfirst] at hv
    have hcenter0 :
        u ∈ mobiusCenteredTriples n
          (squareIndexVertex n hn
            ((⟨0, by omega⟩ : Fin n).val + 1)) := by
      simpa using hv
    have heq :
        u = secondStageThirdTriangle n hn
          (⟨0, by omega⟩ : Fin n) :=
      secondStageTriangle_at_used_center_eq_third
        n hn
        (⟨0, by omega⟩ : Fin n)
        u hu hcenter0
    have hbad :
        secondStageLastEdge n hn ⊆
          secondStageThirdTriangle n hn
            (⟨0, by omega⟩ : Fin n) := by
      rw [← heq]
      exact hsub
    exact False.elim
      ((secondStageLastEdge_not_subset_zero
        n hn) hbad)
  · -- The center must be vertex n.
    rw [hlast] at hv
    let j : Fin n := ⟨n - 1, by omega⟩
    have hjval :
        j.val + 1 = n := by
      dsimp [j]
      omega
    have hcenterLast :
        u ∈ mobiusCenteredTriples n
          (squareIndexVertex n hn
            (j.val + 1)) := by
      rw [hjval]
      exact hv
    change
      u = secondStageThirdTriangle n hn j
    exact
      secondStageTriangle_at_used_center_eq_third
        n hn j u hu hcenterLast

/-- The last indexed third triangle
    admits an elementary collapse
    along its selected candidate edge
    in the starting third-cycle complex. -/
theorem secondStageLastEdge_base_collapse_pair
    (n : ℕ) (hn : n ≥ 4) :
    IsElementaryCollapsePair n
      (secondStagePathChain n hn n)
      (secondStageLastEdge n hn)
      (secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n)) := by
  classical
  let j : Fin n := ⟨n - 1, by omega⟩
  exact
    secondStage_free_edge_of_unique_triangle
      n hn
      (secondStageLastEdge n hn)
      (secondStageThirdTriangle n hn j)
      (secondStageLastEdge_card_two n hn)
      (secondStageThirdTriangle_card_three
        n hn j)
      (secondStageThirdTriangle_isFace
        n hn j)
      (secondStageLastEdge_subset n hn)
      (secondStageLastEdge_unique_triangle n hn)

/-- The last third-cycle collapse pair
    remains elementary after all other
    indexed third-cycle collapses. -/
theorem secondStageLastEdge_final_collapse_pair
    (n : ℕ) (hn : n ≥ 4) :
    IsElementaryCollapsePair n
      (secondStageThirdCycleAfter n hn
        (secondStageThirdCycleIndices n)
        (by
          intro i hi
          exact hi))
      (secondStageLastEdge n hn)
      (secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n)) := by
  classical
  have hpair :=
    secondStageLastEdge_base_collapse_pair
      n hn
  rcases hpair with
    ⟨hfacee, hfacet, hnonempty,
      hproper, hcard, hunique⟩
  refine ⟨?_, ?_, hnonempty,
    hproper, hcard, ?_⟩
  · exact
      secondStageLastEdge_isFace_full_chain
        n hn
  · exact
      secondStageLastTriangle_survives_full_chain
        n hn
  · intro ρ hρ hρe
    let u : Finset (Vertex n) :=
      Finset.univ.filter
        (fun x : Vertex n => x ∈ ρ)
    have hu_set :
        (u : Set (Vertex n)) = ρ := by
      ext x
      simp [u]
    have hρu :
        (secondStageThirdCycleAfter n hn
          (secondStageThirdCycleIndices n)
          (by
            intro i hi
            exact hi)).IsFace
          (u : Set (Vertex n)) := by
      rw [hu_set]
      exact hρ
    have hbase_u :
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)) :=
      ((secondStageThirdCycleAfter_isFace_iff
        n hn
        (secondStageThirdCycleIndices n)
        (by
          intro i hi
          exact hi)
        u).mp hρu).1
    have hbase :
        (secondStagePathChain n hn n).IsFace
          ρ := by
      rw [← hu_set]
      exact hbase_u
    exact hunique ρ hbase hρe

/-- The complete third-cycle collapse
    sequence, including the last
    remaining indexed triangle. -/
theorem secondStageThirdCycle_complete_chain
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStagePathChain n hn n)
      (collapsedComplex n
        (secondStageThirdCycleAfter n hn
          (secondStageThirdCycleIndices n)
          (by
            intro i hi
            exact hi))
        (secondStageLastEdge n hn)
        (secondStageThirdTriangle n hn
          (⟨n - 1, by omega⟩ : Fin n))
        (secondStageLastEdge_final_collapse_pair
          n hn)) := by
  classical
  apply Relation.ReflTransGen.tail
    (secondStageThirdCycle_full_chain n hn)
  refine ⟨
    secondStageLastEdge n hn,
    secondStageThirdTriangle n hn
      (⟨n - 1, by omega⟩ : Fin n),
    secondStageLastEdge_final_collapse_pair n hn,
    ?_
  ⟩
  rfl

/-- The complex obtained after all
    third-cycle elementary collapses,
    including the last triangle. -/
noncomputable def secondStageThirdCycleFinal
    (n : ℕ) (hn : n ≥ 4) :
    CutComplex n :=
  collapsedComplex n
    (secondStageThirdCycleAfter n hn
      (secondStageThirdCycleIndices n)
      (by
        intro i hi
        exact hi))
    (secondStageLastEdge n hn)
    (secondStageThirdTriangle n hn
      (⟨n - 1, by omega⟩ : Fin n))
    (secondStageLastEdge_final_collapse_pair
      n hn)

/-- The complete third-cycle collapse
    sequence reaches the named
    final complex. -/
theorem secondStageThirdCycle_reaches_final
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStagePathChain n hn n)
      (secondStageThirdCycleFinal n hn) := by
  exact secondStageThirdCycle_complete_chain
    n hn

/-- Exact characterization of the faces
    in the final third-cycle complex. -/
theorem secondStageThirdCycleFinal_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    (secondStageThirdCycleFinal n hn).IsFace
      (u : Set (Vertex n)) ↔
    (secondStagePathChain n hn n).IsFace
      (u : Set (Vertex n)) ∧
    u ∉ secondStageThirdCycleRemoved n hn
      (secondStageThirdCycleIndices n) ∧
    u ≠ secondStageLastEdge n hn ∧
    u ≠ secondStageThirdTriangle n hn
      (⟨n - 1, by omega⟩ : Fin n) := by
  classical
  change
    ((secondStageThirdCycleAfter n hn
        (secondStageThirdCycleIndices n)
        (by simp)).IsFace
          (u : Set (Vertex n)) ∧
     (u : Set (Vertex n)) ≠
       (secondStageLastEdge n hn :
         Set (Vertex n)) ∧
     (u : Set (Vertex n)) ≠
       (secondStageThirdTriangle n hn
         (⟨n - 1, by omega⟩ : Fin n) :
           Set (Vertex n))) ↔
    ((secondStagePathChain n hn n).IsFace
       (u : Set (Vertex n)) ∧
     u ∉ secondStageThirdCycleRemoved n hn
       (secondStageThirdCycleIndices n) ∧
     u ≠ secondStageLastEdge n hn ∧
     u ≠ secondStageThirdTriangle n hn
       (⟨n - 1, by omega⟩ : Fin n))
  rw [secondStageThirdCycleAfter_isFace_iff
    n hn
    (secondStageThirdCycleIndices n)
    (by
      intro j hj
      exact hj)
    u]
  simp only [ne_eq, Finset.coe_inj]
  tauto

end MobiusTopology
