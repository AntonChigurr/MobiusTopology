import MobiusTopology.TriangleRemovalComplex

/-!
# Complete indexed sequence of elementary collapses

Extracted from `SecondStageCollapses.lean` lines 4470-4572.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- Adding an unused valid third-cycle
    index gives one elementary collapse. -/
theorem secondStageThirdCycle_one_step
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n)
    (i : Fin n)
    (hi :
      i ∈ secondStageThirdCycleIndices n)
    (hnot : i ∉ S) :
    OneStepCollapse n
      (secondStageThirdCycleAfter
        n hn S hvalid)
      (secondStageThirdCycleAfter
        n hn (insert i S)
        (by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hi
          · exact hvalid hj)) := by
  classical
  refine ⟨
    secondStageThirdCycleEdge n hn i,
    secondStageThirdTriangle n hn i,
    secondStageThirdCycle_pair_after
      n hn S hvalid i hi hnot,
    ?_
  ⟩
  exact
    (secondStageThirdCycleAfter_insert_eq_collapsed
      n hn S hvalid i hi hnot).symm


/-- Every valid finite family of
    third-cycle collapse pairs can
    be removed by a finite sequence
    of elementary collapses. -/
theorem secondStageThirdCycle_chain_to
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStagePathChain n hn n)
      (secondStageThirdCycleAfter
        n hn S hvalid) := by
  classical
  have hchain :
      ∀ (T : Finset (Fin n))
        (hT :
          T ⊆ secondStageThirdCycleIndices n),
        Relation.ReflTransGen (OneStepCollapse n)
          (secondStagePathChain n hn n)
          (secondStageThirdCycleAfter
            n hn T hT) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro hT
        rw [secondStageThirdCycleAfter_empty_eq n hn]
    | @insert i T hnot ih =>
        intro hT
        have hTsub :
            T ⊆ secondStageThirdCycleIndices n := by
          intro j hj
          apply hT
          exact Finset.mem_insert_of_mem hj
        have hi :
            i ∈ secondStageThirdCycleIndices n := by
          apply hT
          exact Finset.mem_insert_self i T
        have hprev :=
          ih hTsub
        have hstep :=
          secondStageThirdCycle_one_step
            n hn T hTsub i hi hnot
        exact
          Relation.ReflTransGen.tail
            hprev hstep
  exact hchain S hvalid

/-- The entire valid third-cycle family
    can be removed by a finite sequence
    of elementary collapses. -/
theorem secondStageThirdCycle_full_chain
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStagePathChain n hn n)
      (secondStageThirdCycleAfter
        n hn
        (secondStageThirdCycleIndices n)
        (by
          intro i hi
          exact hi)) := by
  exact
    secondStageThirdCycle_chain_to
      n hn
      (secondStageThirdCycleIndices n)
      (by
        intro i hi
        exact hi)

end MobiusTopology
