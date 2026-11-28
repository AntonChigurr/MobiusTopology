import MobiusTopology.StageC_PhaseTwoFullSchedule
import MobiusTopology.StageC_GraphPhaseOneFullSchedule
import Mathlib.Tactic

/-!
# C5: a full two-phase chain in the residual Möbius graph

The new ingredient is an **unconditional preservation invariant**:
phase-I deletions cannot remove any face containing the root.  This
proves the missing initial `active` hypothesis for phase II.

The last theorem is a genuine `PairCollapseChain` in the graph Alexander
dual, with no root-nonedge or internal-nonedge upper facets left.  It does
NOT yet identify the final complex with `graphConeNormalForm`, relate
`mobiusResidualEdges` to the original 6n collapses in D_n, or provide the
geometric homotopy equivalence.

No `sorry`, `admit`, or added axioms.  The user's pinned Lean/mathlib
compiler must verify this candidate.
-/

namespace MobiusTopology
namespace StageC

/-- A phase-I deletion does not affect a face containing the root. -/
theorem GraphPhaseOneState.step_preserves_root_face
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (S : GraphPhaseOneState n hn edges a)
    (u p : Vertex n)
    (hau : a ≠ u) (hap : a ≠ p) (hup : u ≠ p)
    (hnot : ({a, u} : Finset (Vertex n)) ∉ edges)
    (hedge : ({u, p} : Finset (Vertex n)) ∈ edges)
    (hnew : u ∉ S.done)
    (hparent : ({a, p} : Finset (Vertex n)) ∈ edges ∨ p ∈ S.done)
    (s : Set (Vertex n)) (has : a ∈ s)
    (hs : S.K.IsFace s) :
    (S.step u p hau hap hup hnot hedge hnew hparent).K.IsFace s := by
  classical
  -- Both faces deleted in phase I avoid the chosen root.
  dsimp only [GraphPhaseOneState.step]
  change S.K.IsFace s ∧
    s ≠ (graphPhaseOneUpper n a u : Set (Vertex n)) ∧
    s ≠ (graphPhaseOneLower n a u p : Set (Vertex n))
  refine ⟨hs, ?_, ?_⟩
  · intro hEq
    have haUpper : a ∈ (graphPhaseOneUpper n a u : Finset (Vertex n)) := by
      have h : a ∈ (graphPhaseOneUpper n a u : Set (Vertex n)) := by
        rw [← hEq]
        exact has
      exact h
    have hNot : a ∉ graphPhaseOneUpper n a u := by
      simp [graphPhaseOneUpper, graphOutsideRoot]
    exact hNot haUpper
  · intro hEq
    have haLower : a ∈ (graphPhaseOneLower n a u p : Finset (Vertex n)) := by
      have h : a ∈ (graphPhaseOneLower n a u p : Set (Vertex n)) := by
        rw [← hEq]
        exact has
      exact h
    have hNot : a ∉ graphPhaseOneLower n a u p := by
      simp [graphPhaseOneLower, graphPhaseOneUpper, graphOutsideRoot]
    exact hNot haLower

/-- Execute a full phase-I plan, retaining proof that *every* original
root-containing face survives.  No extra assumptions are imposed on the plan. -/
noncomputable def GraphPhaseOnePlan.executeRootSafe
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    {D : Finset (Vertex n)}
    (plan : GraphPhaseOnePlan n hn edges a D) :
    { S : GraphPhaseOneState n hn edges a //
        S.done = D ∧
        ∀ s : Set (Vertex n), a ∈ s →
          (graphDualCutComplex n hn edges).IsFace s → S.K.IsFace s } := by
  induction plan with
  | empty =>
      refine ⟨GraphPhaseOneState.start n hn edges a, rfl, ?_⟩
      intro s _ hs
      exact hs
    | push u parent hau hap hup hnot hedge hnew hparent ih =>
      rcases ih with ⟨S, hdonePrev, hinvPrev⟩
      have hnew' : u ∉ S.done := by
        rw [hdonePrev]
        exact hnew
      have hp' : ({a, parent} : Finset (Vertex n)) ∈ edges ∨
          parent ∈ S.done := by
        rcases hparent with hroot | hdone
        · exact Or.inl hroot
        · right
          rw [hdonePrev]
          exact hdone
      let S' := S.step u parent hau hap hup hnot hedge hnew' hp'
      refine ⟨S', ?_, ?_⟩
      · change insert u S.done = insert u _
        exact congrArg
          (fun T : Finset (Vertex n) => insert u T)
          hdonePrev
      · intro s has hs
        exact S.step_preserves_root_face u parent
          hau hap hup hnot hedge hnew' hp' s has
          (hinvPrev s has hs)
/-- A complete phase-I plan leaves every phase-II upper face in place.
This is the missing initial invariant of `GraphPhaseTwoState.start`. -/
theorem GraphPhaseOnePlan.phaseTwo_upper_survives
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (plan : GraphPhaseOnePlan n hn edges a
      (graphPhaseOneTargets n edges a))
    (e : Finset (Vertex n))
    (he : e ∈ graphPhaseTwoTargets n edges a) :
    plan.executeRootSafe.1.K.IsFace
      (graphPhaseTwoUpper n a e : Set (Vertex n)) := by
  have hcard : e.card = 2 := (Finset.mem_filter.mp he).2.1
  have ha : a ∉ e := (Finset.mem_filter.mp he).2.2.1
  have hmissing : e ∉ edges := (Finset.mem_filter.mp he).2.2.2
  have hOrig : (graphDualCutComplex n hn edges).IsFace
      (graphPhaseTwoUpper n a e : Set (Vertex n)) :=
    (graphDualCutComplex_face_iff n hn edges _).2
      (graphPhaseTwo_upper_is_dual_face n edges a e ha hcard hmissing)
  have has : a ∈ (graphPhaseTwoUpper n a e : Set (Vertex n)) := by
    simp [graphPhaseTwoUpper]
  exact plan.executeRootSafe.2.2 _ has hOrig

/-- A complete phase-I plan can be followed by all phase-II removals,
with a *single* checked chain from the graph dual to the final complex. -/
theorem GraphPhaseOnePlan.to_full_two_phase_chain
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (plan : GraphPhaseOnePlan n hn edges a
      (graphPhaseOneTargets n edges a)) :
    ∃ L : CutComplex n,
      PairCollapseChain n (graphDualCutComplex n hn edges) L ∧
      (∀ u : Vertex n, a ≠ u →
        ¬ L.IsFace (graphPhaseOneUpper n a u : Set (Vertex n))) ∧
      (∀ e : Finset (Vertex n), e ∈ graphPhaseTwoTargets n edges a →
        ¬ L.IsFace (graphPhaseTwoUpper n a e : Set (Vertex n))) := by
  classical
  let S1 := plan.executeRootSafe.1
  have hDone : S1.done = graphPhaseOneTargets n edges a :=
    plan.executeRootSafe.2.1
  have hroot : ∀ u : Vertex n, a ≠ u →
      ¬ S1.K.IsFace (graphPhaseOneUpper n a u : Set (Vertex n)) := by
    intro u hau
    by_cases hedge : ({a, u} : Finset (Vertex n)) ∈ edges
    · intro hs
      have hsOrig : (graphDualCutComplex n hn edges).IsFace
          (graphPhaseOneUpper n a u : Set (Vertex n)) :=
        S1.chain.face_subset _ hs
      exact (graphPhaseOne_root_edge_absent n hn edges a u hau hedge) hsOrig
    · have ht : u ∈ graphPhaseOneTargets n edges a := by
        simp [graphPhaseOneTargets, hau, hedge]
      have hd : u ∈ S1.done := by
        rw [hDone]
        exact ht
      exact S1.gone u hd
  have hactive : ∀ e : Finset (Vertex n),
      e ∈ graphPhaseTwoTargets n edges a →
      S1.K.IsFace (graphPhaseTwoUpper n a e : Set (Vertex n)) := by
    intro e he
    exact plan.phaseTwo_upper_survives e he
  let S2 : GraphPhaseTwoState n hn edges a :=
    GraphPhaseTwoState.start n hn edges a S1.K S1.chain hroot hactive
  have hEmpty : S2.done = ∅ := rfl
  obtain ⟨Sfinal, _, hAll⟩ := S2.runAll_upper_absent hEmpty
  exact ⟨Sfinal.K, Sfinal.chain, Sfinal.rootGone, hAll⟩

/-- The two phases are completed, uniformly for the explicit residual
Möbius graph on 2n vertices, with no edge-fact hypotheses. -/
theorem mobiusResidual_full_two_phase_chain
    (n : ℕ) (hn : 4 ≤ n) :
    ∃ L : CutComplex n,
      PairCollapseChain n
        (graphDualCutComplex n hn (mobiusResidualEdges n)) L ∧
      (∀ u : Vertex n, mobiusPlanRoot n hn ≠ u →
        ¬ L.IsFace
          (graphPhaseOneUpper n (mobiusPlanRoot n hn) u : Set (Vertex n))) ∧
      (∀ e : Finset (Vertex n),
        e ∈ graphPhaseTwoTargets n (mobiusResidualEdges n)
          (mobiusPlanRoot n hn) →
        ¬ L.IsFace
          (graphPhaseTwoUpper n (mobiusPlanRoot n hn) e : Set (Vertex n))) := by
  classical
  obtain ⟨plan⟩ := mobiusFiveRootPlan n hn _ (mobiusResidual_rootFacts n hn)
  exact plan.to_full_two_phase_chain

end StageC
end MobiusTopology
