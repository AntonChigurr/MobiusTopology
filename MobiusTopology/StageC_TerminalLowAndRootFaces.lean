import MobiusTopology.StageC_TerminalHighFaces
import Mathlib.Tactic

/-!
# C5: root-containing low faces and the exact terminal cone normal form

Mathematical invariant: the graph-dual collapse preserves every root-containing
face of cardinality at most `2*n-3`. This implies preservation of ALL faces of
cardinality at most `2*n-4` by downward closure.

The file assembles this invariant with the already established upper-dimension
bound and `terminal_face_iff_cone_cells`. No new axiom or sorry is introduced.

WARNING: this file has not been compiled in the user's pinned Lean project.
-/

namespace MobiusTopology
namespace StageC

/-- The second phase does not remove a root-containing face below its
maximal dimension. Its upper face has `2*n-2` vertices and its lower
face avoids the root. -/
theorem GraphPhaseTwoState.step_preserves_root_short
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (S : GraphPhaseTwoState n hn edges a)
    (e : Finset (Vertex n))
    (htarget : e ∈ graphPhaseTwoTargets n edges a)
    (hnew : e ∉ S.done)
    (s : Finset (Vertex n))
    (has : a ∈ s)
    (hsmall : s.card ≤ (2 * n - 4) + 1)
    (hs : S.K.IsFace (s : Set (Vertex n))) :
    (S.step e htarget hnew).K.IsFace (s : Set (Vertex n)) := by
  classical
  have he : e.card = 2 := (Finset.mem_filter.mp htarget).2.1
  let u : Vertex n := Classical.choose (Finset.card_eq_two.mp he)
  let v : Vertex n :=
    Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp he))
  have heq : e = ({u, v} : Finset (Vertex n)) :=
    (Classical.choose_spec
      (Classical.choose_spec (Finset.card_eq_two.mp he))).2
  have ha : a ∉ e := (Finset.mem_filter.mp htarget).2.2.1
  have haPair : a ∉ ({u, v} : Finset (Vertex n)) := by
    simpa [heq] using ha
  have hupperCard :
      (graphPhaseTwoUpper n a ({u, v} : Finset (Vertex n))).card =
        2*n-2 := by
    rw [← heq]
    exact graphPhaseTwo_upper_card_exact n hn a e he ha
  have hnotLower : a ∉
      graphPhaseTwoLower n a ({u, v} : Finset (Vertex n)) :=
    graphPhaseTwo_apex_not_mem_lower n a _
  have hnotUpper :
      (s : Set (Vertex n)) ≠
        (graphPhaseTwoUpper n a ({u, v} : Finset (Vertex n)) :
          Set (Vertex n)) := by
    intro heqSet
    have heqFin : s = graphPhaseTwoUpper n a ({u,v} : Finset (Vertex n)) := by
      exact_mod_cast heqSet
    have hc := congrArg Finset.card heqFin
    omega
  have hnotLowerFace :
      (s : Set (Vertex n)) ≠
        (graphPhaseTwoLower n a ({u, v} : Finset (Vertex n)) :
          Set (Vertex n)) := by
    intro heqSet
    have hmem : a ∈ graphPhaseTwoLower n a ({u, v} : Finset (Vertex n)) := by
      have ht : a ∈ (graphPhaseTwoLower n a ({u, v} : Finset (Vertex n)) :
          Set (Vertex n)) := by
        rw [← heqSet]
        exact has
      exact ht
    exact hnotLower hmem
  -- The internal step uses the same canonical witnesses to `e.card = 2`.
  -- Consequently its `K` field is `q.after` for the displayed upper/lower pair.
  change S.K.IsFace (s : Set (Vertex n)) ∧
    (s : Set (Vertex n)) ≠
      (graphPhaseTwoUpper n a ({u,v} : Finset (Vertex n)) : Set (Vertex n)) ∧
    (s : Set (Vertex n)) ≠
      (graphPhaseTwoLower n a ({u,v} : Finset (Vertex n)) : Set (Vertex n))
  exact ⟨hs, hnotUpper, hnotLowerFace⟩

/-- Execute the whole second phase while keeping every short root-containing
face. The induction is the same verified finite-set induction used by `runAll`,
now carrying the extra geometric-normal-form invariant. -/
theorem GraphPhaseTwoState.runAll_preserves_root_short
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (S0 : GraphPhaseTwoState n hn edges a)
    (h0 : S0.done = ∅)
    (hkeep : ∀ s : Finset (Vertex n), a ∈ s →
      s.card ≤ (2*n-4)+1 → S0.K.IsFace (s : Set (Vertex n))) :
    ∃ S : GraphPhaseTwoState n hn edges a,
      S.done = graphPhaseTwoTargets n edges a ∧
      (∀ s : Finset (Vertex n), a ∈ s →
        s.card ≤ (2*n-4)+1 → S.K.IsFace (s : Set (Vertex n))) := by
  classical
  let targets := graphPhaseTwoTargets n edges a
  have aux : ∀ D : Finset (Finset (Vertex n)),
      D ⊆ targets →
      ∃ S : GraphPhaseTwoState n hn edges a,
        S.done = D ∧
        (∀ s : Finset (Vertex n), a ∈ s →
          s.card ≤ (2*n-4)+1 → S.K.IsFace (s : Set (Vertex n))) := by
    intro D
    induction D using Finset.induction with
    | empty =>
        intro _
        exact ⟨S0, h0, hkeep⟩
    | @insert e D hnew ih =>
        intro hsubset
        have hDsub : D ⊆ targets :=
          (Finset.subset_insert e D).trans hsubset
        obtain ⟨S, hSdone, hSafe⟩ := ih hDsub
        have htarget : e ∈ targets :=
          hsubset (Finset.mem_insert_self e D)
        have hnew' : e ∉ S.done := by
          rw [hSdone]
          exact hnew
        let S' := S.step e htarget hnew'
        refine ⟨S', ?_, ?_⟩
        · dsimp only [S', GraphPhaseTwoState.step]
          exact congrArg
            (fun done : Finset (Finset (Vertex n)) => insert e done)
            hSdone
        · intro s has hsmall
          exact S.step_preserves_root_short e htarget hnew'
            s has hsmall (hSafe s has hsmall)
  exact aux targets (Finset.Subset.refl targets)

/-- A complete root-first phase-I plan, followed by phase II, reaches
exactly its terminal skeleton cone plus critical cells. This statement
contains no assumption that the final complex has a particular face set. -/
theorem GraphPhaseOnePlan.exists_exact_terminal_normal_form
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (plan : GraphPhaseOnePlan n hn edges a
      (graphPhaseOneTargets n edges a)) :
    ∃ L : CutComplex n,
      PairCollapseChain n (graphDualCutComplex n hn edges) L ∧
      (∀ s : Finset (Vertex n),
        L.IsFace (s : Set (Vertex n)) ↔
          (terminalConeNormalForm n (2*n-4) a L).complex.IsFace
            (s : Set (Vertex n))) := by
  classical
  let S1 := plan.executeRootSafe.1
  have hDone : S1.done = graphPhaseOneTargets n edges a :=
    plan.executeRootSafe.2.1
  have hrootGone : ∀ u : Vertex n, a ≠ u →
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
    GraphPhaseTwoState.start n hn edges a S1.K S1.chain hrootGone hactive
  have hS2done : S2.done = ∅ := rfl
  have hkeep : ∀ s : Finset (Vertex n), a ∈ s →
      s.card ≤ (2*n-4)+1 → S2.K.IsFace (s : Set (Vertex n)) := by
    intro s has hsmall
    have hN : Fintype.card (Vertex n) = 2*n := by
      simp [Vertex]
    have hsize : s.card ≤ Fintype.card (Vertex n) :=
      Finset.card_le_univ s
    have hComp : 3 ≤ (Finset.univ \ s).card := by
      have hsum : s.card + (Finset.univ \ s).card = 2*n := by
        rw [Finset.card_univ_sdiff, hN]
        omega
      omega
    have hOrig : (graphDualCutComplex n hn edges).IsFace
        (s : Set (Vertex n)) :=
      (graphDualCutComplex_face_iff n hn edges s).2
        (graphDualFace_of_complement_card_ge_three n edges s hComp)
    exact plan.executeRootSafe.2.2 _ has hOrig
  obtain ⟨Sfinal, hAllDone, hRootShort⟩ :=
    S2.runAll_preserves_root_short hS2done hkeep
  have hphaseGone : ∀ e : Finset (Vertex n),
      e ∈ graphPhaseTwoTargets n edges a →
      ¬ Sfinal.K.IsFace (graphPhaseTwoUpper n a e : Set (Vertex n)) := by
    intro e he
    apply Sfinal.gone e
    rw [hAllDone]
    exact he
  have hhigh : ∀ s : Finset (Vertex n),
      Sfinal.K.IsFace (s : Set (Vertex n)) →
        s.card ≤ (2*n-4)+1 := by
    intro s hs
    exact graphTerminal_no_high_faces n hn edges a
      Sfinal.K Sfinal.chain Sfinal.rootGone hphaseGone s hs
  have hlow : ∀ s : Finset (Vertex n), s.card ≤ 2*n-4 →
      Sfinal.K.IsFace (s : Set (Vertex n)) := by
    intro s hsmall
    by_cases has : a ∈ s
    · exact hRootShort s has (by omega)
    · have hcardInsert : (insert a s).card = s.card + 1 :=
        Finset.card_insert_of_notMem has
      have hrootFace : Sfinal.K.IsFace
          ((insert a s : Finset (Vertex n)) : Set (Vertex n)) :=
        hRootShort (insert a s) (Finset.mem_insert_self a s)
          (by omega)
      apply Sfinal.K.downward_closed
        ((insert a s : Finset (Vertex n)) : Set (Vertex n))
        (s : Set (Vertex n))
      · intro v hv
        exact Finset.mem_insert.mpr (Or.inr hv)
      · exact hrootFace
  refine ⟨Sfinal.K, Sfinal.chain, ?_⟩
  intro s
  exact terminal_face_iff_cone_cells n (2*n-4) a Sfinal.K
    hlow hRootShort hhigh s

/-- Specialization to the explicitly defined residual Möbius graph,
without hypotheses about the location of deleted faces. -/
theorem mobiusResidual_exists_exact_terminal_normal_form
    (n : ℕ) (hn : 4 ≤ n) :
    ∃ L : CutComplex n,
      PairCollapseChain n
        (graphDualCutComplex n hn (mobiusResidualEdges n)) L ∧
      (∀ s : Finset (Vertex n),
        L.IsFace (s : Set (Vertex n)) ↔
          (terminalConeNormalForm n (2*n-4)
            (mobiusPlanRoot n hn) L).complex.IsFace
              (s : Set (Vertex n))) := by
  classical
  obtain ⟨plan⟩ :=
    mobiusFiveRootPlan n hn _ (mobiusResidual_rootFacts n hn)
  exact plan.exists_exact_terminal_normal_form

end StageC
end MobiusTopology
