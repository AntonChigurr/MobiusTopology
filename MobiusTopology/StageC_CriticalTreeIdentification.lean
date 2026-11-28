import MobiusTopology.StageC_TerminalLowAndRootFaces
import Mathlib.Tactic

/-!
# C5 — canonical rooted spanning-edge set and the critical-facet interface

This module makes the intended spanning-edge set explicit: it consists of
ALL graph edges through the root, together with the parent edges appearing
in the phase-I proof-carrying plan. The five parent edges alone are NOT an
appropriate spanning tree: many graph edges incident to the root would be
incorrectly included among the proposed critical edges.

The normal form `graphConeNormalForm` is constructed from this set without
assuming its `hgood` condition. An exact equality with the facets of an
actual terminal complex is proved CONDITIONAL on one explicit face-survival
biconditional; proving that biconditional for the concrete collapse sequence
is still an outstanding C5 task. In particular, this file does not claim to
have completed critical-facet identification unconditionally.

This file contains no `sorry`, `admit` or new axioms. It has not been
compiled against the project's pinned Lean/mathlib version.
-/

namespace MobiusTopology
namespace StageC

/-- All graph edges incident to the chosen root. -/
def graphRootStarEdges
    (n : ℕ) (edges : Finset (Finset (Vertex n))) (a : Vertex n) :
    Finset (Finset (Vertex n)) :=
  edges.filter (fun e => a ∈ e)

/-- The edges actually used as parents in a proof-carrying phase-I plan. -/
noncomputable def GraphPhaseOnePlan.parentEdges
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    {D : Finset (Vertex n)}
    (plan : GraphPhaseOnePlan n hn edges a D) :
    Finset (Finset (Vertex n)) := by
  -- Use the induction principle, not constructor-pattern matching.  In this
  -- indexed inductive the prefix plan is already handled by the IH.
  induction plan with
  | empty =>
      exact ∅
  | push u parent hau hap hup hnot hedge hnew hparent ih =>
      exact insert ({u, parent} : Finset (Vertex n)) ih

/-- Every scheduled parent edge really belongs to the input graph. -/
theorem GraphPhaseOnePlan.parentEdges_subset_edges
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    {D : Finset (Vertex n)}
    (plan : GraphPhaseOnePlan n hn edges a D) :
    plan.parentEdges ⊆ edges := by
  induction plan with
  | empty =>
      intro e he
      simp [GraphPhaseOnePlan.parentEdges] at he
  | push u parent hau hap hup hnot hedge hnew hparent ih =>
      intro e he
      dsimp only [GraphPhaseOnePlan.parentEdges] at he
      rcases Finset.mem_insert.mp he with hEq | hOld
      · subst e
        exact hedge
      · exact ih hOld

/-- A phase-I parent edge never meets the chosen root. -/
theorem GraphPhaseOnePlan.root_not_mem_parentEdges
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    {D : Finset (Vertex n)}
    (plan : GraphPhaseOnePlan n hn edges a D) :
    ∀ e, e ∈ plan.parentEdges → a ∉ e := by
  induction plan with
  | empty =>
      intro e he
      simp [GraphPhaseOnePlan.parentEdges] at he
  | push u parent hau hap hup hnot hedge hnew hparent ih =>
      intro e he
      dsimp only [GraphPhaseOnePlan.parentEdges] at he
      rcases Finset.mem_insert.mp he with hEq | hOld
      · subst e
        simp [hau, hap]
      · exact ih e hOld

/-- Root-star edges together with the five (or generic) parent edges. -/
noncomputable def GraphPhaseOnePlan.spanningEdges
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    {D : Finset (Vertex n)}
    (plan : GraphPhaseOnePlan n hn edges a D) :
    Finset (Finset (Vertex n)) :=
  graphRootStarEdges n edges a ∪ plan.parentEdges

/-- The proposed spanning-edge set is contained in the graph. -/
theorem GraphPhaseOnePlan.spanningEdges_subset_edges
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    {D : Finset (Vertex n)}
    (plan : GraphPhaseOnePlan n hn edges a D) :
    plan.spanningEdges ⊆ edges := by
  apply Finset.union_subset
  · exact Finset.filter_subset _ _
  · exact plan.parentEdges_subset_edges

/-- An edge not in the spanning-edge set is necessarily root-free. -/
theorem GraphPhaseOnePlan.spanningEdges_hgood
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    {D : Finset (Vertex n)}
    (plan : GraphPhaseOnePlan n hn edges a D)
    (hsimple : ∀ e, e ∈ edges → e.card = 2) :
    ∀ e, e ∈ edges \ plan.spanningEdges →
      e.card = 2 ∧ a ∉ e := by
  intro e he
  obtain ⟨hedge, hnotTree⟩ := Finset.mem_sdiff.mp he
  refine ⟨hsimple e hedge, ?_⟩
  intro ha
  have hstar : e ∈ graphRootStarEdges n edges a :=
    Finset.mem_filter.mpr ⟨hedge, ha⟩
  exact hnotTree (Finset.mem_union.mpr (Or.inl hstar))

/-- A normal form computed from the actual edges of any complete phase-I
plan. No hypothesis about the edge set beyond simplicity is hidden here. -/
noncomputable def GraphPhaseOnePlan.predictedConeNormalForm
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    {D : Finset (Vertex n)}
    (plan : GraphPhaseOnePlan n hn edges a D)
    (hsimple : ∀ e, e ∈ edges → e.card = 2) :
    ConeCellsNormalForm n :=
  graphConeNormalForm n hn a edges plan.spanningEdges
    (plan.spanningEdges_hgood hsimple)

/-- The phase-I deleted lower face agrees with the canonical face indexed
by its parent edge. -/
theorem graphPhaseOneLower_eq_edge_lower
    (n : ℕ) (a u parent : Vertex n) :
    graphPhaseOneLower n a u parent =
      graphPhaseTwoLower n a ({u, parent} : Finset (Vertex n)) := by
  ext v
  simp only [graphPhaseOneLower, graphPhaseOneUpper, graphPhaseTwoLower, graphOutsideRoot,
    Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ]
  tauto

/-- A concrete choice of the complete five-step phase-I plan. -/
noncomputable def mobiusResidualCanonicalPlan
    (n : ℕ) (hn : 4 ≤ n) :
    GraphPhaseOnePlan n hn (mobiusResidualEdges n)
      (mobiusPlanRoot n hn)
      (graphPhaseOneTargets n (mobiusResidualEdges n)
        (mobiusPlanRoot n hn)) :=
  Classical.choice
    (mobiusFiveRootPlan n hn (mobiusResidualEdges n)
      (mobiusResidual_rootFacts n hn))

/-- The edge set selected by the concrete first-phase plan. -/
noncomputable def mobiusResidualSpanningEdges
    (n : ℕ) (hn : 4 ≤ n) :
    Finset (Finset (Vertex n)) :=
  (mobiusResidualCanonicalPlan n hn).spanningEdges

/-- The fully specified predicted conical normal form for the residual graph. -/
noncomputable def mobiusResidualPredictedConeNormalForm
    (n : ℕ) (hn : 4 ≤ n) : ConeCellsNormalForm n :=
  (mobiusResidualCanonicalPlan n hn).predictedConeNormalForm
    (mobiusResidual_simple n)

/-- All proposed critical faces of the canonical Möbius normal form are
literally complements of the root and non-tree graph edges. -/
theorem mobiusResidualPredicted_critical_iff
    (n : ℕ) (hn : 4 ≤ n)
    (F : Finset (Vertex n)) :
    F ∈ (mobiusResidualPredictedConeNormalForm n hn).critical ↔
      ∃ e : Finset (Vertex n),
        e ∈ mobiusResidualEdges n \ mobiusResidualSpanningEdges n hn ∧
        F = Finset.univ \ insert (mobiusPlanRoot n hn) e := by
  classical
  change F ∈ graphCriticalFaces n (mobiusPlanRoot n hn)
      (mobiusResidualEdges n) (mobiusResidualSpanningEdges n hn) ↔ _
  constructor
  · intro hF
    rcases Finset.mem_image.mp hF with ⟨e, he, hEq⟩
    refine ⟨e, he, ?_⟩
    calc
      F = graphPhaseTwoLower n (mobiusPlanRoot n hn) e := hEq.symm
      _ = Finset.univ \ insert (mobiusPlanRoot n hn) e :=
        graphPhaseTwoLower_eq_univ_sdiff_insert n _ e
  · rintro ⟨e, he, hEq⟩
    apply Finset.mem_image.mpr
    refine ⟨e, he, ?_⟩
    calc
      graphPhaseTwoLower n (mobiusPlanRoot n hn) e =
          Finset.univ \ insert (mobiusPlanRoot n hn) e :=
        graphPhaseTwoLower_eq_univ_sdiff_insert n _ e
      _ = F := hEq.symm

/-- A useful general *conditional* identification theorem. The hypothesis
`hfacets` is the genuine remaining C5 bookkeeping task: it says exactly
which codimension-two root-free faces survive all individual pair deletions.
This theorem does not pretend that the assembled chain alone supplies it. -/
theorem terminalCriticalFaces_eq_graphCriticalFaces_of_face_iff
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n))) (a : Vertex n)
    (plan : GraphPhaseOnePlan n hn edges a
      (graphPhaseOneTargets n edges a))
    (hsimple : ∀ e, e ∈ edges → e.card = 2)
    (L : CutComplex n)
    (hfacets : ∀ e : Finset (Vertex n),
      e.card = 2 → a ∉ e →
      (L.IsFace (graphPhaseTwoLower n a e : Set (Vertex n)) ↔
        e ∈ edges \ plan.spanningEdges)) :
    terminalCriticalFaces n (2*n-4) a L =
      graphCriticalFaces n a edges plan.spanningEdges := by
  classical
  ext F
  constructor
  · intro hcrit
    obtain ⟨hcard, ha, hFace⟩ :=
      (mem_terminalCriticalFaces_iff n (2*n-4) a L F).mp hcrit
    let e : Finset (Vertex n) := Finset.univ \ insert a F
    have hea : a ∉ e := by
      simp [e]
    have hN : (Finset.univ : Finset (Vertex n)).card = 2*n := by
      simp [Vertex]
    have hIns : (insert a F).card = F.card + 1 :=
      Finset.card_insert_of_notMem ha
    have hc : e.card = 2*n - (insert a F).card := by
      dsimp [e]
      rw [Finset.card_univ_sdiff, ← Finset.card_univ, hN]
    have hecard : e.card = 2 := by omega
    have hEq : graphPhaseTwoLower n a e = F := by
      ext v
      by_cases hv : v = a
      · subst v
        simp [graphPhaseTwoLower, graphOutsideRoot, e, ha]
      · simp [graphPhaseTwoLower, graphOutsideRoot, e, hv]
    have hmem : e ∈ edges \ plan.spanningEdges :=
      (hfacets e hecard hea).mp (by simpa only [hEq] using hFace)
    exact Finset.mem_image.mpr ⟨e, hmem, hEq⟩
  · intro hcrit
    rcases Finset.mem_image.mp hcrit with ⟨e, he, hEq⟩
    obtain ⟨hecard, hea⟩ := plan.spanningEdges_hgood hsimple e he
    have hFace : L.IsFace (graphPhaseTwoLower n a e : Set (Vertex n)) :=
      (hfacets e hecard hea).mpr he
    apply (mem_terminalCriticalFaces_iff n (2*n-4) a L F).2
    refine ⟨?_, ?_, ?_⟩
    · rw [← hEq]
      exact graphPhaseTwoLower_card n hn a e hecard hea
    · rw [← hEq]
      exact graphPhaseTwo_apex_not_mem_lower n a e
    · simpa only [← hEq] using hFace

end StageC
end MobiusTopology
