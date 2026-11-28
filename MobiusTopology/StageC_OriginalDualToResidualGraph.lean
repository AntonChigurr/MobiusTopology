import MobiusTopology.FifthStage
import MobiusTopology.StageC_CriticalFacetsSurvival
import Mathlib.Tactic

/-!
# C5 — interface between the ORIGINAL Möbius dual and its terminal graph

This file reuses the existing, independently proven Stage-5 chain
`fifthStage_dual_to_graph_chain` instead of rebuilding its 6n collapses.

Unconditional conclusions:
* the ACTUAL Stage-5 terminal complex has precisely the face predicate of
  `graphSimpleCutComplex` on its actual `fifthStageFinalEdges`;
* hence the original dual collapses to that graph complex;
* identifying its edge set with the numerical model `mobiusResidualEdges`
  reduces to the displayed pairwise (two-vertex) membership criterion.

IMPORTANT: The numerical edge-identification criterion is NOT proved here.
The theorem targeting `mobiusResidualEdges` explicitly takes it as a
hypothesis. Cardinality alone is insufficient to establish set equality.
No sorry/admit/new axioms. NOT locally compiled against pinned Lean/mathlib.
-/

namespace MobiusTopology
namespace StageC

/-- Every edge of the actual Stage-5 terminal graph contains two vertices. -/
theorem actualTerminalEdges_card_two
    (n : ℕ) (hn : 4 ≤ n)
    (e : Finset (Vertex n))
    (he : e ∈ fifthStageFinalEdges n hn) : e.card = 2 :=
  ((mem_fifthStageEdgeFaces_iff n
    (fourthSpokeAfter n hn Finset.univ) e).mp he).1

/-- A terminal complex with no higher faces, all surviving vertices,
    and the exact edges `fifthStageFinalEdges` is *the actual graph complex*.
    This equivalence is UNCONDITIONAL; in particular, no numerical list of
    deleted Möbius edges is needed. -/
theorem originalTerminal_face_iff_actualGraph
    (n : ℕ) (hn : 4 ≤ n)
    (s : Finset (Vertex n)) :
    (fourthSpokeAfter n hn Finset.univ).IsFace
      (s : Set (Vertex n)) ↔
    (graphSimpleCutComplex n (fifthStageFinalEdges n hn)).IsFace
      (s : Set (Vertex n)) := by
  classical
  rw [graphSimpleCutComplex_face_iff]
  constructor
  · intro hs
    have hc : s.card ≤ 2 :=
      fifthStage_graph_dimension_bound n hn s hs
    by_cases hsmall : s.card ≤ 1
    · exact Or.inl hsmall
    · right
      exact ⟨by omega,
        (mem_fifthStageEdgeFaces_iff n
          (fourthSpokeAfter n hn Finset.univ) s).2
            ⟨by omega, hs⟩⟩
  · intro hgraph
    rcases hgraph with hsmall | ⟨hcard, hedge⟩
    · by_cases hzero : s.card = 0
      · have hsEmpty : s = ∅ := Finset.card_eq_zero.mp hzero
        subst s
        simpa [Finset.coe_empty] using
          (fourthSpokeAfter n hn Finset.univ).empty_face
      · have hone : s.card = 1 := by omega
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hone
        simpa [hv] using fifthStage_all_singletons_survive n hn v
    · exact ((mem_fifthStageEdgeFaces_iff n
        (fourthSpokeAfter n hn Finset.univ) s).mp hedge).2

/-- Equivalence for arbitrary sets, not only explicitly provided `Finset`s. -/
theorem originalTerminal_set_face_iff_actualGraph
    (n : ℕ) (hn : 4 ≤ n)
    (s : Set (Vertex n)) :
    (fourthSpokeAfter n hn Finset.univ).IsFace s ↔
    (graphSimpleCutComplex n (fifthStageFinalEdges n hn)).IsFace s := by
  classical
  let t : Finset (Vertex n) := s.toFinset
  have hs : (t : Set (Vertex n)) = s := by
    ext v
    simp [t]
  rw [← hs]
  exact originalTerminal_face_iff_actualGraph n hn t

/-- Two `CutComplex` structures with identical face predicates are equal.
    All additional fields are proofs, so they are propositionally irrelevant. -/
private theorem cutComplex_eq_of_face_iff
    {n : ℕ} (K L : CutComplex n)
    (h : ∀ s : Set (Vertex n), K.IsFace s ↔ L.IsFace s) : K = L := by
  cases K with
  | mk kFace kEmpty kDown =>
    cases L with
    | mk lFace lEmpty lDown =>
      have hpred : kFace = lFace := by
        funext s
        exact propext (h s)
      cases hpred
      rfl

/-- Identification with the actual terminal graph as genuine
    `CutComplex` objects, not just a statement about numbers of edges. -/
theorem originalTerminal_eq_actualGraph
    (n : ℕ) (hn : 4 ≤ n) :
    fourthSpokeAfter n hn Finset.univ =
      graphSimpleCutComplex n (fifthStageFinalEdges n hn) := by
  apply cutComplex_eq_of_face_iff
  exact originalTerminal_set_face_iff_actualGraph n hn

/-- UNCONDITIONAL bridge: the original Möbius Alexander dual collapses
    to the graph complex of its *actual surviving edges*.
    The entire Stage-5 chain is reused with the now-proved terminal equality. -/
theorem originalDual_to_actualResidualGraph
    (n : ℕ) (hn : 4 ≤ n) :
    Relation.ReflTransGen (OneStepCollapse n)
      (mobiusDualComplex n)
      (graphSimpleCutComplex n (fifthStageFinalEdges n hn)) := by
  rw [← originalTerminal_eq_actualGraph n hn]
  exact fifthStage_dual_to_graph_chain n hn

/-- To verify that the edge set from Stage 5 equals the independently
    specified numerical model, it suffices to verify *each pair*.
    This is an equivalence, so it cannot silently assume the desired answer. -/
theorem actualResidualEdges_eq_numerical_iff_pairs
    (n : ℕ) (hn : 4 ≤ n) :
    fifthStageFinalEdges n hn = mobiusResidualEdges n ↔
      ∀ u v : Vertex n, u ≠ v →
        (({u, v} : Finset (Vertex n)) ∈ fifthStageFinalEdges n hn ↔
          ¬ mobiusDeleted n u v) := by
  classical
  constructor
  · intro h u v huv
    rw [h]
    exact mobiusResidual_pair_mem_iff n u v huv
  · intro h
    ext e
    by_cases he : e.card = 2
    · obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp he
      subst e
      exact (h u v huv).trans
        (mobiusResidual_pair_mem_iff n u v huv).symm
    · have hactual : e ∉ fifthStageFinalEdges n hn := by
        intro hedge
        exact he (actualTerminalEdges_card_two n hn e hedge)
      have hnumeric : e ∉ mobiusResidualEdges n := by
        intro hedge
        exact he ((Finset.mem_filter.mp hedge).2.1)
      simp [hactual, hnumeric]

/-- The bridge to the chosen `mobiusResidualEdges` model. The one
    remaining arithmetic edge-equality is deliberately EXPLICIT. -/
theorem originalDual_to_numericalResidualGraph_of_edge_eq
    (n : ℕ) (hn : 4 ≤ n)
    (hident : fifthStageFinalEdges n hn = mobiusResidualEdges n) :
    Relation.ReflTransGen (OneStepCollapse n)
      (mobiusDualComplex n)
      (graphSimpleCutComplex n (mobiusResidualEdges n)) := by
  rw [← hident]
  exact originalDual_to_actualResidualGraph n hn

/-- Equivalent variant needing only individual ordered-pair checks,
    which can be discharged by the Stage-2/3/4/5 deleted-edge formulas. -/
theorem originalDual_to_numericalResidualGraph_of_pair_iff
    (n : ℕ) (hn : 4 ≤ n)
    (hpairs : ∀ u v : Vertex n, u ≠ v →
      (({u, v} : Finset (Vertex n)) ∈ fifthStageFinalEdges n hn ↔
        ¬ mobiusDeleted n u v)) :
    Relation.ReflTransGen (OneStepCollapse n)
      (mobiusDualComplex n)
      (graphSimpleCutComplex n (mobiusResidualEdges n)) := by
  exact originalDual_to_numericalResidualGraph_of_edge_eq n hn
    ((actualResidualEdges_eq_numerical_iff_pairs n hn).2 hpairs)

end StageC
end MobiusTopology
