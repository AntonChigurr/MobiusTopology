import MobiusTopology.TerminalTreeQuotientUniversal
import Mathlib.Topology.Path

/-!
# Stage 6 — Actual based loops in the quotient by the spanning tree

The previous modules constructed:
* `terminalTreeCollapseProjection`, an actual continuous quotient map;
* `terminalTreeCarrier`, the geometric spanning tree;
* `terminalGeometricEdgePath`, an actual path along every terminal-graph edge;
* `fifthStageNonTreeEdges`, the finite set of graph edges outside the tree.

This module provides one BASED LOOP in the quotient for each non-tree edge.
Both endpoints are the same point after the tree is collapsed.  The module
uses the actual quotient topology, not a surrogate circle or formal generator.

Crucially, the existence of this family does NOT prove that its loops are
independent or that the quotient is homeomorphic to a bouquet of circles.
Those are separate open obligations of Stage 6.

No `sorry`, `admit`, or new axiom declarations.
-/

namespace MobiusTopology

/-- Every terminal-graph vertex is on the chosen geometric spanning tree. -/
theorem terminalVertex_mem_treeCarrier
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    terminalVertex n hn a ∈ terminalTreeCarrier n hn := by
  rw [← terminalTreeInclusion_range n hn]
  exact ⟨terminalTreeVertex n hn a,
    terminalTreeInclusion_vertex n hn a⟩

/-- Every original vertex is identified with the same collapsed point. -/
theorem terminalCollapseProjection_vertex
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    terminalTreeCollapseProjection n hn (terminalVertex n hn a) =
      terminalCollapseBasepoint n hn := by
  exact (terminalCollapseProjection_eq_basepoint_iff n hn
    (terminalVertex n hn a)).2
    (terminalVertex_mem_treeCarrier n hn a)

/-- A terminal-graph edge becomes a continuous based loop in the quotient,
including the case when that edge itself lies in the spanning tree. -/
noncomputable def terminalCollapsedEdgeLoop
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageGraph n hn).Adj a b) :
    Path (terminalCollapseBasepoint n hn)
      (terminalCollapseBasepoint n hn) := by
  have ha : terminalTreeCollapseProjection n hn (terminalVertex n hn a) =
      terminalCollapseBasepoint n hn :=
    terminalCollapseProjection_vertex n hn a
  have hb : terminalTreeCollapseProjection n hn (terminalVertex n hn b) =
      terminalCollapseBasepoint n hn :=
    terminalCollapseProjection_vertex n hn b
  let γ : Path
      (terminalTreeCollapseProjection n hn (terminalVertex n hn a))
      (terminalTreeCollapseProjection n hn (terminalVertex n hn b)) :=
    (terminalGeometricEdgePath n hn a b hab).map
      (terminalTreeCollapseProjection_continuous n hn)
  exact γ.cast ha.symm hb.symm

/-- For EACH actual non-tree edge, construct a continuous loop in the
real quotient, based at the single collapsed-tree point.

The endpoint choice is classical but the edge is genuinely in G_n and is
certified as not belonging to the chosen spanning tree. -/
noncomputable def terminalCollapsedLoopOfNonTreeEdge
    (n : ℕ) (hn : n ≥ 4)
    (e : {e : Sym2 (Vertex n) // e ∈ fifthStageNonTreeEdges n hn}) :
    Path (terminalCollapseBasepoint n hn)
      (terminalCollapseBasepoint n hn) := by
  let hw := fifthStageNonTreeEdge_endpoints n hn e.val e.property
  let a : Vertex n := Classical.choose hw
  let hb := Classical.choose_spec hw
  let b : Vertex n := Classical.choose hb
  have hab : (fifthStageGraph n hn).Adj a b :=
    (Classical.choose_spec hb).2.1
  exact terminalCollapsedEdgeLoop n hn a b hab

/-- The explicit family of prospective bouquet generators, indexed by
precisely the finite set counted in `fifthStageNonTreeEdges_card_int`. -/
noncomputable def terminalCollapsedLoopFamily
    (n : ℕ) (hn : n ≥ 4) :
    {e : Sym2 (Vertex n) // e ∈ fifthStageNonTreeEdges n hn} →
      Path (terminalCollapseBasepoint n hn)
        (terminalCollapseBasepoint n hn) :=
  fun e => terminalCollapsedLoopOfNonTreeEdge n hn e

#check terminalVertex_mem_treeCarrier
#check terminalCollapseProjection_vertex
#check terminalCollapsedEdgeLoop
#check terminalCollapsedLoopOfNonTreeEdge
#check terminalCollapsedLoopFamily

#print axioms terminalCollapseProjection_vertex
#print axioms terminalCollapsedEdgeLoop
#print axioms terminalCollapsedLoopOfNonTreeEdge

end MobiusTopology
