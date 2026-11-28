import MobiusTopology.TerminalSecondHomotopyOnTree
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Stage 6 — Coherent vertex tracks and tree-edge homotopies

This module deals with REAL cells of the terminal graph.
It does not just restate the global second-homotopy goal.

Results:
1. A contractible spanning tree is simply connected.
2. Any two paths inside it with the same endpoints are homotopic
   relative to their endpoints.
3. The chosen root routes are coherent across each spanning-tree edge.
4. Those path homotopies are mapped into the actual geometric graph.
5. The composite s ∘ q sends every vertex and every point of any
   spanning-tree edge to the fixed root vertex.
6. Every vertex has an explicit path from (s ∘ q)(vertex) to vertex.

The remaining work is to extend these homotopies over NON-TREE edges
with matching endpoint tracks, and then glue all the geometric cells.
That statement is not assumed as an axiom in this file.

No sorry, admit, or user axioms.
-/

namespace MobiusTopology

/-- The ACTUAL geometric spanning tree is simply connected. -/
theorem terminalTree_simplyConnected
    (n : ℕ) (hn : n ≥ 4) :
    SimplyConnectedSpace (terminalTreeRealization n hn) := by
  let : ContractibleSpace (terminalTreeRealization n hn) :=
    terminalTree_contractible n hn
  infer_instance

/-- Any two geometric tree paths with matching endpoints
are homotopic relative to those endpoints. -/
theorem terminalTree_any_paths_homotopic
    (n : ℕ) (hn : n ≥ 4)
    {x y : terminalTreeRealization n hn}
    (p q : Path x y) :
    p.Homotopic q := by
  let : SimplyConnectedSpace (terminalTreeRealization n hn) :=
    terminalTree_simplyConnected n hn
  exact SimplyConnectedSpace.paths_homotopic p q

/-- The two ways to travel from the root to b are
homotopic *inside the spanning tree*: either go directly
or travel root → a → b along a tree edge. -/
theorem terminalTree_rootRoute_edge_coherence
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageSpanningTree n hn).Adj a b) :
    ((terminalRootInternalRoute n hn a).trans
      (terminalTreeGeometricEdgePath n hn a b hab)).Homotopic
      (terminalRootInternalRoute n hn b) := by
  exact terminalTree_any_paths_homotopic n hn _ _

/-- A genuine, selectable continuous path homotopy INSIDE
the geometric tree. It keeps the root and b fixed. -/
noncomputable def terminalTree_rootRoute_edge_homotopy
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageSpanningTree n hn).Adj a b) :
    ((terminalRootInternalRoute n hn a).trans
      (terminalTreeGeometricEdgePath n hn a b hab)).Homotopy
      (terminalRootInternalRoute n hn b) :=
  Classical.choice (terminalTree_rootRoute_edge_coherence n hn a b hab)

/-- The local tree-edge homotopy also lives continuously in
the ACTUAL terminal graph after inclusion. -/
noncomputable def terminalTree_rootRoute_edge_graph_homotopy
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageSpanningTree n hn).Adj a b) :
    (((terminalRootInternalRoute n hn a).trans
      (terminalTreeGeometricEdgePath n hn a b hab)).map
      (terminalTreeInclusion_continuous n hn)).Homotopy
    ((terminalRootInternalRoute n hn b).map
      (terminalTreeInclusion_continuous n hn)) :=
  (terminalTree_rootRoute_edge_homotopy n hn a b hab).map
    (terminalTreeInclusionContinuousMap n hn)

/-- The second composite sends ALL graph vertices to the root. -/
theorem terminalSecondComposite_vertex
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    terminalTreeSecondComposite n hn (terminalVertex n hn a) =
      terminalVertex n hn (terminalRoot n hn) := by
  change terminalTreeCollapseInverseCandidate n hn
    (terminalTreeCollapseProjection n hn (terminalVertex n hn a)) =
      terminalVertex n hn (terminalRoot n hn)
  rw [terminalCollapseProjection_vertex n hn a]
  exact terminalTreeCollapseInverseCandidate_basepoint n hn

/-- A specified endpoint track for each graph vertex.
These paths will be the boundary values in the eventual
homotopy on the attached edges. -/
noncomputable def terminalSecondVertexTrack
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    Path (terminalTreeSecondComposite n hn (terminalVertex n hn a))
      (terminalVertex n hn a) :=
  (terminalRootIncludedRoute n hn a).cast
    (terminalSecondComposite_vertex n hn a) rfl

/-- The parametrized geometric tree edge, viewed inside the
terminal graph, is exactly the original terminal edge arc. -/
theorem terminalTreeEdge_inclusion_eq_graphEdge
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageSpanningTree n hn).Adj a b)
    (t : Set.Icc (0 : ℝ) 1) :
    terminalTreeInclusion n hn
      (terminalTreeGeometricEdgePath n hn a b hab t) =
      terminalGeometricEdgePath n hn a b
        ((fifthStageSpanningTree_le n hn) hab) t := by
  apply Subtype.ext
  rfl

/-- The composite s ∘ q is literally constant at the root
on every point of EVERY tree edge, not merely its endpoints. -/
theorem terminalSecondComposite_treeEdge_constant
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageSpanningTree n hn).Adj a b)
    (t : Set.Icc (0 : ℝ) 1) :
    terminalTreeSecondComposite n hn
      (terminalGeometricEdgePath n hn a b
        ((fifthStageSpanningTree_le n hn) hab) t) =
      terminalVertex n hn (terminalRoot n hn) := by
  rw [← terminalTreeEdge_inclusion_eq_graphEdge n hn a b hab t]
  exact terminalTreeSecondComposite_on_tree n hn
    (terminalTreeGeometricEdgePath n hn a b hab t)

/-- The image of a tree-edge path under s ∘ q
is a genuine loop at the chosen root, with both
endpoints transported using the verified vertex equations. -/
noncomputable def terminalSecondComposite_edgeLoop
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageGraph n hn).Adj a b) :
    Path (terminalVertex n hn (terminalRoot n hn))
      (terminalVertex n hn (terminalRoot n hn)) := by
  let p := (terminalGeometricEdgePath n hn a b hab).map
    (terminalTreeSecondComposite n hn).continuous
  exact p.cast
    (terminalSecondComposite_vertex n hn a).symm
    (terminalSecondComposite_vertex n hn b).symm

/-- On an actual spanning-tree edge, that loop is literally
the constant path. This is stronger than a nullhomotopy. -/
theorem terminalSecondComposite_treeEdge_eq_refl
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageSpanningTree n hn).Adj a b) :
    terminalSecondComposite_edgeLoop n hn a b
      ((fifthStageSpanningTree_le n hn) hab) =
      Path.refl (terminalVertex n hn (terminalRoot n hn)) := by
  apply Path.ext
  funext t
  change terminalTreeSecondComposite n hn
      (terminalGeometricEdgePath n hn a b
        ((fifthStageSpanningTree_le n hn) hab) t) =
    terminalVertex n hn (terminalRoot n hn)
  exact terminalSecondComposite_treeEdge_constant n hn a b hab t

/-- Every tree loop is nullhomotopic; this statement is explicitly
about the tree, not about an arbitrary loop in the FULL graph. -/
theorem terminalTree_loop_nullhomotopic
    (n : ℕ) (hn : n ≥ 4)
    (x : terminalTreeRealization n hn)
    (p : Path x x) :
    p.Homotopic (Path.refl x) := by
  exact terminalTree_any_paths_homotopic n hn p (Path.refl x)

/-- A tree loop remains nullhomotopic after mapping it
into the actual terminal graph. -/
theorem terminalTree_loop_nullhomotopic_in_graph
    (n : ℕ) (hn : n ≥ 4)
    (x : terminalTreeRealization n hn)
    (p : Path x x) :
    (p.map (terminalTreeInclusion_continuous n hn)).Homotopic
      ((Path.refl x).map (terminalTreeInclusion_continuous n hn)) := by
  exact (terminalTree_loop_nullhomotopic n hn x p).map
    (terminalTreeInclusionContinuousMap n hn)

#check terminalTree_simplyConnected
#check terminalTree_rootRoute_edge_coherence
#check terminalTree_rootRoute_edge_graph_homotopy
#check terminalSecondComposite_vertex
#check terminalSecondVertexTrack
#check terminalSecondComposite_treeEdge_constant
#check terminalSecondComposite_treeEdge_eq_refl
#check terminalTree_loop_nullhomotopic_in_graph

#print axioms terminalTree_rootRoute_edge_coherence
#print axioms terminalSecondComposite_treeEdge_constant
#print axioms terminalSecondComposite_treeEdge_eq_refl

end MobiusTopology
