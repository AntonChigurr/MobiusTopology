import MobiusTopology.SpanningTreeCycleRank
import Mathlib.Topology.Path

/-!
# Stage 6: geometric tree routes and loops of non-tree edges

This module prepares the topological data for the eventual contraction
of the spanning tree.  Every graph edge is turned into an actual continuous
path in the barycentric realization; finite tree walks yield geometric
paths, and every non-tree edge then determines a based loop.

Mathematical scope:
* Establishes paths and cycles in the *actual* terminal realization.
* Does NOT prove that distinct loops are homotopically independent.
* Does NOT prove contraction of the tree or a wedge-of-circles equivalence.

The remaining quotient/wedge equivalence must be proved separately.
No axioms, sorry, admit, or native_decide are introduced here.
-/

namespace MobiusTopology

/-- The point of the terminal barycentric realization represented by a vertex. -/
noncomputable def terminalVertex
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    terminalRealization n hn :=
  ⟨barycentricVertex n a, final_vertex_in_realization n hn a⟩

/-- Convert the continuous barycentric edge arc into an honest Mathlib `Path`. -/
noncomputable def terminalGeometricEdgePath
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageGraph n hn).Adj a b) :
    Path (terminalVertex n hn a) (terminalVertex n hn b) :=
  { toFun := terminalEdgePath n hn a b hab
    continuous_toFun := terminalEdgePath_continuous n hn a b hab
    source' := by
      apply Subtype.ext
      exact terminalEdgePath_start n hn a b hab
    target' := by
      apply Subtype.ext
      exact terminalEdgePath_finish n hn a b hab }

/-- A walk in the chosen spanning tree lifts to a continuous path
between its endpoints in the *original* terminal realization. -/
theorem terminalTreeReachable_hasGeometricPath
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (h : (fifthStageSpanningTree n hn).Reachable a b) :
    Nonempty (Path (terminalVertex n hn a) (terminalVertex n hn b)) := by
  have hchain :
      Relation.ReflTransGen (fifthStageSpanningTree n hn).Adj a b :=
    (SimpleGraph.reachable_iff_reflTransGen
      (G := fifthStageSpanningTree n hn) a b).mp h
  induction hchain with
  | refl =>
      exact ⟨Path.refl _⟩
  | tail hprev hlast ih =>
      have hprevReach : (fifthStageSpanningTree n hn).Reachable a _ :=
      (SimpleGraph.reachable_iff_reflTransGen
        (G := fifthStageSpanningTree n hn) a _).mpr hprev
      obtain ⟨γ⟩ := ih hprevReach
      have hadj : (fifthStageGraph n hn).Adj _ _ :=
        (fifthStageSpanningTree_le n hn) hlast
      exact ⟨γ.trans (terminalGeometricEdgePath n hn _ _ hadj)⟩

/-- The chosen tree is connected, so there is a geometric path
between every pair of realized vertices. -/
theorem terminalTreeVertices_haveGeometricPath
    (n : ℕ) (hn : n ≥ 4) (a b : Vertex n) :
    Nonempty (Path (terminalVertex n hn a) (terminalVertex n hn b)) := by
  apply terminalTreeReachable_hasGeometricPath n hn a b
  exact (fifthStageSpanningTree_isTree n hn).preconnected a b

/-- An explicit (classically selected) tree route between any vertices. -/
noncomputable def terminalTreeRoute
    (n : ℕ) (hn : n ≥ 4) (a b : Vertex n) :
    Path (terminalVertex n hn a) (terminalVertex n hn b) :=
  Classical.choice (terminalTreeVertices_haveGeometricPath n hn a b)

/-- Following the tree from `a` to `b`, and returning along the graph
edge `b--a`, gives an actual topological loop at `a`. -/
noncomputable def terminalLoopFromEdge
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageGraph n hn).Adj a b) :
    Path (terminalVertex n hn a) (terminalVertex n hn a) :=
  (terminalTreeRoute n hn a b).trans
    (terminalGeometricEdgePath n hn b a (hab.symm))

/-- A distinguished vertex that will become the basepoint of the bouquet. -/
def terminalRoot (n : ℕ) (hn : n ≥ 4) : Vertex n :=
  ⟨0, by omega⟩

/-- Based loop: travel from the distinguished root along the tree,
traverse the fundamental edge-loop, and return along the same tree route. -/
noncomputable def terminalRootedLoopFromEdge
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageGraph n hn).Adj a b) :
    Path (terminalVertex n hn (terminalRoot n hn))
      (terminalVertex n hn (terminalRoot n hn)) :=
  let p := terminalTreeRoute n hn (terminalRoot n hn) a
  (p.trans (terminalLoopFromEdge n hn a b hab)).trans p.symm

/-- A non-tree edge of the *actual* graph admits two endpoints with
valid adjacency in the graph and no adjacency in the chosen tree. -/
theorem fifthStageNonTreeEdge_endpoints
    (n : ℕ) (hn : n ≥ 4)
    (e : Sym2 (Vertex n))
    (he : e ∈ fifthStageNonTreeEdges n hn) :
    ∃ a b : Vertex n,
      e = s(a, b) ∧
      (fifthStageGraph n hn).Adj a b ∧
      ¬ (fifthStageSpanningTree n hn).Adj a b := by
  classical
  have hgraph : e ∈ (fifthStageGraph n hn).edgeSet :=
    (mem_fifthStageFiniteEdges_iff n _ e).mp
      ((Finset.mem_sdiff.mp he).1)
  have htree : e ∉ (fifthStageSpanningTree n hn).edgeSet := by
    intro ht
    exact (Finset.mem_sdiff.mp he).2
      ((mem_fifthStageFiniteEdges_iff n _ e).mpr ht)
  clear he
  revert hgraph htree
  refine Sym2.inductionOn e ?_
  intro a b hgraph htree
  have hab : (fifthStageGraph n hn).Adj a b :=
    (SimpleGraph.mem_edgeSet _).mp hgraph
  have hnot : ¬ (fifthStageSpanningTree n hn).Adj a b := by
    intro ht
    exact htree ((SimpleGraph.mem_edgeSet _).mpr ht)
  exact ⟨a, b, rfl, hab, hnot⟩

/-- A *concrete* continuous loop indexed by every non-tree edge.
The two endpoint choices are classical; the path itself is built by
concatenating the actual edge paths and tree routes.

No independence or freeness claim is made here; these are the candidate
circle generators for the subsequent tree-contraction theorem. -/
noncomputable def terminalRootedLoopOfNonTreeEdge
    (n : ℕ) (hn : n ≥ 4)
    (e : {e : Sym2 (Vertex n) // e ∈ fifthStageNonTreeEdges n hn}) :
    Path (terminalVertex n hn (terminalRoot n hn))
      (terminalVertex n hn (terminalRoot n hn)) := by
  let hw := fifthStageNonTreeEdge_endpoints n hn e.val e.property
  let a : Vertex n := Classical.choose hw
  let hb := Classical.choose_spec hw
  let b : Vertex n := Classical.choose hb
  have hab : (fifthStageGraph n hn).Adj a b :=
    (Classical.choose_spec hb).2.1
  exact terminalRootedLoopFromEdge n hn a b hab

#check terminalGeometricEdgePath
#check terminalTreeReachable_hasGeometricPath
#check terminalTreeRoute
#check terminalLoopFromEdge
#check fifthStageNonTreeEdge_endpoints
#check terminalRootedLoopOfNonTreeEdge

#print axioms terminalTreeReachable_hasGeometricPath
#print axioms fifthStageNonTreeEdge_endpoints
#print axioms terminalRootedLoopOfNonTreeEdge

end MobiusTopology
