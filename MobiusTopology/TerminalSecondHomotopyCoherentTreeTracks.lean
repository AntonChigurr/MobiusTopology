import MobiusTopology.TerminalSecondHomotopyBoundaryCancellation

/-!
# Stage 6: coherent vertex tracks for the second global homotopy

This is a new piece of the proof of `s ∘ q ~ id` on the original graph.

The previous module proved cancellation using the root routes chosen when
constructing `s`.  But a homotopy on the whole graph needs the boundary
tracks at different edges to come from ONE AND THE SAME continuous
homotopy on the spanning tree.

We now:
* select an actual continuous contraction in the direction root → id
  of the existing geometric tree;
* compose it with the inclusion into the original geometric graph,
  obtaining an actual jointly continuous two-parameter map (the tree prism);
* take every vertex track from this SAME prism;
* show that these tracks are path-homotopic in the tree to the routes
  originally used to construct `s`;
* prove that on every non-tree edge the whiskered second-composite loop,
  using THESE coherent tracks, is homotopic relative endpoints to the
  original edge.

This does not yet give a continuous homotopy on the interiors of the
non-tree edges.  Filling those edge squares, with the EXACT boundary
tracks supplied by the tree prism, and proving continuity of the final
gluing are still outstanding.

No sorry, admit, custom axioms, or assumptions of the global goal.
-/

namespace MobiusTopology

/-- One continuous homotopy on the geometric spanning tree from the
root-constant map to the identity.  It comes from the ALREADY PROVED
contractibility of the tree, not from an assumed ambient retraction. -/
noncomputable def terminalCoherentTreeHomotopy
    (n : ℕ) (hn : n ≥ 4) :
    (ContinuousMap.const (terminalTreeRealization n hn)
      (terminalTreeVertex n hn (terminalRoot n hn))).Homotopy
    (ContinuousMap.id (terminalTreeRealization n hn)) :=
  Classical.choice ((terminalTree_id_homotopic_const_root n hn).symm)

/-- The actual continuous two-parameter map on the spanning tree,
with VALUES IN THE ORIGINAL GRAPH.  The time parameter is first. -/
noncomputable def terminalCoherentTreePrism
    (n : ℕ) (hn : n ≥ 4) :
    C((Set.Icc (0 : ℝ) 1) × terminalTreeRealization n hn,
      terminalRealization n hn) :=
  (terminalTreeInclusionContinuousMap n hn).comp
    (terminalCoherentTreeHomotopy n hn).toContinuousMap

/-- At time zero the tree prism equals the actual second composite
restricted to the tree. -/
theorem terminalCoherentTreePrism_zero
    (n : ℕ) (hn : n ≥ 4)
    (x : terminalTreeRealization n hn) :
    terminalCoherentTreePrism n hn (0, x) =
      terminalTreeSecondComposite n hn (terminalTreeInclusion n hn x) := by
  change terminalTreeInclusion n hn
      (terminalCoherentTreeHomotopy n hn (0, x)) = _
  calc
    terminalTreeInclusion n hn
        (terminalCoherentTreeHomotopy n hn (0, x)) =
        terminalTreeInclusion n hn
          (terminalTreeVertex n hn (terminalRoot n hn)) :=
      congrArg (terminalTreeInclusion n hn)
        ((terminalCoherentTreeHomotopy n hn).map_zero_left x)
    _ = terminalTreeSecondComposite n hn
        (terminalTreeInclusion n hn x) :=
      (terminalTreeInclusion_vertex n hn (terminalRoot n hn)).trans
        (terminalTreeSecondComposite_on_tree n hn x).symm

/-- At time one the tree prism is the inclusion of the same tree
point into the original graph. -/
theorem terminalCoherentTreePrism_one
    (n : ℕ) (hn : n ≥ 4)
    (x : terminalTreeRealization n hn) :
    terminalCoherentTreePrism n hn (1, x) =
      terminalTreeInclusion n hn x := by
  change terminalTreeInclusion n hn
      (terminalCoherentTreeHomotopy n hn (1, x)) = _
  exact congrArg (terminalTreeInclusion n hn)
    ((terminalCoherentTreeHomotopy n hn).map_one_left x)

/-- The path obtained by evaluating the SAME global tree homotopy
at a vertex.  Its endpoints are the root and that vertex. -/
noncomputable def terminalCoherentInternalVertexRoute
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    Path (terminalTreeVertex n hn (terminalRoot n hn))
      (terminalTreeVertex n hn a) :=
  (terminalCoherentTreeHomotopy n hn).evalAt (terminalTreeVertex n hn a)

/-- The coherent root-to-vertex track, now regarded as a path inside
the ACTUAL ambient graph. -/
noncomputable def terminalCoherentIncludedVertexRoute
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    Path (terminalVertex n hn (terminalRoot n hn))
      (terminalVertex n hn a) := by
  let p := (terminalCoherentInternalVertexRoute n hn a).map
    (terminalTreeInclusion_continuous n hn)
  exact p.cast
    (terminalTreeInclusion_vertex n hn (terminalRoot n hn)).symm
    (terminalTreeInclusion_vertex n hn a).symm

/-- Crucial compatibility: the chosen path for each vertex is
exactly the restriction of the SAME jointly continuous tree prism.
This is a pointwise identity, not merely a homotopy of vertex tracks. -/
theorem terminalCoherentIncludedVertexRoute_prism
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n)
    (t : Set.Icc (0 : ℝ) 1) :
    terminalCoherentIncludedVertexRoute n hn a t =
      terminalCoherentTreePrism n hn
        (t, terminalTreeVertex n hn a) := by
  change terminalTreeInclusion n hn
      ((terminalCoherentTreeHomotopy n hn).evalAt
        (terminalTreeVertex n hn a) t) =
    terminalTreeInclusion n hn
      (terminalCoherentTreeHomotopy n hn
        (t, terminalTreeVertex n hn a))
  rw [ContinuousMap.Homotopy.evalAt_apply]

/-- In a contractible tree the coherent track is based-path-homotopic
to the earlier arbitrarily chosen route. -/
theorem terminalCoherentInternalVertexRoute_homotopic
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    (terminalCoherentInternalVertexRoute n hn a).Homotopic
      (terminalRootInternalRoute n hn a) := by
  exact terminalTree_any_paths_homotopic n hn _ _

/-- The same statement AFTER including both routes in the original
graph and changing the endpoints from tree vertices to graph vertices. -/
theorem terminalCoherentIncludedVertexRoute_homotopic
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    (terminalCoherentIncludedVertexRoute n hn a).Homotopic
      (terminalRootIncludedRoute n hn a) := by
  have h := (terminalCoherentInternalVertexRoute_homotopic n hn a).map
    (terminalTreeInclusionContinuousMap n hn)
  exact h.pathCast
    (terminalTreeInclusion_vertex n hn (terminalRoot n hn)).symm
    (terminalTreeInclusion_vertex n hn a).symm

/-- A general cancellation lemma: the two boundary paths may differ
from the routes p and q used to form the original rooted loop,
provided they are homotopic to p and q REL ENDPOINTS. -/
theorem terminal_rootedDetour_cancel_coherent
    {X : Type*} [TopologicalSpace X]
    {r a b : X}
    (p p' : Path r a) (edge : Path a b) (q q' : Path r b)
    (hp : p'.Homotopic p) (hq : q'.Homotopic q) :
    ((p'.symm.trans ((p.trans edge).trans q.symm)).trans q').Homotopic
      edge := by
  have hleft :
      (p'.symm.trans ((p.trans edge).trans q.symm)).Homotopic
        (p.symm.trans ((p.trans edge).trans q.symm)) :=
    Path.Homotopic.hcomp hp.symm₂
      (Path.Homotopic.refl ((p.trans edge).trans q.symm))
  have hright :
      ((p'.symm.trans ((p.trans edge).trans q.symm)).trans q').Homotopic
        ((p.symm.trans ((p.trans edge).trans q.symm)).trans q) :=
    Path.Homotopic.hcomp hleft hq
  exact hright.trans (terminal_rootedDetour_cancel_both p edge q)

/-- The rooted detour of s∘q over the non-tree edge e, now whiskered
by the COHERENT vertex tracks from the SINGLE tree prism. -/
noncomputable def terminalCoherentWhiskeredNonTreeEdge
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn) :
    Path (terminalVertex n hn (coverEdgeFirst n hn e))
      (terminalVertex n hn (coverEdgeSecond n hn e)) :=
  (((terminalCoherentIncludedVertexRoute n hn
      (coverEdgeFirst n hn e)).symm.trans
    (terminalSecondComposite_edgeLoop n hn
      (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
      (coverEdge_spec n hn e).2.1)).trans
    (terminalCoherentIncludedVertexRoute n hn
      (coverEdgeSecond n hn e)))

/-- MAIN NEW LOCAL RESULT.  The second composite on EACH non-tree
edge satisfies the exact relative-endpoint homotopy obstruction using
the same boundary tracks as the single continuous tree contraction. -/
theorem terminalCoherentWhiskeredNonTreeEdge_homotopic
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn) :
    (terminalCoherentWhiskeredNonTreeEdge n hn e).Homotopic
      (terminalNonTreeGeometricEdge n hn e) := by
  let a := coverEdgeFirst n hn e
  let b := coverEdgeSecond n hn e
  let p := terminalRootIncludedRoute n hn a
  let q := terminalRootIncludedRoute n hn b
  let p' := terminalCoherentIncludedVertexRoute n hn a
  let q' := terminalCoherentIncludedVertexRoute n hn b
  let edge := terminalNonTreeGeometricEdge n hn e
  have hp : p'.Homotopic p :=
    terminalCoherentIncludedVertexRoute_homotopic n hn a
  have hq : q'.Homotopic q :=
    terminalCoherentIncludedVertexRoute_homotopic n hn b
  rw [terminalCoherentWhiskeredNonTreeEdge,
      terminalSecondComposite_nonTreeEdge_path n hn e]
  change ((p'.symm.trans ((p.trans edge).trans q.symm)).trans q').Homotopic edge
  exact terminal_rootedDetour_cancel_coherent p p' edge q q' hp hq

/-- A genuine Mathlib homotopy of fixed-endpoint paths for EVERY
non-tree edge and the coherently chosen boundary tracks. -/
noncomputable def terminalCoherentWhiskeredNonTreeEdge_homotopy
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn) :
    (terminalCoherentWhiskeredNonTreeEdge n hn e).Homotopy
      (terminalNonTreeGeometricEdge n hn e) :=
  Classical.choice (terminalCoherentWhiskeredNonTreeEdge_homotopic n hn e)

/-- Coherent vertex tracks on ALL non-tree edges have no
relative-path-homotopy obstruction. -/
theorem terminalCoherentWhiskeredNonTreeEdge_all
    (n : ℕ) (hn : n ≥ 4) :
    ∀ e : terminalBouquetIndex n hn,
      (terminalCoherentWhiskeredNonTreeEdge n hn e).Homotopic
        (terminalNonTreeGeometricEdge n hn e) := by
  intro e
  exact terminalCoherentWhiskeredNonTreeEdge_homotopic n hn e

#check terminalCoherentTreePrism
#check terminalCoherentTreePrism_zero
#check terminalCoherentTreePrism_one
#check terminalCoherentIncludedVertexRoute_prism
#check terminalCoherentIncludedVertexRoute_homotopic
#check terminal_rootedDetour_cancel_coherent
#check terminalCoherentWhiskeredNonTreeEdge_homotopic
#check terminalCoherentWhiskeredNonTreeEdge_homotopy
#check terminalCoherentWhiskeredNonTreeEdge_all

#print axioms terminalCoherentTreePrism_zero
#print axioms terminalCoherentTreePrism_one
#print axioms terminalCoherentWhiskeredNonTreeEdge_homotopic
#print axioms terminalCoherentWhiskeredNonTreeEdge_all

end MobiusTopology
