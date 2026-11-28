import MobiusTopology.TerminalSecondHomotopyTreeEdgeCells

/-!
# Stage 6 — The second composite on *all* non-tree geometric edges

This module proves genuine, unconditional geometric statements.
They are needed to construct s ∘ q ~ id on the entire graph.

(1) On every oriented non-tree edge e, the *actual* second composite
    s ∘ q agrees pointwise with the pre-existing rooted loop
    root → first(e) → second(e) → root.  No homotopy is assumed.
(2) This is an equality of Mathlib Paths, not only of point values.
(3) Replacing the root routes by the already constructed vertex
    tracks gives the exact boundary formula required by a future
    two-parameter homotopy on the edge.
(4) The tree and the non-tree edge parametrizations jointly cover
    the ENTIRE original graph realization (not merely the quotient).
(5) Hence maps out of the graph are determined by their restrictions
    to these pieces.  This will be useful when checking a glued
    global homotopy.

The remaining difficult obligation is to construct a continuous
TWO-PARAMETER deformation on each non-tree edge with the specified
vertex tracks and then glue those squares to the tree deformation.
The module does not claim such a deformation has been constructed.

No sorry/admit and no new axioms.
-/

namespace MobiusTopology

/-- The chosen oriented non-tree edge, viewed as a geometric path in
    the actual original graph. -/
noncomputable def terminalNonTreeGeometricEdge
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn) :
    Path (terminalVertex n hn (coverEdgeFirst n hn e))
      (terminalVertex n hn (coverEdgeSecond n hn e)) :=
  terminalGeometricEdgePath n hn
    (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
    (coverEdge_spec n hn e).2.1

/-- The geometric edge and its bouquet parameterization project to
    the SAME point in the collapsed graph, for every interval parameter. -/
theorem terminalNonTreeEdge_projection_eq_bouquet
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn)
    (t : Set.Icc (0 : ℝ) 1) :
    terminalTreeCollapseProjection n hn
      (terminalNonTreeGeometricEdge n hn e t) =
      (terminalBouquetHomeomorph n hn)
        (terminalBouquetIntervalMap n hn e t) := by
  calc
    terminalTreeCollapseProjection n hn
        (terminalNonTreeGeometricEdge n hn e t) =
        terminalCollapsedLoopFamily n hn e t :=
      (terminalCollapsedLoopSource_as_edge n hn e t).symm
    _ = terminalBouquetToCollapsed n hn
          (terminalBouquetIntervalMap n hn e t) :=
      (terminalBouquetToCollapsed_interval n hn e t).symm
    _ = (terminalBouquetHomeomorph n hn)
          (terminalBouquetIntervalMap n hn e t) := rfl

/-- MAIN NON-TREE EDGE FORMULA: s ∘ q on a geometric edge is
    LITERALLY the rooted loop used to build the inverse candidate. -/
theorem terminalSecondComposite_nonTreeEdge_point
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn)
    (t : Set.Icc (0 : ℝ) 1) :
    terminalTreeSecondComposite n hn
        (terminalNonTreeGeometricEdge n hn e t) =
      terminalLiftedNonTreeEdgeLoop n hn e t := by
  change terminalTreeCollapseInverseCandidate n hn
      (terminalTreeCollapseProjection n hn
        (terminalNonTreeGeometricEdge n hn e t)) = _
  rw [terminalNonTreeEdge_projection_eq_bouquet n hn e t]
  change terminalLiftedBouquetToGraph n hn
      ((terminalBouquetHomeomorph n hn).symm
        ((terminalBouquetHomeomorph n hn)
          (terminalBouquetIntervalMap n hn e t))) = _
  rw [(terminalBouquetHomeomorph n hn).symm_apply_apply]
  exact terminalLiftedBouquetToGraph_interval n hn e t

/-- This pointwise formula is also equality of the actual
    continuously parametrized based paths. -/
theorem terminalSecondComposite_nonTreeEdge_path
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    terminalSecondComposite_edgeLoop n hn
      (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
      (coverEdge_spec n hn e).2.1 =
    terminalLiftedNonTreeEdgeLoop n hn e := by
  apply Path.ext
  funext t
  exact terminalSecondComposite_nonTreeEdge_point n hn e t

/-- The vertex track, transported back to the chosen root as its
    start point, is exactly the pre-existing included root route. -/
theorem terminalSecondVertexTrack_at_root
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    (terminalSecondVertexTrack n hn a).cast
      (terminalSecondComposite_vertex n hn a).symm rfl =
      terminalRootIncludedRoute n hn a := by
  apply Path.ext
  funext t
  rfl

/-- Non-tree boundary compatibility: the second-composite edge loop
    agrees EXACTLY with the original edge whiskered by the two vertex
    tracks.  This equality supplies the boundary loop whose filling
    must be constructed for the global second homotopy. -/
theorem terminalSecondComposite_nonTreeEdge_boundary
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    terminalSecondComposite_edgeLoop n hn
      (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
      (coverEdge_spec n hn e).2.1 =
    ((((terminalSecondVertexTrack n hn
        (coverEdgeFirst n hn e)).cast
          (terminalSecondComposite_vertex n hn
            (coverEdgeFirst n hn e)).symm rfl).trans
        (terminalNonTreeGeometricEdge n hn e)).trans
        ((terminalSecondVertexTrack n hn
          (coverEdgeSecond n hn e)).cast
            (terminalSecondComposite_vertex n hn
              (coverEdgeSecond n hn e)).symm rfl).symm) := by
  rw [terminalSecondVertexTrack_at_root n hn
        (coverEdgeFirst n hn e),
      terminalSecondVertexTrack_at_root n hn
        (coverEdgeSecond n hn e)]
  exact terminalSecondComposite_nonTreeEdge_path n hn e

/-- STRONG COVERING LEMMA.  Every original graph point is either in
    the geometric spanning tree or on an actual non-tree edge arc.
    The quotient equality is converted back to equality in the graph
    using injectivity away from the tree. -/
theorem terminalGraph_tree_or_nonTreeEdge_cover
    (n : ℕ) (hn : n ≥ 4)
    (x : terminalRealization n hn) :
    x ∈ terminalTreeCarrier n hn ∨
      ∃ (e : terminalBouquetIndex n hn)
        (t : Set.Icc (0 : ℝ) 1),
        x = terminalNonTreeGeometricEdge n hn e t := by
  by_cases hx : x ∈ terminalTreeCarrier n hn
  · exact Or.inl hx
  · right
    rcases terminal_outside_tree_covered n hn x hx with
      ⟨⟨e, t⟩, hz⟩
    have hq : terminalTreeCollapseProjection n hn x =
        terminalTreeCollapseProjection n hn
          (terminalNonTreeGeometricEdge n hn e t) := by
      calc
        terminalTreeCollapseProjection n hn x =
            terminalBouquetLoopSource n hn ⟨e, t⟩ := hz.symm
        _ = terminalTreeCollapseProjection n hn
              (terminalNonTreeGeometricEdge n hn e t) :=
          terminalCollapsedLoopSource_as_edge n hn e t
    have heq : x = terminalNonTreeGeometricEdge n hn e t := by
      obtain hxy | hboth :=
        (terminalCollapseProjection_eq_iff n hn x
          (terminalNonTreeGeometricEdge n hn e t)).mp hq
      · exact hxy
      · exact False.elim (hx hboth.1)
    refine ⟨e, t, ?_⟩
    exact heq

/-- A useful EXTENSION/UNIQUENESS PRINCIPLE: to verify equality of
    two global functions on the graph, it is enough to verify them on
    the spanning tree and on all parametrized non-tree edges. -/
theorem terminalGraph_maps_eq_of_tree_and_nonTree
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type*}
    (f g : terminalRealization n hn → Y)
    (hTree : ∀ x, x ∈ terminalTreeCarrier n hn → f x = g x)
    (hEdges : ∀ (e : terminalBouquetIndex n hn)
      (t : Set.Icc (0 : ℝ) 1),
      f (terminalNonTreeGeometricEdge n hn e t) =
        g (terminalNonTreeGeometricEdge n hn e t)) :
    f = g := by
  funext x
  rcases terminalGraph_tree_or_nonTreeEdge_cover n hn x with
    hx | ⟨e, t, hx⟩
  · exact hTree x hx
  · rw [hx]
    exact hEdges e t

/-- In particular, every point OFF the tree has an exact local
    description of the second composite by a chosen rooted loop. -/
theorem terminalSecondComposite_outside_tree_description
    (n : ℕ) (hn : n ≥ 4)
    (x : terminalRealization n hn)
    (hx : x ∉ terminalTreeCarrier n hn) :
    ∃ (e : terminalBouquetIndex n hn)
      (t : Set.Icc (0 : ℝ) 1),
      x = terminalNonTreeGeometricEdge n hn e t ∧
      terminalTreeSecondComposite n hn x =
        terminalLiftedNonTreeEdgeLoop n hn e t := by
  rcases terminalGraph_tree_or_nonTreeEdge_cover n hn x with
    hTree | ⟨e, t, heq⟩
  · exact False.elim (hx hTree)
  · refine ⟨e, t, heq, ?_⟩
    rw [heq]
    exact terminalSecondComposite_nonTreeEdge_point n hn e t

#check terminalNonTreeEdge_projection_eq_bouquet
#check terminalSecondComposite_nonTreeEdge_point
#check terminalSecondComposite_nonTreeEdge_path
#check terminalSecondVertexTrack_at_root
#check terminalSecondComposite_nonTreeEdge_boundary
#check terminalGraph_tree_or_nonTreeEdge_cover
#check terminalGraph_maps_eq_of_tree_and_nonTree
#check terminalSecondComposite_outside_tree_description

#print axioms terminalSecondComposite_nonTreeEdge_point
#print axioms terminalSecondComposite_nonTreeEdge_boundary
#print axioms terminalGraph_tree_or_nonTreeEdge_cover
#print axioms terminalGraph_maps_eq_of_tree_and_nonTree

end MobiusTopology
