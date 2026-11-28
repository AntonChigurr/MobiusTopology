import MobiusTopology.TerminalBouquetHomeomorph

/-!
# Stage 6 — A concrete candidate for the homotopy inverse of tree collapse

The preceding modules already prove a HOMEOMORPHISM between the finite
bouquet of intervals and the graph quotient by the spanning tree.

This file constructs a continuous map in the OPPOSITE direction:

    terminalTreeCollapsedSpace n hn → terminalRealization n hn.

For each non-tree edge a--b, its corresponding bouquet interval is mapped
along the following actual based loop in the original graph:

    root --[tree route]--> a --[edge]--> b --[tree route]--> root.

Crucially, the two tree routes in this construction lie INSIDE the
geometric realization of the chosen spanning tree, not merely inside
its ambient graph.  That will make their quotient images constant.

The construction is unconditional, with no new axioms, sorry, or admit.
It is NOT YET a homotopy inverse: we still need to construct and verify
homotopies of both compositions with the relevant identity maps.
-/

namespace MobiusTopology

/-- Choose an actual path from the selected root to a vertex, INSIDE
    the geometric realization of the spanning tree. -/
noncomputable def terminalRootInternalRoute
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    Path (terminalTreeVertex n hn (terminalRoot n hn))
      (terminalTreeVertex n hn a) :=
  Classical.choice
    (terminalTreeVertices_haveInternalPath n hn (terminalRoot n hn) a)

/-- The inclusion of the tree into the graph induces a rooted path
    in the REAL terminal graph, with exactly the intended endpoints. -/
noncomputable def terminalRootIncludedRoute
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    Path (terminalVertex n hn (terminalRoot n hn))
      (terminalVertex n hn a) := by
  let p := (terminalRootInternalRoute n hn a).map
    (terminalTreeInclusion_continuous n hn)
  exact p.cast
    (terminalTreeInclusion_vertex n hn (terminalRoot n hn)).symm
    (terminalTreeInclusion_vertex n hn a).symm

/-- Every point of the tree, not just its vertices, maps to the
    collapsed basepoint under the original quotient projection. -/
theorem terminalCollapseProjection_inclusion_constant
    (n : ℕ) (hn : n ≥ 4)
    (x : terminalTreeRealization n hn) :
    terminalTreeCollapseProjection n hn (terminalTreeInclusion n hn x) =
      terminalCollapseBasepoint n hn := by
  apply (terminalCollapseProjection_eq_basepoint_iff n hn _).2
  rw [← terminalTreeInclusion_range n hn]
  exact ⟨x, rfl⟩

/-- In particular, the quotient image of each chosen INTERNAL tree
    route is constant, point by point, throughout its parameter interval. -/
theorem terminalRootInternalRoute_collapses
    (n : ℕ) (hn : n ≥ 4)
    (a : Vertex n) (t : Set.Icc (0 : ℝ) 1) :
    terminalTreeCollapseProjection n hn
      (terminalTreeInclusion n hn (terminalRootInternalRoute n hn a t)) =
        terminalCollapseBasepoint n hn := by
  exact terminalCollapseProjection_inclusion_constant n hn _

/-- One concrete based loop in the UNCOLLAPSED graph for each edge
    outside the spanning tree.  The edge orientation agrees with the
    previously verified bouquet-to-quotient map. -/
noncomputable def terminalLiftedNonTreeEdgeLoop
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    Path (terminalVertex n hn (terminalRoot n hn))
      (terminalVertex n hn (terminalRoot n hn)) := by
  let a := coverEdgeFirst n hn e
  let b := coverEdgeSecond n hn e
  let p : Path (terminalVertex n hn (terminalRoot n hn))
        (terminalVertex n hn a) :=
    terminalRootIncludedRoute n hn a
  let edge : Path (terminalVertex n hn a) (terminalVertex n hn b) :=
    terminalGeometricEdgePath n hn a b (coverEdge_spec n hn e).2.1
  let q : Path (terminalVertex n hn (terminalRoot n hn))
        (terminalVertex n hn b) :=
    terminalRootIncludedRoute n hn b
  exact (p.trans edge).trans q.symm

/-- Evaluate these loops on the disjoint union of all edge intervals. -/
noncomputable def terminalLiftedBouquetSource
    (n : ℕ) (hn : n ≥ 4) :
    terminalBouquetIntervals n hn → terminalRealization n hn :=
  fun z => terminalLiftedNonTreeEdgeLoop n hn z.1 z.2

/-- Continuous on the disjoint union because each constituent is an
    actual continuous path in the terminal realization. -/
theorem terminalLiftedBouquetSource_continuous
    (n : ℕ) (hn : n ≥ 4) :
    Continuous (terminalLiftedBouquetSource n hn) := by
  apply continuous_sigma
  intro e
  exact (terminalLiftedNonTreeEdgeLoop n hn e).continuous

/-- All interval endpoints evaluate to the SAME root point, so the
    constructed map respects the actual bouquet equivalence relation. -/
theorem terminalLiftedBouquetSource_endpoint
    (n : ℕ) (hn : n ≥ 4)
    (z : terminalBouquetIntervals n hn)
    (hz : terminalBouquetIsEndpoint n hn z) :
    terminalLiftedBouquetSource n hn z =
      terminalVertex n hn (terminalRoot n hn) := by
  rcases z with ⟨e, t⟩
  rcases hz with hzero | hone
  · have ht : t = (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) :=
      Subtype.ext hzero
    subst t
    exact (terminalLiftedNonTreeEdgeLoop n hn e).source
  · have ht : t = (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) :=
      Subtype.ext hone
    subst t
    exact (terminalLiftedNonTreeEdgeLoop n hn e).target

/-- Exact compatibility with the endpoint-gluing relation. -/
theorem terminalLiftedBouquetSource_respects
    (n : ℕ) (hn : n ≥ 4)
    (x y : terminalBouquetIntervals n hn)
    (h : terminalBouquetSetoid n hn x y) :
    terminalLiftedBouquetSource n hn x =
      terminalLiftedBouquetSource n hn y := by
  rcases h with hxy | ⟨hx, hy⟩
  · exact congrArg (terminalLiftedBouquetSource n hn) hxy
  · calc
      terminalLiftedBouquetSource n hn x =
          terminalVertex n hn (terminalRoot n hn) :=
        terminalLiftedBouquetSource_endpoint n hn x hx
      _ = terminalLiftedBouquetSource n hn y :=
        (terminalLiftedBouquetSource_endpoint n hn y hy).symm

/-- An ACTUAL map from the finite bouquet into the original graph.
    Not a formal generator or an assumed inverse. -/
noncomputable def terminalLiftedBouquetToGraph
    (n : ℕ) (hn : n ≥ 4) :
    terminalBouquetSpace n hn → terminalRealization n hn :=
  Quotient.lift
    (terminalLiftedBouquetSource n hn)
    (terminalLiftedBouquetSource_respects n hn)

/-- The new map is continuous with respect to the real quotient
    topology of the bouquet. -/
theorem terminalLiftedBouquetToGraph_continuous
    (n : ℕ) (hn : n ≥ 4) :
    Continuous (terminalLiftedBouquetToGraph n hn) := by
  apply (terminalBouquetProjection_isQuotientMap n hn).continuous_iff.mpr
  change Continuous (terminalLiftedBouquetSource n hn)
  exact terminalLiftedBouquetSource_continuous n hn

/-- It agrees on every constituent edge interval with the concrete
    loop root→a→b→root. -/
theorem terminalLiftedBouquetToGraph_interval
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn)
    (t : Set.Icc (0 : ℝ) 1) :
    terminalLiftedBouquetToGraph n hn
      (terminalBouquetIntervalMap n hn e t) =
        terminalLiftedNonTreeEdgeLoop n hn e t := by
  rfl

/-- The continuous candidate for an inverse to the actual quotient
    projection is obtained by using the ALREADY PROVED homeomorphism
    from the bouquet to the tree-collapsed graph. -/
noncomputable def terminalTreeCollapseInverseCandidate
    (n : ℕ) (hn : n ≥ 4) :
    C(terminalTreeCollapsedSpace n hn, terminalRealization n hn) := by
  refine ⟨fun x => terminalLiftedBouquetToGraph n hn
      ((terminalBouquetHomeomorph n hn).symm x), ?_⟩
  exact (terminalLiftedBouquetToGraph_continuous n hn).comp
    (terminalBouquetHomeomorph n hn).symm.continuous

#check terminalRootInternalRoute
#check terminalRootIncludedRoute
#check terminalRootInternalRoute_collapses
#check terminalLiftedNonTreeEdgeLoop
#check terminalLiftedBouquetSource_continuous
#check terminalLiftedBouquetSource_respects
#check terminalLiftedBouquetToGraph_continuous
#check terminalTreeCollapseInverseCandidate

#print axioms terminalLiftedBouquetSource_respects
#print axioms terminalLiftedBouquetToGraph_continuous
#print axioms terminalTreeCollapseInverseCandidate

end MobiusTopology
