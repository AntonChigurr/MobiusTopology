import MobiusTopology.TerminalTreeClosedQuotient

/-!
# Stage 6: the bouquet is homeomorphic to the tree-collapsed graph

This module avoids introducing a Hausdorff hypothesis on the quotient.
We prove the existing continuous bijection is CLOSED, using:

1. the finite disjoint union of intervals is compact;
2. every edge-parametrization lifts continuously to the ORIGINAL
   barycentric graph realization, which is Hausdorff;
3. the tree-collapse projection is a closed quotient map, proved
   in `TerminalTreeClosedQuotient` from the concrete closed tree carrier.

For every closed subset C of the bouquet, its image is the image under
q of a compact, hence closed, subset of the original graph. Therefore
F maps closed sets to closed sets, and the already checked bijection is
an actual homeomorphism.

This does NOT prove that q : |G| → |G|/|T| is a homotopy equivalence.
That is the separate remaining topological obligation in Stage 6.
-/

namespace MobiusTopology

/-- Evaluate the non-tree edge at its original barycentric point,
BEFORE collapsing the spanning tree. -/
noncomputable def terminalBouquetUncollapsedSource
    (n : ℕ) (hn : n ≥ 4) :
    terminalBouquetIntervals n hn → terminalRealization n hn :=
  fun z => terminalEdgePath n hn
    (coverEdgeFirst n hn z.1) (coverEdgeSecond n hn z.1)
    (coverEdge_spec n hn z.1).2.1 z.2

/-- The actual uncollapsed collection of edge arcs is continuous
on the finite disjoint union of closed intervals. -/
theorem terminalBouquetUncollapsedSource_continuous
    (n : ℕ) (hn : n ≥ 4) :
    Continuous (terminalBouquetUncollapsedSource n hn) := by
  apply continuous_sigma
  intro e
  exact terminalEdgePath_continuous n hn
    (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
    (coverEdge_spec n hn e).2.1

/-- The crucial commutative square: using the bouquet projection and
then F agrees with using the original barycentric edge arcs and then
collapsing the tree. -/
theorem terminalBouquetUncollapsed_commutes
    (n : ℕ) (hn : n ≥ 4)
    (z : terminalBouquetIntervals n hn) :
    terminalBouquetToCollapsed n hn
      (terminalBouquetProjection n hn z) =
      terminalTreeCollapseProjection n hn
        (terminalBouquetUncollapsedSource n hn z) := by
  rcases z with ⟨e, t⟩
  exact (terminalBouquetToCollapsed_interval n hn e t).trans
    (terminalCollapsedLoopSource_as_edge n hn e t)

/-- The image of a subset of the bouquet can be calculated via its
preimage in the disjoint union of intervals and the original uncollapsed
edge parametrizations. No inverse map or Hausdorff quotient is assumed. -/
theorem terminalBouquetToCollapsed_image_eq
    (n : ℕ) (hn : n ≥ 4)
    (C : Set (terminalBouquetSpace n hn)) :
    terminalBouquetToCollapsed n hn '' C =
      terminalTreeCollapseProjection n hn ''
        (terminalBouquetUncollapsedSource n hn ''
          (terminalBouquetProjection n hn ⁻¹' C)) := by
  ext y
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hrepr : ∃ z : terminalBouquetIntervals n hn,
        terminalBouquetProjection n hn z = b := by
      refine Quotient.inductionOn b ?_
      intro z
      exact ⟨z, rfl⟩
    obtain ⟨z, hz⟩ := hrepr
    refine ⟨terminalBouquetUncollapsedSource n hn z,
      ⟨z, ?_, rfl⟩, ?_⟩
    · change terminalBouquetProjection n hn z ∈ C
      rw [hz]
      exact hb
    · have heq := terminalBouquetUncollapsed_commutes n hn z
      rw [hz] at heq
      exact heq.symm
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨terminalBouquetProjection n hn z, hz,
      terminalBouquetUncollapsed_commutes n hn z⟩

/-- The already verified continuous bijection is also a CLOSED map.
This is an unconditional theorem about the actual quotient topology. -/
theorem terminalBouquetToCollapsed_isClosedMap
    (n : ℕ) (hn : n ≥ 4) :
    IsClosedMap (terminalBouquetToCollapsed n hn) := by
  intro C hC
  let : CompactSpace (terminalBouquetIntervals n hn) :=
    terminalBouquetIntervals_compact n hn
  have hpre : IsCompact
      (terminalBouquetProjection n hn ⁻¹' C) :=
    (hC.preimage (terminalBouquetProjection_continuous n hn)).isCompact
  have himage : IsCompact
      (terminalBouquetUncollapsedSource n hn ''
        (terminalBouquetProjection n hn ⁻¹' C)) :=
    hpre.image (terminalBouquetUncollapsedSource_continuous n hn)
  have hclosed : IsClosed
      (terminalBouquetUncollapsedSource n hn ''
        (terminalBouquetProjection n hn ⁻¹' C)) := by
    exact himage.isClosed
  rw [terminalBouquetToCollapsed_image_eq n hn C]
  exact terminalTreeCollapseProjection_isClosedMap n hn
    (terminalBouquetUncollapsedSource n hn ''
      (terminalBouquetProjection n hn ⁻¹' C)) hclosed

/-- The bouquet-to-collapsed-graph map is an ACTUAL homeomorphism,
not merely a continuous bijection with an unproved T2 hypothesis. -/
theorem terminalBouquetToCollapsed_isHomeomorph
    (n : ℕ) (hn : n ≥ 4) :
    IsHomeomorph (terminalBouquetToCollapsed n hn) :=
  (terminalBouquetToCollapsed_homeomorph_iff_closedMap n hn).2
    (terminalBouquetToCollapsed_isClosedMap n hn)

/-- Bundled topological equivalence between the precise finite bouquet
and the quotient of the terminal graph by its chosen spanning tree. -/
noncomputable def terminalBouquetHomeomorph
    (n : ℕ) (hn : n ≥ 4) :
    terminalBouquetSpace n hn ≃ₜ terminalTreeCollapsedSpace n hn :=
  IsHomeomorph.homeomorph (terminalBouquetToCollapsed n hn)
    (terminalBouquetToCollapsed_isHomeomorph n hn)

#check terminalBouquetUncollapsedSource_continuous
#check terminalBouquetUncollapsed_commutes
#check terminalBouquetToCollapsed_image_eq
#check terminalBouquetToCollapsed_isClosedMap
#check terminalBouquetToCollapsed_isHomeomorph
#check terminalBouquetHomeomorph

#print axioms terminalBouquetToCollapsed_isClosedMap
#print axioms terminalBouquetToCollapsed_isHomeomorph
#print axioms terminalBouquetHomeomorph

end MobiusTopology
