import MobiusTopology.TerminalBouquetPathHomotopyGluing

/-!
# Stage 6: the first composite reduces to a concrete local path-homotopy

The GLOBAL topological gluing step is now available from the preceding
files.  This file connects it to the specific maps already defined in
TerminalTreeCollapseInverseCandidate and the real bouquet homeomorphism.

The sole remaining input for this implication is a HOMOTOPY REL ENDPOINTS,
for each non-tree edge, between the projected lifted root-edge-root loop
and the original collapsed geometric edge loop.  It is deliberately an
explicit assumption here, NOT a new axiom or an asserted theorem.

The next lemma must establish that input using Path.map_trans/map_symm,
that the tree routes collapse to Path.refl, and the two Mathlib path
homotopies Path.Homotopic.refl_trans/trans_refl.
-/

namespace MobiusTopology

/-- The loop in the quotient obtained from the actual lifted loop
root -> a -> b -> root in the original graph. -/
noncomputable def terminalProjectedLiftedLoop
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    Path (terminalCollapseBasepoint n hn)
      (terminalCollapseBasepoint n hn) := by
  let root := terminalRoot n hn
  let w := (terminalLiftedNonTreeEdgeLoop n hn e).map
    (terminalTreeCollapseProjection_continuous n hn)
  exact w.cast
    (terminalCollapseProjection_vertex n hn root).symm
    (terminalCollapseProjection_vertex n hn root).symm

/-- An actual local topology assertion; it must still be PROVED,
not just stated as a definition, to finish the first homotopy. -/
def TerminalProjectedLoopHomotopies
    (n : ℕ) (hn : n ≥ 4) : Prop :=
  ∀ e : terminalBouquetIndex n hn,
    (terminalProjectedLiftedLoop n hn e).Homotopic
      (terminalCollapsedLoopFamily n hn e)

/-- Restriction of q ∘ s (after the known homeomorphism) to an edge
is precisely the loop obtained by projecting the lifted root-route. -/
theorem terminalFirstComposite_on_bouquet_edge
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn)
    (t : Set.Icc (0 : ℝ) 1) :
    terminalTreeCollapseComposite n hn
      ((terminalBouquetHomeomorph n hn)
        (terminalBouquetIntervalMap n hn e t)) =
      terminalProjectedLiftedLoop n hn e t := by
  change terminalTreeCollapseProjection n hn
      (terminalLiftedBouquetToGraph n hn
        ((terminalBouquetHomeomorph n hn).symm
          ((terminalBouquetHomeomorph n hn)
            (terminalBouquetIntervalMap n hn e t)))) =
    terminalTreeCollapseProjection n hn
      (terminalLiftedNonTreeEdgeLoop n hn e t)
  rw [(terminalBouquetHomeomorph n hn).symm_apply_apply]
  rfl

/-- Restriction of the identity target, via the verified
homeomorphism, is exactly the actual collapsed edge loop. -/
theorem terminalFirstIdentity_on_bouquet_edge
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn)
    (t : Set.Icc (0 : ℝ) 1) :
    (terminalBouquetHomeomorph n hn)
      (terminalBouquetIntervalMap n hn e t) =
      terminalCollapsedLoopFamily n hn e t := by
  exact terminalBouquetToCollapsed_interval n hn e t

/-- Once the projected lifted edge loops are homotopic to the direct
collapsed edge loops rel endpoints, the FIRST GLOBAL HOMOTOPY follows.
The actual continuous two-parameter homotopy on the bouquet is
constructed by the earlier verified glue theorem and transported by
the already verified homeomorphism onto the collapsed-graph space. -/
theorem terminalTreeCollapseFirstHomotopy_of_projectedLoops
    (n : ℕ) (hn : n ≥ 4)
    (hpaths : TerminalProjectedLoopHomotopies n hn) :
    TerminalTreeCollapseFirstHomotopyGoal n hn := by
  let forward : C(terminalBouquetSpace n hn, terminalTreeCollapsedSpace n hn) :=
    ⟨fun x => terminalBouquetHomeomorph n hn x,
      (terminalBouquetHomeomorph n hn).continuous⟩
  let backward : C(terminalTreeCollapsedSpace n hn, terminalBouquetSpace n hn) :=
    ⟨fun x => (terminalBouquetHomeomorph n hn).symm x,
      (terminalBouquetHomeomorph n hn).symm.continuous⟩
  have hb : ((terminalTreeCollapseComposite n hn).comp forward).Homotopic forward := by
    apply terminalBouquetHomotopic_of_pathwise n hn
      (terminalCollapseBasepoint n hn)
      ((terminalTreeCollapseComposite n hn).comp forward) forward
      (terminalProjectedLiftedLoop n hn)
      (terminalCollapsedLoopFamily n hn)
    · intro e t
      exact terminalFirstComposite_on_bouquet_edge n hn e t
    · intro e t
      exact terminalFirstIdentity_on_bouquet_edge n hn e t
    · exact hpaths
  obtain ⟨HB⟩ := hb
  let HQ := HB.compContinuousMap backward
  have hleft : ((terminalTreeCollapseComposite n hn).comp forward).comp backward =
      terminalTreeCollapseComposite n hn := by
    ext x
    change terminalTreeCollapseComposite n hn
      ((terminalBouquetHomeomorph n hn)
        ((terminalBouquetHomeomorph n hn).symm x)) =
      terminalTreeCollapseComposite n hn x
    rw [(terminalBouquetHomeomorph n hn).apply_symm_apply]
  have hright : forward.comp backward =
      ContinuousMap.id (terminalTreeCollapsedSpace n hn) := by
    ext x
    change (terminalBouquetHomeomorph n hn)
      ((terminalBouquetHomeomorph n hn).symm x) = x
    exact (terminalBouquetHomeomorph n hn).apply_symm_apply x
  exact ⟨HQ.cast hleft hright⟩

#check terminalProjectedLiftedLoop
#check TerminalProjectedLoopHomotopies
#check terminalFirstComposite_on_bouquet_edge
#check terminalFirstIdentity_on_bouquet_edge
#check terminalTreeCollapseFirstHomotopy_of_projectedLoops

#print axioms terminalTreeCollapseFirstHomotopy_of_projectedLoops

end MobiusTopology
