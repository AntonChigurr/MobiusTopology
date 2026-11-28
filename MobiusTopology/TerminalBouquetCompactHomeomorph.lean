import MobiusTopology.TerminalCollapsedLoopSeparation
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Stage 6 — Compactness and the remaining Hausdorff obligation

The earlier checked files establish a continuous bijection

  terminalBouquetToCollapsed : terminalBouquetSpace n hn →
    terminalTreeCollapsedSpace n hn.

This module proves the two spaces are compact, using the REAL
finite interval bouquet and the genuine continuous surjection.

It also provides two precise, separately usable ways to finish the
homeomorphism proof:

1. Prove `T2Space (terminalTreeCollapsedSpace n hn)` and use the
   compact-to-Hausdorff continuous-bijection theorem;
2. Prove `IsClosedMap (terminalBouquetToCollapsed n hn)` directly.

Neither of these last obligations is silently assumed or asserted.
In particular, compactness by itself DOES NOT imply a continuous
bijection is a homeomorphism.

No `sorry`, `admit`, `axiom`, or `native_decide`.
-/

namespace MobiusTopology

/-- A finite sigma of copies of the real closed interval is compact.
`terminalBouquetIndex` is finite because it is the subtype of a `Finset`. -/
theorem terminalBouquetIntervals_compact
    (n : ℕ) (hn : n ≥ 4) :
    CompactSpace (terminalBouquetIntervals n hn) := by
  change CompactSpace
    (Σ _ : terminalBouquetIndex n hn, Set.Icc (0 : ℝ) 1)
  infer_instance

/-- The true bouquet quotient of the disjoint union of finitely many
compact closed intervals is compact. -/
theorem terminalBouquetSpace_compact
    (n : ℕ) (hn : n ≥ 4) :
    CompactSpace (terminalBouquetSpace n hn) := by
  let : CompactSpace (terminalBouquetIntervals n hn) :=
    terminalBouquetIntervals_compact n hn
  infer_instance

/-- The ACTUAL tree-collapsed graph is also compact. This is an
UNCONDITIONAL consequence of the already verified continuous
surjection from the compact bouquet to the collapsed graph. -/
theorem terminalTreeCollapsedSpace_compact
    (n : ℕ) (hn : n ≥ 4) :
    CompactSpace (terminalTreeCollapsedSpace n hn) := by
  let : CompactSpace (terminalBouquetSpace n hn) :=
    terminalBouquetSpace_compact n hn
  exact Function.Surjective.compactSpace
    (terminalBouquetToCollapsed_continuous n hn)
    (terminalBouquetToCollapsed_bijective n hn).2

/-- If the quotient of the terminal graph is Hausdorff, the already
verified continuous bijection is a homeomorphism. The hypothesis
`hT2` is explicit: it is NOT claimed to be proved in this file. -/
theorem terminalBouquetToCollapsed_isHomeomorph_of_T2
    (n : ℕ) (hn : n ≥ 4)
    (hT2 : T2Space (terminalTreeCollapsedSpace n hn)) :
    IsHomeomorph (terminalBouquetToCollapsed n hn) := by
  let : CompactSpace (terminalBouquetSpace n hn) :=
    terminalBouquetSpace_compact n hn
  let : T2Space (terminalTreeCollapsedSpace n hn) := hT2
  exact (isHomeomorph_iff_continuous_bijective).2
    ⟨terminalBouquetToCollapsed_continuous n hn,
     terminalBouquetToCollapsed_bijective n hn⟩

/-- A bundled Mathlib homeomorphism under the same EXPLICIT Hausdorff
hypothesis. This is a genuine `Homeomorph`, not just a bijection. -/
noncomputable def terminalBouquetHomeomorph_of_T2
    (n : ℕ) (hn : n ≥ 4)
    (hT2 : T2Space (terminalTreeCollapsedSpace n hn)) :
    terminalBouquetSpace n hn ≃ₜ terminalTreeCollapsedSpace n hn := by
  letI : CompactSpace (terminalBouquetSpace n hn) :=
    terminalBouquetSpace_compact n hn
  letI : T2Space (terminalTreeCollapsedSpace n hn) := hT2
  let e : terminalBouquetSpace n hn ≃ terminalTreeCollapsedSpace n hn :=
    Equiv.ofBijective (terminalBouquetToCollapsed n hn)
      (terminalBouquetToCollapsed_bijective n hn)
  have he : Continuous (e : terminalBouquetSpace n hn →
      terminalTreeCollapsedSpace n hn) := by
    change Continuous (terminalBouquetToCollapsed n hn)
    exact terminalBouquetToCollapsed_continuous n hn
  exact he.homeoOfEquivCompactToT2

/-- A second exact route: for our ALREADY continuous bijection,
being a homeomorphism is equivalent to being a closed map. -/
theorem terminalBouquetToCollapsed_homeomorph_iff_closedMap
    (n : ℕ) (hn : n ≥ 4) :
    IsHomeomorph (terminalBouquetToCollapsed n hn) ↔
      IsClosedMap (terminalBouquetToCollapsed n hn) := by
  constructor
  · intro h
    exact h.isClosedMap
  · intro hclosed
    exact (isHomeomorph_iff_continuous_isClosedMap_bijective).2
      ⟨terminalBouquetToCollapsed_continuous n hn,
       hclosed, terminalBouquetToCollapsed_bijective n hn⟩

#check terminalBouquetIntervals_compact
#check terminalBouquetSpace_compact
#check terminalTreeCollapsedSpace_compact
#check terminalBouquetToCollapsed_isHomeomorph_of_T2
#check terminalBouquetHomeomorph_of_T2
#check terminalBouquetToCollapsed_homeomorph_iff_closedMap

#print axioms terminalBouquetIntervals_compact
#print axioms terminalBouquetSpace_compact
#print axioms terminalTreeCollapsedSpace_compact
#print axioms terminalBouquetToCollapsed_isHomeomorph_of_T2
#print axioms terminalBouquetToCollapsed_homeomorph_iff_closedMap

end MobiusTopology
