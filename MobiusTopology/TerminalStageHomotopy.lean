import MobiusTopology.TerminalSecondHomotopyNonTreeCells
import Mathlib.Topology.Homotopy.Equiv

/-!
# Stage 6 — fast final assembly, with the genuine obstruction visible

This is the short **finishing** route, not a claim that the quotient
homotopy equivalence has already been proved.

The first composite `q ∘ s ~ id` is unconditional in the earlier files.
Consequently, just ONE additional, genuine hypothesis is needed for
`q` to be a homotopy equivalence: `s ∘ q ~ id`.

We package this precisely, and transport it along the already proved
homeomorphism between the collapsed graph and its bouquet.

A second constructor accepts the genuine non-tree-cell patches. Neither
constructor silently creates these patches, assumes HEP, or installs axioms.

-/

namespace MobiusTopology

/-- The quotient projection is a homotopy equivalence as soon as the
    *actual* second global homotopy has been established. The first
    homotopy is already a theorem, not another parameter. -/
noncomputable def terminalStage6_quotientHomotopyEquiv_of_second
    (n : ℕ) (hn : n ≥ 4)
    (hSecond : TerminalTreeSecondHomotopyGoal n hn) :
    ContinuousMap.HomotopyEquiv
      (terminalRealization n hn) (terminalTreeCollapsedSpace n hn) := by
  refine {
    toFun := terminalTreeCollapseProjectionContinuousMap n hn
    invFun := terminalTreeCollapseInverseCandidate n hn
    left_inv := ?_
    right_inv := ?_
  }
  · exact hSecond
  · exact terminalTreeCollapseFirstHomotopy n hn

/-- Compose the quotient equivalence with the *inverse* of the
    previously established bouquet -> collapsed-space homeomorphism.
    The result is an equivalence with the actual finite bouquet. -/
noncomputable def terminalStage6_bouquetHomotopyEquiv_of_second
    (n : ℕ) (hn : n ≥ 4)
    (hSecond : TerminalTreeSecondHomotopyGoal n hn) :
    ContinuousMap.HomotopyEquiv
      (terminalRealization n hn) (terminalBouquetSpace n hn) :=
  (terminalStage6_quotientHomotopyEquiv_of_second n hn hSecond).trans
    ((terminalBouquetHomeomorph n hn).symm.toHomotopyEquiv)

/-- A genuine continuous second homotopy supplies the exact single
    proof premise for the short assembly. -/
theorem terminalStage6_second_of_homotopy
    (n : ℕ) (hn : n ≥ 4)
    (H : (terminalTreeSecondComposite n hn).Homotopy
      (ContinuousMap.id (terminalRealization n hn))) :
    TerminalTreeSecondHomotopyGoal n hn :=
  ⟨H⟩

/-- Immediate route from the already defined CLOSED-cell data.
    This is conditional on `D`, which is *not* constructed by this file. -/
noncomputable def terminalStage6_bouquetHomotopyEquiv_of_cells
    (n : ℕ) (hn : n ≥ 4)
    (D : TerminalSecondNonTreeCellData n hn) :
    ContinuousMap.HomotopyEquiv
      (terminalRealization n hn) (terminalBouquetSpace n hn) :=
  terminalStage6_bouquetHomotopyEquiv_of_second n hn
    (terminalStage6_second_of_homotopy n hn
      (terminalSecondGlobalHomotopy_from_nonTreeCells n hn D))

/-! The missing unconditional theorem is exactly
    `TerminalTreeSecondHomotopyGoal n hn`. This file does not claim it. -/

#check terminalStage6_quotientHomotopyEquiv_of_second
#check terminalStage6_bouquetHomotopyEquiv_of_second
#check terminalStage6_second_of_homotopy
#check terminalStage6_bouquetHomotopyEquiv_of_cells
#check TerminalTreeSecondHomotopyGoal

#print axioms terminalStage6_quotientHomotopyEquiv_of_second
#print axioms terminalStage6_bouquetHomotopyEquiv_of_second
#print axioms terminalStage6_bouquetHomotopyEquiv_of_cells

end MobiusTopology
