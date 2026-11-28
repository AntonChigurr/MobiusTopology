import MobiusTopology.TerminalStage7B3Final

open MobiusTopology

/-!
Audit for the compiled B3 module.
Check that #print axioms outputs contain no `sorryAx` and no unexpected
project-specific axioms. `propext`, `Classical.choice`, `Quot.sound`
(and their naming variants) are Lean's standard logical axioms.

Run from the Lake project root:
  lake env lean B3_AxiomAudit.lean
Or open this file inside VS Code with the Lean extension.
-/

#check terminalStage7B3_graphCohomology_proved
#check terminalStage7B3_final_topCutHomologyIso
#check terminalStage7B3_final_cutHomology_vanishing

#print axioms terminalStage7B3_graphCohomology_proved
#print axioms terminalStage7B3_B1_topHomologyIso
#print axioms terminalStage7B3_B1_homology_vanishing
#print axioms terminalStage7B3_final_topCutHomologyIso
#print axioms terminalStage7B3_final_cutHomology_vanishing

-- A concrete non-vacuity smoke test for the allowed value n = 4.
example : terminalStage7B3_DualCohomologyComputation 4 (by decide) :=
  terminalStage7B3_graphCohomology_proved 4 (by decide)
