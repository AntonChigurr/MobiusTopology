import MobiusTopology.SequentialCollapses

/-!
# Sequential collapse axioms audit

This file reports the axioms used by the sequential collapse proofs.
-/

-- Definitional infrastructure and collapse chain
#print axioms MobiusTopology.stage_one_step_collapse
#print axioms MobiusTopology.stage_collapse_chain
#print axioms MobiusTopology.final_stage_no_four
#print axioms MobiusTopology.final_stage_card_le_three

-- Triangle partition and proof of its cardinality relation
#print axioms MobiusTopology.dualTriangles_eq_surviving_union_canonical
#print axioms MobiusTopology.dualTriangles_card_eq_surviving_add

-- Graph-theoretic characterization and center uniqueness
#print axioms MobiusTopology.mobius_no_three_cycles
#print axioms MobiusTopology.dual_three_exactly_two_edges
#print axioms MobiusTopology.dual_three_unique_center

-- Regularity and finite counting
#print axioms MobiusTopology.mobiusNeighbors_card_three
#print axioms MobiusTopology.mobiusNeighborPairs_card_three
#print axioms MobiusTopology.mobiusCenteredTriples_card_three
#print axioms MobiusTopology.mem_allMobiusCenteredTriples_iff
#print axioms MobiusTopology.mobiusCenteredTriple_card_three
