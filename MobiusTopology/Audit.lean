import MobiusTopology.MobiusGraph

/-! Audit the axiom footprint of selected theorems.
Run: lake env lean MobiusTopology/Audit.lean
Expected permitted foundations may include propext, Classical.choice, Quot.sound.
No `sorryAx` or project-defined axiom should appear.
-/

#print axioms MobiusTopology.adjacent_irrefl
#print axioms MobiusTopology.cutComplex_max_face_card
#print axioms MobiusTopology.dualFace_iff_no_disconnected_triple
#print axioms MobiusTopology.dual_four_face_iff_cycle_pattern
#print axioms MobiusTopology.dual_face_card_le_four
#print axioms MobiusTopology.Dn_not_pure_witness
#print axioms MobiusTopology.maximal_pair_iff_separated
#print axioms MobiusTopology.maximal_triple_iff_path
#print axioms MobiusTopology.singleton_not_maximal
#print axioms MobiusTopology.empty_not_maximal
