import MobiusTopology.TerminalTreePaths

/-!
# Read-only audit of key declarations

Place this file in `MobiusTopology/ProofAuditSnapshot.lean`.
Run: `lake env lean MobiusTopology/ProofAuditSnapshot.lean`

This does not prove the final wedge-of-spheres theorem; it inspects
axiom dependencies and explicit statements of the current milestones.
No new axioms or sorry are introduced.
-/

namespace MobiusTopology

#check IsCutFace
#check IsDualFace
#check mobiusCutComplex
#check mobiusDualComplex
#check IsElementaryCollapsePair
#check cutComplex_max_face_card
#check dual_face_card_le_four
#check fifthStage_dual_to_graph_chain
#check fifthStage_complete
#check edgeTriangleStrongDeformation
#check triangleTetraStrongDeformation
#check fifthStage_chain_certified
#check fifthStage_dual_to_graph_topological_chain
#check StrongDeformationCertificate.toHomotopyEquiv
#check fifthStage_dual_graph_realization_homotopyEquiv
#check fifthStage_final_graph_connected
#check fifthStageNonTreeEdges_card_int
#check terminalTreeReachable_hasGeometricPath
#check terminalRootedLoopOfNonTreeEdge

#print axioms cutComplex_max_face_card
#print axioms dual_face_card_le_four
#print axioms fifthStage_dual_to_graph_chain
#print axioms fifthStage_complete
#print axioms edgeTriangleStrongDeformation
#print axioms triangleTetraStrongDeformation
#print axioms fifthStage_chain_certified
#print axioms fifthStage_dual_to_graph_topological_chain
#print axioms fifthStage_dual_graph_realization_homotopyEquiv
#print axioms fifthStage_final_graph_connected
#print axioms fifthStageNonTreeEdges_card_int
#print axioms terminalTreeReachable_hasGeometricPath
#print axioms terminalRootedLoopOfNonTreeEdge

end MobiusTopology
