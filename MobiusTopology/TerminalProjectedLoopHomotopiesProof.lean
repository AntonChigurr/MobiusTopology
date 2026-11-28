import MobiusTopology.TerminalFirstHomotopyReduction

/-!
# Stage 6 — Local projected edge-loop homotopies

Goal: remove the only explicit hypothesis of
`terminalTreeCollapseFirstHomotopy_of_projectedLoops`.

The previous certified files already show that:
* root-to-endpoint routes lie in the spanning tree;
* those routes become constant paths after quotienting;
* all non-tree edge orientations agree with the bouquet indexing;
* deleting constant root detours is a based path homotopy.

We use the Mathlib path identities `Path.map_trans`, `Path.map_symm`,
`Path.cast_trans`, and the fact that casting endpoints does not change
the underlying function.
-/

namespace MobiusTopology

/-- Pure path identity: after sending the three legs of a rooted
    detour through a continuous function and transporting endpoints
    to a common point, the result is the concatenation of the three
    individually transported paths. -/
private theorem terminal_map_root_edge_root
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r a b : X} {f : X → Y} (hf : Continuous f)
    (p : Path r a) (edge : Path a b) (q : Path r b)
    (base : Y)
    (hr : f r = base) (ha : f a = base) (hb : f b = base) :
    (((p.trans edge).trans q.symm).map hf).cast hr.symm hr.symm =
      (((p.map hf).cast hr.symm ha.symm).trans
        ((edge.map hf).cast ha.symm hb.symm)).trans
        ((q.map hf).cast hr.symm hb.symm).symm := by
  apply Path.ext
  funext t
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply,
    Path.trans_apply, Path.symm_apply]
  split_ifs <;> rfl

/-- In the actual Möbius graph, the projection of a lifted
    root-edge-root loop equals the concatenation of the two
    projected tree routes and the original collapsed edge loop.

    No homotopy or equivalence is assumed in this equality. -/
theorem terminalProjectedLiftedLoop_eq_rootDetours
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    terminalProjectedLiftedLoop n hn e =
      (((terminalCollapsedRootRoute n hn (coverEdgeFirst n hn e)).trans
          (terminalCollapsedLoopFamily n hn e)).trans
          (terminalCollapsedRootRoute n hn
            (coverEdgeSecond n hn e)).symm) := by
  let a := coverEdgeFirst n hn e
  let b := coverEdgeSecond n hn e
  let r := terminalRoot n hn
  let p := terminalRootIncludedRoute n hn a
  let edge := terminalGeometricEdgePath n hn a b
    (coverEdge_spec n hn e).2.1
  let q := terminalRootIncludedRoute n hn b
  let hf := terminalTreeCollapseProjection_continuous n hn
  let base := terminalCollapseBasepoint n hn
  have hr : terminalTreeCollapseProjection n hn
      (terminalVertex n hn r) = base :=
    terminalCollapseProjection_vertex n hn r
  have ha : terminalTreeCollapseProjection n hn
      (terminalVertex n hn a) = base :=
    terminalCollapseProjection_vertex n hn a
  have hb : terminalTreeCollapseProjection n hn
      (terminalVertex n hn b) = base :=
    terminalCollapseProjection_vertex n hn b
  have hprojected :
      terminalProjectedLiftedLoop n hn e =
        (((p.trans edge).trans q.symm).map hf).cast
          hr.symm hr.symm := by
    rfl
  have hleft :
      ((p.map hf).cast hr.symm ha.symm) =
        terminalCollapsedRootRoute n hn a := by
    rfl
  have hmiddle :
      ((edge.map hf).cast ha.symm hb.symm) =
        terminalCollapsedLoopFamily n hn e := by
    apply Path.ext
    funext t
    change terminalTreeCollapseProjection n hn
        (terminalEdgePath n hn a b
          (coverEdge_spec n hn e).2.1 t) =
      terminalCollapsedLoopFamily n hn e t
    exact (terminalCollapsedLoopSource_as_edge n hn e t).symm
  have hright :
      ((q.map hf).cast hr.symm hb.symm) =
        terminalCollapsedRootRoute n hn b := by
    rfl
  rw [hprojected]
  calc
    (((p.trans edge).trans q.symm).map hf).cast hr.symm hr.symm =
        (((p.map hf).cast hr.symm ha.symm).trans
          ((edge.map hf).cast ha.symm hb.symm)).trans
          ((q.map hf).cast hr.symm hb.symm).symm :=
      terminal_map_root_edge_root hf p edge q base hr ha hb
    _ = (((terminalCollapsedRootRoute n hn a).trans
            (terminalCollapsedLoopFamily n hn e)).trans
            (terminalCollapsedRootRoute n hn b).symm) := by
      rw [hleft, hmiddle, hright]

/-- DISCHARGE THE PREVIOUSLY OPEN LOCAL HYPOTHESIS.
    Each projected lifted loop is homotopic REL ENDPOINTS to the
    direct non-tree edge loop in the collapsed-graph quotient. -/
theorem terminalProjectedLoopHomotopies_proved
    (n : ℕ) (hn : n ≥ 4) :
    TerminalProjectedLoopHomotopies n hn := by
  intro e
  rw [terminalProjectedLiftedLoop_eq_rootDetours n hn e]
  exact terminalCollapsedRootDetours_homotopic n hn
    (coverEdgeFirst n hn e) (coverEdgeSecond n hn e) e

/-- FIRST GLOBAL HOMOTOPY, WITH NO LOCAL-GEOMETRY HYPOTHESIS. -/
theorem terminalTreeCollapseFirstHomotopy
    (n : ℕ) (hn : n ≥ 4) :
    TerminalTreeCollapseFirstHomotopyGoal n hn :=
  terminalTreeCollapseFirstHomotopy_of_projectedLoops
    n hn (terminalProjectedLoopHomotopies_proved n hn)

#check terminalProjectedLiftedLoop_eq_rootDetours
#check terminalProjectedLoopHomotopies_proved
#check terminalTreeCollapseFirstHomotopy

#print axioms terminalProjectedLoopHomotopies_proved
#print axioms terminalTreeCollapseFirstHomotopy

end MobiusTopology
