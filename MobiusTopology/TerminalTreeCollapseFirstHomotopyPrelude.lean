import MobiusTopology.TerminalTreeCollapseInverseCandidate
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Stage 6 — Collapsed tree routes and the first homotopy

The proposed inverse `terminalTreeCollapseInverseCandidate` was defined
using a root-to-edge-endpoint tree route, followed by the non-tree edge,
followed by a return tree route.

This module proves that all root routes become CONSTANT PATHS after
projection to the quotient, and that adding constant paths on both
sides of a based edge loop does not change its based path-homotopy
class.  It also verifies the inverse candidate at the basepoint.

This is a genuine local ingredient for the homotopy q ∘ s ~ id.

The full homotopy of maps on the ENTIRE quotient is not asserted here.
It still requires identifying the projected lifted edge loops with
these local detours, constructing compatible homotopies on all
intervals, and descending the joint homotopy through the bouquet
quotient.  These are real, separate continuity obligations.

No proof placeholders or new axioms.
-/

namespace MobiusTopology

/-- The image of a root-to-vertex route in the original graph is
constant, pointwise, when the spanning tree is collapsed. -/
theorem terminalRootIncludedRoute_collapses
    (n : ℕ) (hn : n ≥ 4)
    (a : Vertex n) (t : Set.Icc (0 : ℝ) 1) :
    terminalTreeCollapseProjection n hn
      (terminalRootIncludedRoute n hn a t) =
        terminalCollapseBasepoint n hn := by
  simpa only [terminalRootIncludedRoute, Path.cast_coe,
    Path.map_coe, Function.comp_apply] using
    terminalRootInternalRoute_collapses n hn a t

/-- The root-to-vertex route, regarded as a based loop
after collapsing the tree.  The endpoint casts are justified by
the previously verified fact that all vertices collapse to one point. -/
noncomputable def terminalCollapsedRootRoute
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    Path (terminalCollapseBasepoint n hn)
      (terminalCollapseBasepoint n hn) := by
  let p := (terminalRootIncludedRoute n hn a).map
    (terminalTreeCollapseProjection_continuous n hn)
  exact p.cast
    (terminalCollapseProjection_vertex n hn (terminalRoot n hn)).symm
    (terminalCollapseProjection_vertex n hn a).symm

/-- The collapsed root route is literally the constant path,
not merely homotopic to it. -/
theorem terminalCollapsedRootRoute_eq_refl
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    terminalCollapsedRootRoute n hn a =
      Path.refl (terminalCollapseBasepoint n hn) := by
  apply Path.ext
  funext t
  change terminalTreeCollapseProjection n hn
    (terminalRootIncludedRoute n hn a t) =
      terminalCollapseBasepoint n hn
  exact terminalRootIncludedRoute_collapses n hn a t

/-- General, fully based path-homotopy fact.  Inserting constant
excursions on both sides of a loop does not affect its homotopy class.
This uses two actual path-homotopies from Mathlib. -/
theorem terminalReflTransRefl_homotopic
    {X : Type*} [TopologicalSpace X]
    {x : X} (p : Path x x) :
    (((Path.refl x).trans p).trans (Path.refl x)).Homotopic p := by
  exact
    (Path.Homotopic.trans_refl ((Path.refl x).trans p)).trans
      (Path.Homotopic.refl_trans p)

/-- Apply the previous fact to the REAL collapsed root routes and
the existing non-tree-edge loop in our quotient space. -/
theorem terminalCollapsedRootDetours_homotopic
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (e : terminalBouquetIndex n hn) :
    (((terminalCollapsedRootRoute n hn a).trans
        (terminalCollapsedLoopFamily n hn e)).trans
        (terminalCollapsedRootRoute n hn b).symm).Homotopic
      (terminalCollapsedLoopFamily n hn e) := by
  rw [terminalCollapsedRootRoute_eq_refl n hn a,
      terminalCollapsedRootRoute_eq_refl n hn b]
  simpa only [Path.refl_symm] using
    (terminalReflTransRefl_homotopic
      (terminalCollapsedLoopFamily n hn e))

/-- Choose an actual non-tree edge.  The existence proof was already
checked when the global coverage of the quotient was established. -/
noncomputable def terminalBouquetReferenceEdge
    (n : ℕ) (hn : n ≥ 4) :
    terminalBouquetIndex n hn := by
  let e := Classical.choose (terminal_nonTreeEdges_nonempty n hn)
  exact ⟨e, Classical.choose_spec (terminal_nonTreeEdges_nonempty n hn)⟩

/-- The common endpoint of this particular non-tree interval gives
an explicit basepoint in the bouquet model. -/
noncomputable def terminalBouquetReferenceBasepoint
    (n : ℕ) (hn : n ≥ 4) :
    terminalBouquetSpace n hn :=
  terminalBouquetIntervalMap n hn
    (terminalBouquetReferenceEdge n hn) ⟨0, by norm_num⟩

/-- The verified bouquet homeomorphism sends the chosen endpoint
to the actual collapsed-tree basepoint. -/
theorem terminalBouquetReferenceBasepoint_image
    (n : ℕ) (hn : n ≥ 4) :
    (terminalBouquetHomeomorph n hn)
      (terminalBouquetReferenceBasepoint n hn) =
        terminalCollapseBasepoint n hn := by
  change terminalBouquetToCollapsed n hn
      (terminalBouquetProjection n hn
        ⟨terminalBouquetReferenceEdge n hn,
          (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)⟩) =
      terminalCollapseBasepoint n hn
  exact terminalBouquetToCollapsed_endpoint n hn
    ⟨terminalBouquetReferenceEdge n hn,
      (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)⟩
    (Or.inl rfl)

/-- The proposed inverse takes the collapsed-tree point to the
actual root vertex of the original geometric graph. -/
theorem terminalTreeCollapseInverseCandidate_basepoint
    (n : ℕ) (hn : n ≥ 4) :
    terminalTreeCollapseInverseCandidate n hn
      (terminalCollapseBasepoint n hn) =
        terminalVertex n hn (terminalRoot n hn) := by
  have hhome :
      (terminalBouquetHomeomorph n hn).symm
          (terminalCollapseBasepoint n hn) =
        terminalBouquetReferenceBasepoint n hn := by
    rw [← terminalBouquetReferenceBasepoint_image n hn]
    exact (terminalBouquetHomeomorph n hn).symm_apply_apply _
  change terminalLiftedBouquetToGraph n hn
      ((terminalBouquetHomeomorph n hn).symm
        (terminalCollapseBasepoint n hn)) =
      terminalVertex n hn (terminalRoot n hn)
  rw [hhome]
  change terminalLiftedBouquetSource n hn
      ⟨terminalBouquetReferenceEdge n hn,
        (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)⟩ =
      terminalVertex n hn (terminalRoot n hn)
  exact terminalLiftedBouquetSource_endpoint n hn _
    (Or.inl rfl)

/-- The composite q ∘ s fixes the actual basepoint exactly. -/
theorem terminalTreeCollapse_comp_candidate_basepoint
    (n : ℕ) (hn : n ≥ 4) :
    terminalTreeCollapseProjection n hn
      (terminalTreeCollapseInverseCandidate n hn
        (terminalCollapseBasepoint n hn)) =
      terminalCollapseBasepoint n hn := by
  rw [terminalTreeCollapseInverseCandidate_basepoint n hn]
  exact terminalCollapseProjection_vertex n hn (terminalRoot n hn)

/-- The quotient projection, bundled as an honest continuous map. -/
noncomputable def terminalTreeCollapseProjectionContinuousMap
    (n : ℕ) (hn : n ≥ 4) :
    C(terminalRealization n hn, terminalTreeCollapsedSpace n hn) :=
  ⟨terminalTreeCollapseProjection n hn,
    terminalTreeCollapseProjection_continuous n hn⟩

/-- The specific continuous composite whose homotopy to the
identity must still be constructed. -/
noncomputable def terminalTreeCollapseComposite
    (n : ℕ) (hn : n ≥ 4) :
    C(terminalTreeCollapsedSpace n hn,
      terminalTreeCollapsedSpace n hn) :=
  (terminalTreeCollapseProjectionContinuousMap n hn).comp
    (terminalTreeCollapseInverseCandidate n hn)

/-- The exact global proposition required for the first half of
the homotopy equivalence.  Declaring a Prop is NOT a proof of it. -/
def TerminalTreeCollapseFirstHomotopyGoal
    (n : ℕ) (hn : n ≥ 4) : Prop :=
  (terminalTreeCollapseComposite n hn).Homotopic
    (ContinuousMap.id (terminalTreeCollapsedSpace n hn))

/-- The genuine composite fixes the collapsed-tree point. -/
theorem terminalTreeCollapseComposite_basepoint
    (n : ℕ) (hn : n ≥ 4) :
    terminalTreeCollapseComposite n hn (terminalCollapseBasepoint n hn) =
      terminalCollapseBasepoint n hn := by
  exact terminalTreeCollapse_comp_candidate_basepoint n hn

#check terminalRootIncludedRoute_collapses
#check terminalCollapsedRootRoute_eq_refl
#check terminalReflTransRefl_homotopic
#check terminalCollapsedRootDetours_homotopic
#check terminalTreeCollapseInverseCandidate_basepoint
#check terminalTreeCollapse_comp_candidate_basepoint
#check TerminalTreeCollapseFirstHomotopyGoal
#check terminalTreeCollapseComposite_basepoint

#print axioms terminalCollapsedRootRoute_eq_refl
#print axioms terminalCollapsedRootDetours_homotopic
#print axioms terminalTreeCollapseInverseCandidate_basepoint

end MobiusTopology
