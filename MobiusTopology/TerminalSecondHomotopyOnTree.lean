import MobiusTopology.TerminalProjectedLoopHomotopiesProof
import Mathlib.Topology.Homotopy.Contractible

/-!
# Stage 6 — Second composite: the spanning-tree restriction

The first global homotopy q ∘ s ~ id was proved in
`TerminalProjectedLoopHomotopiesProof`.

This module addresses the second composite s ∘ q, on the ACTUAL
geometric spanning tree:

* q is constant on the entire tree, not just on its vertices;
* s maps the collapsed-tree point back to the chosen root;
* the second composite is therefore constant at the root on the tree;
* contractibility of the already-certified tree implies a genuine
  homotopy between this restriction and the original tree inclusion.

We also derive s ∘ q ∘ s ~ s on the image of the candidate inverse.

This does NOT construct s ∘ q ~ id on all of |G|.  To reach that,
the tree homotopy must be extended over each non-tree 1-cell and
the resulting maps must be glued continuously on the entire graph.
Neither extension nor gluing is silently assumed below.

No sorry, admit, or new axioms.
-/

namespace MobiusTopology

/-- Bundle the already-checked inclusion of the spanning tree as
    an actual continuous map. -/
noncomputable def terminalTreeInclusionContinuousMap
    (n : ℕ) (hn : n ≥ 4) :
    C(terminalTreeRealization n hn, terminalRealization n hn) :=
  ⟨terminalTreeInclusion n hn, terminalTreeInclusion_continuous n hn⟩

/-- The second composite s ∘ q, as a genuine continuous map of
    the terminal graph to itself. -/
noncomputable def terminalTreeSecondComposite
    (n : ℕ) (hn : n ≥ 4) :
    C(terminalRealization n hn, terminalRealization n hn) :=
  (terminalTreeCollapseInverseCandidate n hn).comp
    (terminalTreeCollapseProjectionContinuousMap n hn)

/-- q is constant on the tree, so s ∘ q is equal to the chosen
    root at EVERY geometric tree point. -/
theorem terminalTreeSecondComposite_on_tree
    (n : ℕ) (hn : n ≥ 4)
    (x : terminalTreeRealization n hn) :
    terminalTreeSecondComposite n hn
      (terminalTreeInclusion n hn x) =
      terminalVertex n hn (terminalRoot n hn) := by
  change terminalTreeCollapseInverseCandidate n hn
    (terminalTreeCollapseProjection n hn
      (terminalTreeInclusion n hn x)) =
      terminalVertex n hn (terminalRoot n hn)
  rw [terminalCollapseProjection_inclusion_constant n hn x]
  exact terminalTreeCollapseInverseCandidate_basepoint n hn

/-- Contractibility of the actual geometric tree provides a
    homotopy from its identity map to the CONSTANT map at the
    prescribed root, not merely at an arbitrary unknown point. -/
theorem terminalTree_id_homotopic_const_root
    (n : ℕ) (hn : n ≥ 4) :
    (ContinuousMap.id (terminalTreeRealization n hn)).Homotopic
      (ContinuousMap.const (terminalTreeRealization n hn)
        (terminalTreeVertex n hn (terminalRoot n hn))) := by
  let : ContractibleSpace (terminalTreeRealization n hn) :=
    terminalTree_contractible n hn
  let : Nonempty (terminalTreeRealization n hn) :=
    ⟨terminalTreeVertex n hn (terminalRoot n hn)⟩
  obtain ⟨c, hc⟩ :=
    id_nullhomotopic (terminalTreeRealization n hn)
  have hjoin : Joined c
      (terminalTreeVertex n hn (terminalRoot n hn)) :=
    PathConnectedSpace.joined _ _
  have hconst :
      (ContinuousMap.const (terminalTreeRealization n hn) c).Homotopic
        (ContinuousMap.const (terminalTreeRealization n hn)
          (terminalTreeVertex n hn (terminalRoot n hn))) :=
    (ContinuousMap.homotopic_const_iff).2 hjoin
  exact hc.trans hconst

/-- Full second homotopy is already correct when restricted to the
    subspace of the original spanning tree. The target map is
    the actual graph inclusion, not just a map to Unit. -/
theorem terminalTreeSecondComposite_restrict_homotopic_inclusion
    (n : ℕ) (hn : n ≥ 4) :
    ((terminalTreeSecondComposite n hn).comp
      (terminalTreeInclusionContinuousMap n hn)).Homotopic
      (terminalTreeInclusionContinuousMap n hn) := by
  let X := terminalTreeRealization n hn
  let incl := terminalTreeInclusionContinuousMap n hn
  let c := terminalTreeVertex n hn (terminalRoot n hn)
  let rootConst : C(X, X) := ContinuousMap.const X c
  have hTree : rootConst.Homotopic (ContinuousMap.id X) :=
    (terminalTree_id_homotopic_const_root n hn).symm
  have hIncl : incl.Homotopic incl :=
    ContinuousMap.Homotopic.refl incl
  have hComp :
      (incl.comp rootConst).Homotopic
        (incl.comp (ContinuousMap.id X)) :=
    hIncl.comp hTree
  have hStart :
      incl.comp rootConst =
        (terminalTreeSecondComposite n hn).comp incl := by
    apply ContinuousMap.ext
    intro x
    change terminalTreeInclusion n hn
        (terminalTreeVertex n hn (terminalRoot n hn)) =
      terminalTreeSecondComposite n hn
        (terminalTreeInclusion n hn x)
    calc
      terminalTreeInclusion n hn
          (terminalTreeVertex n hn (terminalRoot n hn)) =
          terminalVertex n hn (terminalRoot n hn) :=
        terminalTreeInclusion_vertex n hn (terminalRoot n hn)
      _ = terminalTreeSecondComposite n hn
          (terminalTreeInclusion n hn x) :=
        (terminalTreeSecondComposite_on_tree n hn x).symm
  have hFinish :
      incl.comp (ContinuousMap.id X) = incl := by
    ext x
    rfl
  obtain ⟨H⟩ := hComp
  exact ⟨H.cast hStart hFinish⟩

/-- Consequence of the FIRST global homotopy: on the image of s,
    the second composite is already homotopic to the identity.
    The domain here is Q, not all of G; this distinction matters. -/
theorem terminalTreeSecondComposite_on_inverse_image
    (n : ℕ) (hn : n ≥ 4) :
    ((terminalTreeSecondComposite n hn).comp
      (terminalTreeCollapseInverseCandidate n hn)).Homotopic
      (terminalTreeCollapseInverseCandidate n hn) := by
  let s := terminalTreeCollapseInverseCandidate n hn
  have hFirst :
      ((terminalTreeCollapseProjectionContinuousMap n hn).comp s).Homotopic
        (ContinuousMap.id (terminalTreeCollapsedSpace n hn)) :=
    terminalTreeCollapseFirstHomotopy n hn
  have h :
      (s.comp ((terminalTreeCollapseProjectionContinuousMap n hn).comp s)).Homotopic
        (s.comp (ContinuousMap.id (terminalTreeCollapsedSpace n hn))) :=
    (ContinuousMap.Homotopic.refl s).comp hFirst
  have hStart :
      s.comp ((terminalTreeCollapseProjectionContinuousMap n hn).comp s) =
        (terminalTreeSecondComposite n hn).comp s := by
    ext x
    rfl
  have hFinish :
      s.comp (ContinuousMap.id (terminalTreeCollapsedSpace n hn)) = s := by
    ext x
    rfl
  obtain ⟨H⟩ := h
  exact ⟨H.cast hStart hFinish⟩

/-- The sole global second-composite proof obligation is kept
    explicit so that a successful build of this module cannot be
    mistaken for completion of stage 6. -/
def TerminalTreeSecondHomotopyGoal
    (n : ℕ) (hn : n ≥ 4) : Prop :=
  (terminalTreeSecondComposite n hn).Homotopic
    (ContinuousMap.id (terminalRealization n hn))

#check terminalTreeSecondComposite_on_tree
#check terminalTree_id_homotopic_const_root
#check terminalTreeSecondComposite_restrict_homotopic_inclusion
#check terminalTreeSecondComposite_on_inverse_image
#check TerminalTreeSecondHomotopyGoal

#print axioms terminalTree_id_homotopic_const_root
#print axioms terminalTreeSecondComposite_restrict_homotopic_inclusion
#print axioms terminalTreeSecondComposite_on_inverse_image

end MobiusTopology
