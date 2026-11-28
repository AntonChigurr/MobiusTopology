import MobiusTopology.TerminalSecondHomotopyNonTreeEdgeGeometry
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Stage 6: cancel the rooted detours around each non-tree edge

This module closes a genuine algebraic-topological obligation for the
second global homotopy `s ∘ q ~ id`.

If `p : root ⟶ a`, `edge : a ⟶ b`, `q : root ⟶ b`, then the path
`((p.trans edge).trans q.symm)` is the root-based loop used by `s ∘ q`
on a non-tree edge. The path

    p.symm.trans (((p.trans edge).trans q.symm)) |>.trans q

has endpoints `a,b`, and we prove that it is homotopic REL ENDPOINTS
to `edge`, by actual `Path.Homotopic` trans/assoc/cancellation lemmas.

The proof is then instantiated with the ACTUAL terminal graph paths,
not abstract edge labels. A concrete Mathlib `Path.Homotopy` witnessing
this edge-local cancellation is provided.

CAUTION: A path homotopy between the whiskered edge paths does not yet
construct the moving-endpoints square needed for the global second
homotopy; that is the NEXT technical obligation. This file asserts
neither the square nor the complete `s ∘ q ~ id`.

No `sorry`, `admit`, axioms, or unproved local hypotheses.
-/

namespace MobiusTopology

/-- Cancel a detour along p followed by p⁻¹ on the LEFT,
    even when it is nested in an additional suffix. -/
theorem terminal_rootedDetour_cancel_left
    {X : Type*} [TopologicalSpace X]
    {r a b : X}
    (p : Path r a) (edge : Path a b) (q : Path r b) :
    (p.symm.trans ((p.trans edge).trans q.symm)).Homotopic
      (edge.trans q.symm) := by
  have h₁ :
      (p.symm.trans ((p.trans edge).trans q.symm)).Homotopic
        (p.symm.trans (p.trans (edge.trans q.symm))) :=
    Path.Homotopic.hcomp (Path.Homotopic.refl p.symm)
      (Path.Homotopic.trans_assoc p edge q.symm)
  have h₂ :
      (p.symm.trans (p.trans (edge.trans q.symm))).Homotopic
        ((p.symm.trans p).trans (edge.trans q.symm)) :=
    (Path.Homotopic.trans_assoc p.symm p (edge.trans q.symm)).symm
  have h₃ :
      ((p.symm.trans p).trans (edge.trans q.symm)).Homotopic
        ((Path.refl a).trans (edge.trans q.symm)) :=
    Path.Homotopic.hcomp (Path.Homotopic.symm_trans p)
      (Path.Homotopic.refl (edge.trans q.symm))
  have h₄ :
      ((Path.refl a).trans (edge.trans q.symm)).Homotopic
        (edge.trans q.symm) :=
    Path.Homotopic.refl_trans (edge.trans q.symm)
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- Cancel a q⁻¹ followed by q on the RIGHT of any edge path. -/
theorem terminal_rootedDetour_cancel_right
    {X : Type*} [TopologicalSpace X]
    {r a b : X}
    (edge : Path a b) (q : Path r b) :
    ((edge.trans q.symm).trans q).Homotopic edge := by
  have h₁ :
      ((edge.trans q.symm).trans q).Homotopic
        (edge.trans (q.symm.trans q)) :=
    Path.Homotopic.trans_assoc edge q.symm q
  have h₂ :
      (edge.trans (q.symm.trans q)).Homotopic
        (edge.trans (Path.refl b)) :=
    Path.Homotopic.hcomp (Path.Homotopic.refl edge)
      (Path.Homotopic.symm_trans q)
  have h₃ :
      (edge.trans (Path.refl b)).Homotopic edge :=
    Path.Homotopic.trans_refl edge
  exact h₁.trans (h₂.trans h₃)

/-- THE TWO-SIDED CANCELLATION LEMMA, with no assumptions about X
    beyond the existence of the three given paths. Both endpoints
    are literally fixed throughout the resulting path homotopy. -/
theorem terminal_rootedDetour_cancel_both
    {X : Type*} [TopologicalSpace X]
    {r a b : X}
    (p : Path r a) (edge : Path a b) (q : Path r b) :
    ((p.symm.trans ((p.trans edge).trans q.symm)).trans q).Homotopic
      edge := by
  have hleft := terminal_rootedDetour_cancel_left p edge q
  have hright := terminal_rootedDetour_cancel_right edge q
  exact (Path.Homotopic.hcomp hleft (Path.Homotopic.refl q)).trans
    hright

/-- A *specific, continuously parametrized* relative-endpoint
    path homotopy, obtained from the theorem just proved. -/
noncomputable def terminal_rootedDetour_cancel_both_homotopy
    {X : Type*} [TopologicalSpace X]
    {r a b : X}
    (p : Path r a) (edge : Path a b) (q : Path r b) :
    ((p.symm.trans ((p.trans edge).trans q.symm)).trans q).Homotopy
      edge :=
  Classical.choice (terminal_rootedDetour_cancel_both p edge q)

/-- The path in the actual terminal graph obtained by
    whiskering the SECOND COMPOSITE of e by the root-to-endpoint
    tracks in the reverse / forward direction. -/
noncomputable def terminalSecondNonTreeWhiskeredEdge
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    Path (terminalVertex n hn (coverEdgeFirst n hn e))
      (terminalVertex n hn (coverEdgeSecond n hn e)) :=
  (((terminalRootIncludedRoute n hn (coverEdgeFirst n hn e)).symm.trans
      (terminalSecondComposite_edgeLoop n hn
        (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
        (coverEdge_spec n hn e).2.1)).trans
      (terminalRootIncludedRoute n hn (coverEdgeSecond n hn e)))

/-- In our *specific* graph, that whiskered path is homotopic rel
    endpoints to the ORIGINAL non-tree geometric edge itself. -/
theorem terminalSecondNonTreeWhiskeredEdge_homotopic
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    (terminalSecondNonTreeWhiskeredEdge n hn e).Homotopic
      (terminalNonTreeGeometricEdge n hn e) := by
  rw [terminalSecondNonTreeWhiskeredEdge,
      terminalSecondComposite_nonTreeEdge_path n hn e]
  change
    (((terminalRootIncludedRoute n hn (coverEdgeFirst n hn e)).symm.trans
        (((terminalRootIncludedRoute n hn (coverEdgeFirst n hn e)).trans
            (terminalNonTreeGeometricEdge n hn e)).trans
          (terminalRootIncludedRoute n hn (coverEdgeSecond n hn e)).symm)).trans
      (terminalRootIncludedRoute n hn (coverEdgeSecond n hn e))).Homotopic
        (terminalNonTreeGeometricEdge n hn e)
  exact terminal_rootedDetour_cancel_both
    (terminalRootIncludedRoute n hn (coverEdgeFirst n hn e))
    (terminalNonTreeGeometricEdge n hn e)
    (terminalRootIncludedRoute n hn (coverEdgeSecond n hn e))

/-- The actual continuously parametrized path homotopy REL ENDPOINTS
    for each non-tree geometric edge. In particular it is not merely
    an equality in an abstract fundamental group. -/
noncomputable def terminalSecondNonTreeWhiskeredEdge_homotopy
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    (terminalSecondNonTreeWhiskeredEdge n hn e).Homotopy
      (terminalNonTreeGeometricEdge n hn e) :=
  Classical.choice (terminalSecondNonTreeWhiskeredEdge_homotopic n hn e)

/-- The LOCAL boundary calculation is unconditional for EVERY
    non-tree edge of the current finite Möbius graph. -/
theorem terminalSecondNonTreeWhiskeredEdge_all
    (n : ℕ) (hn : n ≥ 4) :
    ∀ e : terminalBouquetIndex n hn,
      (terminalSecondNonTreeWhiskeredEdge n hn e).Homotopic
        (terminalNonTreeGeometricEdge n hn e) := by
  intro e
  exact terminalSecondNonTreeWhiskeredEdge_homotopic n hn e

#check terminal_rootedDetour_cancel_left
#check terminal_rootedDetour_cancel_right
#check terminal_rootedDetour_cancel_both
#check terminal_rootedDetour_cancel_both_homotopy
#check terminalSecondNonTreeWhiskeredEdge
#check terminalSecondNonTreeWhiskeredEdge_homotopic
#check terminalSecondNonTreeWhiskeredEdge_homotopy
#check terminalSecondNonTreeWhiskeredEdge_all

#print axioms terminal_rootedDetour_cancel_both
#print axioms terminalSecondNonTreeWhiskeredEdge_homotopic
#print axioms terminalSecondNonTreeWhiskeredEdge_all

end MobiusTopology
