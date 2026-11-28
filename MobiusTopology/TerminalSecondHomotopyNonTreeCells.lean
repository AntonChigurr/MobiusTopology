import MobiusTopology.TerminalSecondHomotopyClosedCellGluing

/-!
# Stage 6 — Coherent rooted squares and the non-tree-cell interface

The previous files have established two *different* kinds of facts:

* `terminalCoherentTreePrism` is a continuous homotopy on the tree.
* `terminalSecondComposite_nonTreeEdge_path` describes s ∘ q on each
  non-tree edge, and `terminalCoherentIncludedVertexRoute_homotopic`
  identifies coherent tree tracks with the previously chosen routes.

This file first combines these facts to construct an actual
`Path.Homotopy` between the composite's ROOTED edge loop and the loop
formed using the coherent tree tracks.  It is a continuous square
WITH FIXED ROOT ENDPOINTS, not yet the moving-endpoint edge square.

The remaining obligation is isolated in `TerminalSecondNonTreeCellData`:
continuous patches on the actual closed non-tree edge carriers, with
correct time boundaries and agreement with the tree on intersections.
Providing such data then produces a genuine global second homotopy.

IMPORTANT: The structure below is a *hypothesis/data interface*, not
an assertion that the required moving-endpoint squares already exist.
There is deliberately no `noncomputable def` creating this data from
nothing, no proof placeholders, and no new axiom.
-/

namespace MobiusTopology

/-- The actual second-composite path on a non-tree edge is
    homotopic relative to the root to the loop obtained by using
    the SAME coherent vertex tracks as the global tree prism. -/
theorem terminalSecondNonTree_coherentRootedLoop_homotopic
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    (terminalSecondComposite_edgeLoop n hn
      (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
      (coverEdge_spec n hn e).2.1).Homotopic
      (((terminalCoherentIncludedVertexRoute n hn
          (coverEdgeFirst n hn e)).trans
        (terminalNonTreeGeometricEdge n hn e)).trans
        (terminalCoherentIncludedVertexRoute n hn
          (coverEdgeSecond n hn e)).symm) := by
  let a := coverEdgeFirst n hn e
  let b := coverEdgeSecond n hn e
  let p := terminalRootIncludedRoute n hn a
  let q := terminalRootIncludedRoute n hn b
  let p' := terminalCoherentIncludedVertexRoute n hn a
  let q' := terminalCoherentIncludedVertexRoute n hn b
  let edge := terminalNonTreeGeometricEdge n hn e
  have hp : p'.Homotopic p :=
    terminalCoherentIncludedVertexRoute_homotopic n hn a
  have hq : q'.Homotopic q :=
    terminalCoherentIncludedVertexRoute_homotopic n hn b
  rw [terminalSecondComposite_nonTreeEdge_path n hn e]
  change ((p.trans edge).trans q.symm).Homotopic
    ((p'.trans edge).trans q'.symm)
  have hleft : (p.trans edge).Homotopic (p'.trans edge) :=
    Path.Homotopic.hcomp hp.symm (Path.Homotopic.refl edge)
  have hright : q.symm.Homotopic q'.symm :=
    hq.symm.symm₂
  exact Path.Homotopic.hcomp hleft hright

/-- An actual continuous two-parameter homotopy of ROOT-BASED loops,
    relative to the two (fixed) root corners.

    This does NOT yet move the endpoints from the root along the tree
    tracks to the two vertices of the geometric edge. -/
noncomputable def terminalSecondNonTree_coherentRootedSquare
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    (terminalSecondComposite_edgeLoop n hn
      (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
      (coverEdge_spec n hn e).2.1).Homotopy
      (((terminalCoherentIncludedVertexRoute n hn
          (coverEdgeFirst n hn e)).trans
        (terminalNonTreeGeometricEdge n hn e)).trans
        (terminalCoherentIncludedVertexRoute n hn
          (coverEdgeSecond n hn e)).symm) :=
  Classical.choice (terminalSecondNonTree_coherentRootedLoop_homotopic n hn e)

/-- The rooted square keeps its LEFT vertical boundary at the root. -/
theorem terminalSecondNonTree_coherentRootedSquare_left
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn)
    (t : Set.Icc (0 : ℝ) 1) :
    terminalSecondNonTree_coherentRootedSquare n hn e (t, 0) =
      terminalVertex n hn (terminalRoot n hn) := by
  exact (terminalSecondNonTree_coherentRootedSquare n hn e).source t

/-- The rooted square keeps its RIGHT vertical boundary at the root. -/
theorem terminalSecondNonTree_coherentRootedSquare_right
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn)
    (t : Set.Icc (0 : ℝ) 1) :
    terminalSecondNonTree_coherentRootedSquare n hn e (t, 1) =
      terminalVertex n hn (terminalRoot n hn) := by
  exact (terminalSecondNonTree_coherentRootedSquare n hn e).target t

/-!
## Exact remaining non-tree-square obligation

A piece has the FULL closed cell prism as its domain, not the free
parameter square. This makes consistency at all intersections explicit.
In particular, a merely pointwise homotopy of paths is insufficient.
-/

/-- Data still to be constructed geometrically. No inhabitant of this
    structure is asserted here. It records precisely the local
    existence, time-boundary, and overlap obligations. -/
structure TerminalSecondNonTreeCellData
    (n : ℕ) (hn : n ≥ 4) where
  piece : ∀ e : terminalBouquetIndex n hn,
    C({z : (Set.Icc (0 : ℝ) 1) × terminalRealization n hn //
        z ∈ terminalGraphCellPrism n hn (some e)},
      terminalRealization n hn)
  zero : ∀ (e : terminalBouquetIndex n hn)
      (x : terminalRealization n hn)
      (hx : x ∈ terminalGraphCellCarrier n hn (some e)),
      piece e ⟨(0, x), hx⟩ = terminalTreeSecondComposite n hn x
  one : ∀ (e : terminalBouquetIndex n hn)
      (x : terminalRealization n hn)
      (hx : x ∈ terminalGraphCellCarrier n hn (some e)),
      piece e ⟨(1, x), hx⟩ = x
  tree_agree : ∀ (e : terminalBouquetIndex n hn)
      (z : (Set.Icc (0 : ℝ) 1) × terminalRealization n hn)
      (ht : z ∈ terminalGraphCellPrism n hn none)
      (he : z ∈ terminalGraphCellPrism n hn (some e)),
      terminalSecondTreeCellPrism n hn ⟨z, ht⟩ = piece e ⟨z, he⟩
  edge_agree : ∀ (e f : terminalBouquetIndex n hn)
      (z : (Set.Icc (0 : ℝ) 1) × terminalRealization n hn)
      (he : z ∈ terminalGraphCellPrism n hn (some e))
      (hf : z ∈ terminalGraphCellPrism n hn (some f)),
      piece e ⟨z, he⟩ = piece f ⟨z, hf⟩

/-- Insert the proved tree square and the supplied non-tree squares
    into the actual finite closed-cell cover. -/
noncomputable def terminalSecondAllCellPieces
    (n : ℕ) (hn : n ≥ 4)
    (D : TerminalSecondNonTreeCellData n hn) :
    ∀ i : terminalGraphCellIndex n hn,
      C({z : (Set.Icc (0 : ℝ) 1) × terminalRealization n hn //
          z ∈ terminalGraphCellPrism n hn i},
        terminalRealization n hn)
  | none => terminalSecondTreeCellPrism n hn
  | some e => D.piece e

/-- All overlaps agree, by the exact, explicit hypotheses in `D`.
    This theorem does NOT claim these hypotheses were constructed. -/
theorem terminalSecondAllCellPieces_agree
    (n : ℕ) (hn : n ≥ 4)
    (D : TerminalSecondNonTreeCellData n hn) :
    ∀ i j (z : (Set.Icc (0 : ℝ) 1) × terminalRealization n hn)
      (hi : z ∈ terminalGraphCellPrism n hn i)
      (hj : z ∈ terminalGraphCellPrism n hn j),
      terminalSecondAllCellPieces n hn D i ⟨z, hi⟩ =
        terminalSecondAllCellPieces n hn D j ⟨z, hj⟩ := by
  intro i j z hi hj
  cases i with
  | none =>
      cases j with
      | none => rfl
      | some f => exact D.tree_agree f z hi hj
  | some e =>
      cases j with
      | none => exact (D.tree_agree e z hj hi).symm
      | some f => exact D.edge_agree e f z hi hj

/-- At t=0, the assembled map is the real second composite. -/
theorem terminalSecondAllCellPieces_zero
    (n : ℕ) (hn : n ≥ 4)
    (D : TerminalSecondNonTreeCellData n hn) :
    ∀ i (x : terminalRealization n hn)
      (hx : x ∈ terminalGraphCellCarrier n hn i),
      terminalSecondAllCellPieces n hn D i ⟨(0, x), hx⟩ =
        terminalTreeSecondComposite n hn x := by
  intro i x hx
  cases i with
  | none => exact terminalSecondTreeCellPrism_zero n hn x hx
  | some e => exact D.zero e x hx

/-- At t=1, the assembled map is the identity. -/
theorem terminalSecondAllCellPieces_one
    (n : ℕ) (hn : n ≥ 4)
    (D : TerminalSecondNonTreeCellData n hn) :
    ∀ i (x : terminalRealization n hn)
      (hx : x ∈ terminalGraphCellCarrier n hn i),
      terminalSecondAllCellPieces n hn D i ⟨(1, x), hx⟩ = x := by
  intro i x hx
  cases i with
  | none => exact terminalSecondTreeCellPrism_one n hn x hx
  | some e => exact D.one e x hx

/-- Once the missing continuous moving-endpoint edge squares have
    been *actually supplied*, the SECOND global homotopy follows.
    The implication is proven; the premise is explicitly visible. -/
noncomputable def terminalSecondGlobalHomotopy_from_nonTreeCells
    (n : ℕ) (hn : n ≥ 4)
    (D : TerminalSecondNonTreeCellData n hn) :
    (terminalTreeSecondComposite n hn).Homotopy
      (ContinuousMap.id (terminalRealization n hn)) :=
  terminalSecondGlobalHomotopy_of_cellPrisms n hn
    (terminalSecondAllCellPieces n hn D)
    (terminalSecondAllCellPieces_agree n hn D)
    (terminalSecondAllCellPieces_zero n hn D)
    (terminalSecondAllCellPieces_one n hn D)

#check terminalSecondNonTree_coherentRootedLoop_homotopic
#check terminalSecondNonTree_coherentRootedSquare
#check terminalSecondNonTree_coherentRootedSquare_left
#check terminalSecondNonTree_coherentRootedSquare_right
#check TerminalSecondNonTreeCellData
#check terminalSecondAllCellPieces
#check terminalSecondAllCellPieces_agree
#check terminalSecondAllCellPieces_zero
#check terminalSecondAllCellPieces_one
#check terminalSecondGlobalHomotopy_from_nonTreeCells

#print axioms terminalSecondNonTree_coherentRootedLoop_homotopic
#print axioms terminalSecondNonTree_coherentRootedSquare_left
#print axioms terminalSecondGlobalHomotopy_from_nonTreeCells

end MobiusTopology
