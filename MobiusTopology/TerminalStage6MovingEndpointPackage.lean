import MobiusTopology.TerminalStageHomotopy
import Mathlib.Topology.Subpath
import Mathlib.Tactic.FunProp

/-!
# Stage 6 — universal moving-endpoint square (constructive package)

The central new construction is independent of the terminal graph.
Given paths p : r → a, q : r → b and a loop m : r → r, we construct
an ACTUAL continuous map I × I → X which, at time t, traverses

       p[t → 0]  ++  m  ++  q[0 → t].

At time 0 it is the framed loop refl ++ m ++ refl.
At time 1 it is p⁻¹ ++ m ++ q.
At the left and right boundaries it is exactly p(t), q(t).

The implementation uses the continuous-family theorems for subpaths
and concatenation from Mathlib.  This is the useful geometric ingredient
missing from a purely path-homotopy argument.

The subsequent universal construction appends:
  (i) a fixed-endpoint framing homotopy;
  (ii) the moving-whisker square;
  (iii) an already established rel-endpoint homotopy from the
       whiskered loop to the intended edge.

This file constructs free-parameter edge squares.  Turning them into
continuous maps on closed edge CARRIERS, and matching their time
parameter to ONE reparametrized spanning-tree contraction, is the
remaining globalization step.  This file does not assert that the
second global homotopy has been established.

No additional logical principles or incomplete proofs are
introduced in the constructions below.
-/

namespace MobiusTopology

private abbrev UnitI := Set.Icc (0 : ℝ) 1

section MovingWhiskers

variable {X : Type*} [TopologicalSpace X]
variable {r a b : X}

/-- The backwards-traversed initial segment of `p`: starts at p(t)
    and ends at the basepoint r. -/
private noncomputable def movingLeft
    (p : Path r a) (t : UnitI) : Path (p t) r :=
  (p.subpath t 0).cast rfl p.source.symm

/-- The forward-traversed initial segment of `q`: starts at r and
    ends at q(t). -/
private noncomputable def movingRight
    (q : Path r b) (t : UnitI) : Path r (q t) :=
  (q.subpath 0 t).cast q.source.symm rfl

/-- The left family is *jointly* continuous in the path parameter and
    the moving endpoint parameter. The endpoint cast does not modify
    any point of the path. -/
private theorem movingLeft_continuous_family
    (p : Path r a) :
    Continuous (fun z : UnitI × UnitI => movingLeft p z.1 z.2) := by
  have hc : Continuous
      (fun z : UnitI × UnitI => (z.1, ((0 : UnitI), z.2))) := by
    fun_prop
  have h : Continuous (fun z : UnitI × UnitI => (p.subpath z.1 0) z.2) :=
    (Path.subpath_continuous_family p).comp hc
  rw [show (fun z : UnitI × UnitI => movingLeft p z.1 z.2)
      = fun z : UnitI × UnitI => (p.subpath z.1 0) z.2 by
    funext z
    simp [movingLeft, Path.cast_coe]]
  exact h

/-- The right family is also jointly continuous. -/
private theorem movingRight_continuous_family
    (q : Path r b) :
    Continuous (fun z : UnitI × UnitI => movingRight q z.1 z.2) := by
  have hc : Continuous
      (fun z : UnitI × UnitI => ((0 : UnitI), (z.1, z.2))) := by
    fun_prop
  have h : Continuous (fun z : UnitI × UnitI => (q.subpath 0 z.1) z.2) :=
    (Path.subpath_continuous_family q).comp hc
  rw [show (fun z : UnitI × UnitI => movingRight q z.1 z.2)
      = fun z : UnitI × UnitI => (q.subpath 0 z.1) z.2 by
    funext z
    simp [movingRight, Path.cast_coe]]
  exact h

/-- Actual continuous *square* which moves both endpoints along p and q,
    keeping the middle loop unchanged. -/
noncomputable def terminalUniversalMovingWhiskers
    (p : Path r a) (m : Path r r) (q : Path r b) :
    C(UnitI × UnitI, X) := by
  let left : (t : UnitI) → Path (p t) r := movingLeft p
  let right : (t : UnitI) → Path r (q t) := movingRight q
  have hl : Continuous (fun z : UnitI × UnitI => left z.1 z.2) :=
    movingLeft_continuous_family p
  have hm : Continuous (fun z : UnitI × UnitI => m z.2) :=
    m.continuous.comp continuous_snd
  have hfirst : Continuous
      (fun z : UnitI × UnitI => ((left z.1).trans m) z.2) :=
    Path.trans_continuous_family left hl (fun _ => m) hm
  have hr : Continuous (fun z : UnitI × UnitI => right z.1 z.2) :=
    movingRight_continuous_family q
  have hwhole : Continuous
      (fun z : UnitI × UnitI => (((left z.1).trans m).trans (right z.1)) z.2) :=
    Path.trans_continuous_family
      (fun t => (left t).trans m) hfirst right hr
  exact ⟨fun z => (((left z.1).trans m).trans (right z.1)) z.2, hwhole⟩

/-- Left vertical side of the square: precisely p(t). -/
theorem terminalUniversalMovingWhiskers_left
    (p : Path r a) (m : Path r r) (q : Path r b)
    (t : UnitI) :
    terminalUniversalMovingWhiskers p m q (t, 0) = p t := by
  change (((movingLeft p t).trans m).trans (movingRight q t)) 0 = p t
  exact Path.source _

/-- Right vertical side of the square: precisely q(t). -/
theorem terminalUniversalMovingWhiskers_right
    (p : Path r a) (m : Path r r) (q : Path r b)
    (t : UnitI) :
    terminalUniversalMovingWhiskers p m q (t, 1) = q t := by
  change (((movingLeft p t).trans m).trans (movingRight q t)) 1 = q t
  exact Path.target _

/-- The left subpath at t=0 is the constant path at the root. -/
private theorem movingLeft_zero (p : Path r a) :
  movingLeft p 0 = (Path.refl r).cast p.source rfl := by
  apply Path.ext
  funext s
  change (p.subpath 0 0) s = (Path.refl r) s
  rw [Path.subpath_self]
  simp

/-- The right subpath at t=0 is the constant path at the root. -/
private theorem movingRight_zero (q : Path r b) :
  movingRight q 0 = (Path.refl r).cast rfl q.source := by
  apply Path.ext
  funext s
  change (q.subpath 0 0) s = (Path.refl r) s
  rw [Path.subpath_self]
  simp

/-- At t=1 the left subpath is the entire reverse path. -/
private theorem movingLeft_one (p : Path r a) :
  movingLeft p 1 = p.symm.cast p.target rfl := by
  apply Path.ext
  funext s
  change (p.subpath 1 0) s = p.symm s
  rw [← Path.symm_subpath p 0 1, Path.symm_apply]
  simp only [Path.subpath_zero_one, Path.cast_coe]
  rfl

/-- At t=1 the right subpath is the entire forward path. -/
private theorem movingRight_one (q : Path r b) :
  movingRight q 1 = q.cast rfl q.target := by
  apply Path.ext
  funext s
  change (q.subpath 0 1) s = q s
  rw [Path.subpath_zero_one]
  rfl

/-- At time zero the square is the loop with two STATIONARY whiskers.
    A separate relative path homotopy removes this parametrization. -/
theorem terminalUniversalMovingWhiskers_zero
    (p : Path r a) (m : Path r r) (q : Path r b)
    (s : UnitI) :
    terminalUniversalMovingWhiskers p m q (0, s) =
      (((Path.refl r).trans m).trans (Path.refl r)) s := by
  change (((movingLeft p 0).trans m).trans (movingRight q 0)) s = _
  rw [movingLeft_zero, movingRight_zero]
  rfl

/-- At time one the square is the genuine whiskered path
    p⁻¹ ++ m ++ q; its endpoints are a and b. -/
theorem terminalUniversalMovingWhiskers_one
    (p : Path r a) (m : Path r r) (q : Path r b)
    (s : UnitI) :
    terminalUniversalMovingWhiskers p m q (1, s) =
      ((p.symm.trans m).trans q) s := by
  change (((movingLeft p 1).trans m).trans (movingRight q 1)) s = _
  rw [movingLeft_one, movingRight_one]
  rfl

/-- The moving-whisker square is an honest homotopy of continuous
    maps of the interval (its endpoints are deliberately NOT fixed). -/
noncomputable def terminalUniversalMovingWhiskersHomotopy
    (p : Path r a) (m : Path r r) (q : Path r b) :
    ((((Path.refl r).trans m).trans (Path.refl r)).toContinuousMap).Homotopy
      (((p.symm.trans m).trans q).toContinuousMap) where
  toContinuousMap := terminalUniversalMovingWhiskers p m q
  map_zero_left := terminalUniversalMovingWhiskers_zero p m q
  map_one_left := terminalUniversalMovingWhiskers_one p m q

/-- Adding stationary pieces does not change the rooted loop up to
    a rel-endpoints homotopy. This uses only standard cancellation
    lemmas for path concatenation. -/
theorem terminalUniversalFrame_homotopic (m : Path r r) :
    m.Homotopic (((Path.refl r).trans m).trans (Path.refl r)) := by
  have h₁ : m.Homotopic ((Path.refl r).trans m) :=
    (Path.Homotopic.refl_trans m).symm
  have h₂ : ((Path.refl r).trans m).Homotopic
      (((Path.refl r).trans m).trans (Path.refl r)) :=
    (Path.Homotopic.trans_refl ((Path.refl r).trans m)).symm
  exact h₁.trans h₂

/-- Actual fixed-endpoint homotopy which prepares the interval
    parametrization for the moving-whisker square. -/
noncomputable def terminalUniversalFrameHomotopy (m : Path r r) :
    m.Homotopy (((Path.refl r).trans m).trans (Path.refl r)) :=
  Classical.choice (terminalUniversalFrame_homotopic m)

/-- COMPLETED GENERIC CONSTRUCTION:

    If the whiskered rooted loop is homotopic, relative endpoints,
    to the desired geometric edge, then there is a CONTINUOUS
    homotopy of interval maps from the ROOTED loop to that edge.

    No endpoint-track coherence claim is hidden here: the exact
    endpoint tracks are analyzed separately, and will have to be
    matched with the time-reparametrized tree contraction. -/
noncomputable def terminalUniversalEdgeHomotopy
    (p : Path r a) (m : Path r r) (q : Path r b)
    (edge : Path a b)
    (h : ((p.symm.trans m).trans q).Homotopy edge) :
    m.toContinuousMap.Homotopy edge.toContinuousMap :=
  ((terminalUniversalFrameHomotopy m).toHomotopy.trans
    (terminalUniversalMovingWhiskersHomotopy p m q)).trans
      h.toHomotopy

/-- The universal edge homotopy is anchored at the actual original
    rooted loop at time 0. -/
theorem terminalUniversalEdgeHomotopy_zero
    (p : Path r a) (m : Path r r) (q : Path r b)
    (edge : Path a b)
    (h : ((p.symm.trans m).trans q).Homotopy edge)
    (s : UnitI) :
    terminalUniversalEdgeHomotopy p m q edge h (0, s) = m s :=
  (terminalUniversalEdgeHomotopy p m q edge h).map_zero_left s

/-- At time 1 the universal edge homotopy is the genuine geometric
    edge, pointwise and without any reparametrization. -/
theorem terminalUniversalEdgeHomotopy_one
    (p : Path r a) (m : Path r r) (q : Path r b)
    (edge : Path a b)
    (h : ((p.symm.trans m).trans q).Homotopy edge)
    (s : UnitI) :
    terminalUniversalEdgeHomotopy p m q edge h (1, s) = edge s :=
  (terminalUniversalEdgeHomotopy p m q edge h).map_one_left s

end MovingWhiskers

/-!
## Application to every non-tree geometric edge of the actual graph

This is the key payoff: the required fixed-endpoint homotopy of the
whiskered loop was ALREADY proved in
`TerminalSecondHomotopyCoherentTreeTracks`. Therefore the generic
universal construction can be instantiated with no new assumptions.
-/

/-- The genuine free homotopy on one non-tree edge.
    Keeping the Homotopy object (rather than immediately projecting to a
    ContinuousMap) makes its endpoint equations accessible directly via
    `map_zero_left` and `map_one_left`. -/
noncomputable def terminalStage6FreeNonTreeHomotopy
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    (terminalSecondComposite_edgeLoop n hn
      (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
      (coverEdge_spec n hn e).2.1).toContinuousMap.Homotopy
        (terminalNonTreeGeometricEdge n hn e).toContinuousMap := by
  let p := terminalCoherentIncludedVertexRoute n hn
    (coverEdgeFirst n hn e)
  let m := terminalSecondComposite_edgeLoop n hn
    (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
    (coverEdge_spec n hn e).2.1
  let q := terminalCoherentIncludedVertexRoute n hn
    (coverEdgeSecond n hn e)
  let edge := terminalNonTreeGeometricEdge n hn e
  let h : ((p.symm.trans m).trans q).Homotopy edge := by
    simpa [p, m, q, terminalCoherentWhiskeredNonTreeEdge] using
      terminalCoherentWhiskeredNonTreeEdge_homotopy n hn e
  exact terminalUniversalEdgeHomotopy p m q edge h

/-- An ACTUAL continuous, parameterized square on each non-tree edge.
    Start: s ∘ q applied to the edge. End: the original geometric edge.
    Exact agreement with the tree on the vertical sides is still
    a separate globalization obligation. -/
noncomputable def terminalStage6FreeNonTreeSquare
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    C(UnitI × UnitI, terminalRealization n hn) :=
  (terminalStage6FreeNonTreeHomotopy n hn e).toContinuousMap

/-- EXACT lower boundary of the free square: the actual composite
    s ∘ q at every geometric point of this edge. -/
theorem terminalStage6FreeNonTreeSquare_zero
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn)
    (s : UnitI) :
    terminalStage6FreeNonTreeSquare n hn e (0, s) =
      terminalTreeSecondComposite n hn
        (terminalNonTreeGeometricEdge n hn e s) := by
  calc
    terminalStage6FreeNonTreeSquare n hn e (0, s) =
        (terminalSecondComposite_edgeLoop n hn
          (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
          (coverEdge_spec n hn e).2.1).toContinuousMap s :=
      (terminalStage6FreeNonTreeHomotopy n hn e).map_zero_left s
    _ = terminalLiftedNonTreeEdgeLoop n hn e s := by
      exact congrArg (fun path => path s)
        (terminalSecondComposite_nonTreeEdge_path n hn e)
    _ = terminalTreeSecondComposite n hn
          (terminalNonTreeGeometricEdge n hn e s) :=
      (terminalSecondComposite_nonTreeEdge_point n hn e s).symm

/-- EXACT upper boundary of the free square: the original edge. -/
theorem terminalStage6FreeNonTreeSquare_one
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn)
    (s : UnitI) :
    terminalStage6FreeNonTreeSquare n hn e (1, s) =
      terminalNonTreeGeometricEdge n hn e s := by
  exact (terminalStage6FreeNonTreeHomotopy n hn e).map_one_left s

#check terminalUniversalMovingWhiskers
#check terminalUniversalMovingWhiskers_left
#check terminalUniversalMovingWhiskers_right
#check terminalUniversalMovingWhiskers_zero
#check terminalUniversalMovingWhiskers_one
#check terminalUniversalMovingWhiskersHomotopy
#check terminalUniversalFrame_homotopic
#check terminalUniversalEdgeHomotopy
#check terminalUniversalEdgeHomotopy_zero
#check terminalUniversalEdgeHomotopy_one
#check terminalStage6FreeNonTreeSquare
#check terminalStage6FreeNonTreeSquare_zero
#check terminalStage6FreeNonTreeSquare_one

#print axioms terminalUniversalMovingWhiskersHomotopy
#print axioms terminalUniversalEdgeHomotopy
#print axioms terminalStage6FreeNonTreeSquare_zero
#print axioms terminalStage6FreeNonTreeSquare_one

end MobiusTopology
