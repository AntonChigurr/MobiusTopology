import MobiusTopology.TerminalTreeCollapseFirstHomotopyPrelude
import Mathlib.Topology.CompactOpen

/-!
# Stage 6: gluing a homotopy across the endpoint-identified bouquet

This module proves a GLOBAL topological gluing lemma. The domain is the
ACTUAL terminalBouquetSpace from the checked project, not a new space.

Given a JOINTLY CONTINUOUS two-parameter map on the disjoint union of
intervals that is equal at the endpoints being identified, the map
DESCENDS to a jointly continuous homotopy on the entire quotient bouquet.

The proof avoids assuming that the product of an arbitrary quotient map
with a unit interval is itself a quotient map. Instead, it curries the
source family into C(I,Y), descends using the already checked quotient-map
property, and uncurries using local compactness of the unit interval.

The final theorem states the exact remaining *local* construction obligation
for q ∘ s ~ id, and proves that this local obligation suffices for the
actual global homotopy. It does NOT claim the local obligation is solved.
There are no sorry/admit/user axioms.
-/

namespace MobiusTopology

universe u

/-- A jointly continuous two-variable map that is compatible with
identification of interval endpoints descends to the REAL bouquet.
No assumption about quotient maps under products is needed. -/
noncomputable def terminalBouquetDescendHomotopy
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type u} [TopologicalSpace Y]
    (K : C((Set.Icc (0 : ℝ) 1) × terminalBouquetIntervals n hn, Y))
    (hcompat : ∀ (t : Set.Icc (0 : ℝ) 1)
        (x y : terminalBouquetIntervals n hn),
      terminalBouquetSetoid n hn x y → K (t, x) = K (t, y)) :
    C((Set.Icc (0 : ℝ) 1) × terminalBouquetSpace n hn, Y) := by
  -- For each interval point, regard the time-dependent image as a
  -- continuous map on I.
  let cur : terminalBouquetIntervals n hn → C(Set.Icc (0 : ℝ) 1, Y) :=
    fun z => ⟨(fun t => K (t, z)),
      K.continuous.comp (continuous_id.prodMk continuous_const)⟩
  -- The exponential law first gives continuity into C(I,Y).
  have hcur : Continuous cur := by
    apply ContinuousMap.continuous_of_continuous_uncurry cur
    change Continuous (fun p : terminalBouquetIntervals n hn × Set.Icc (0 : ℝ) 1 =>
      K (p.2, p.1))
    exact K.continuous.comp (continuous_snd.prodMk continuous_fst)
  have hcurRespect : ∀ x y : terminalBouquetIntervals n hn,
      terminalBouquetSetoid n hn x y → cur x = cur y := by
    intro x y hxy
    apply ContinuousMap.ext
    intro t
    exact hcompat t x y hxy
  let descended : terminalBouquetSpace n hn → C(Set.Icc (0 : ℝ) 1, Y) :=
    Quotient.lift cur hcurRespect
  have hdescended : Continuous descended := by
    apply (terminalBouquetProjection_isQuotientMap n hn).continuous_iff.mpr
    change Continuous cur
    exact hcur
  let descendedC : C(terminalBouquetSpace n hn, C(Set.Icc (0 : ℝ) 1, Y)) :=
    ⟨descended, hdescended⟩
  -- Local compactness of I lets us uncurry continuously.
  have hunc : Continuous
      (fun p : terminalBouquetSpace n hn × Set.Icc (0 : ℝ) 1 =>
        descended p.1 p.2) :=
    ContinuousMap.continuous_uncurry_of_continuous descendedC
  exact ⟨(fun p => descended p.2 p.1),
    hunc.comp (continuous_snd.prodMk continuous_fst)⟩

/-- Computing the descended map on a representative gives the
original two-parameter map, pointwise in BOTH parameters. -/
theorem terminalBouquetDescendHomotopy_apply
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type u} [TopologicalSpace Y]
    (K : C((Set.Icc (0 : ℝ) 1) × terminalBouquetIntervals n hn, Y))
    (hcompat : ∀ (t : Set.Icc (0 : ℝ) 1)
        (x y : terminalBouquetIntervals n hn),
      terminalBouquetSetoid n hn x y → K (t, x) = K (t, y))
    (t : Set.Icc (0 : ℝ) 1) (z : terminalBouquetIntervals n hn) :
    terminalBouquetDescendHomotopy n hn K hcompat
      (t, terminalBouquetProjection n hn z) = K (t, z) := by
  rfl

/-- If the jointly continuous source deformation has prescribed
initial and final maps, its descent is a real Mathlib Homotopy,
not just a collection of path-homotopy classes. -/
noncomputable def terminalBouquetHomotopyOfSource
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type u} [TopologicalSpace Y]
    (f g : C(terminalBouquetSpace n hn, Y))
    (K : C((Set.Icc (0 : ℝ) 1) × terminalBouquetIntervals n hn, Y))
    (hcompat : ∀ (t : Set.Icc (0 : ℝ) 1)
        (x y : terminalBouquetIntervals n hn),
      terminalBouquetSetoid n hn x y → K (t, x) = K (t, y))
    (hzero : ∀ z : terminalBouquetIntervals n hn,
      K (0, z) = f (terminalBouquetProjection n hn z))
    (hone : ∀ z : terminalBouquetIntervals n hn,
      K (1, z) = g (terminalBouquetProjection n hn z)) :
    f.Homotopy g where
  toContinuousMap := terminalBouquetDescendHomotopy n hn K hcompat
  map_zero_left := by
    intro b
    refine Quotient.inductionOn b ?_
    intro z
    exact (terminalBouquetDescendHomotopy_apply n hn K hcompat 0 z).trans
      (hzero z)
  map_one_left := by
    intro b
    refine Quotient.inductionOn b ?_
    intro z
    exact (terminalBouquetDescendHomotopy_apply n hn K hcompat 1 z).trans
      (hone z)

/-- Pulling the global bouquet homotopy back along the VERIFIED
homeomorphism gives a global homotopy on the actual collapsed graph.
Only the local two-parameter compatibility data are arguments. -/
theorem terminalTreeCollapseFirstHomotopy_of_edgePatch
    (n : ℕ) (hn : n ≥ 4)
    (K : C((Set.Icc (0 : ℝ) 1) × terminalBouquetIntervals n hn,
      terminalTreeCollapsedSpace n hn))
    (hcompat : ∀ (t : Set.Icc (0 : ℝ) 1)
        (x y : terminalBouquetIntervals n hn),
      terminalBouquetSetoid n hn x y → K (t, x) = K (t, y))
    (hzero : ∀ z : terminalBouquetIntervals n hn,
      K (0, z) = terminalTreeCollapseComposite n hn
        ((terminalBouquetHomeomorph n hn)
          (terminalBouquetProjection n hn z)))
    (hone : ∀ z : terminalBouquetIntervals n hn,
      K (1, z) = (terminalBouquetHomeomorph n hn)
        (terminalBouquetProjection n hn z)) :
    TerminalTreeCollapseFirstHomotopyGoal n hn := by
  let forward : C(terminalBouquetSpace n hn, terminalTreeCollapsedSpace n hn) :=
    ⟨(terminalBouquetHomeomorph n hn),
      (terminalBouquetHomeomorph n hn).continuous⟩
  let backward : C(terminalTreeCollapsedSpace n hn, terminalBouquetSpace n hn) :=
    ⟨(terminalBouquetHomeomorph n hn).symm,
      (terminalBouquetHomeomorph n hn).symm.continuous⟩
  let HB : ((terminalTreeCollapseComposite n hn).comp forward).Homotopy forward :=
    terminalBouquetHomotopyOfSource n hn
      ((terminalTreeCollapseComposite n hn).comp forward) forward
      K hcompat hzero hone
  let HQ := HB.compContinuousMap backward
  have hleft : ((terminalTreeCollapseComposite n hn).comp forward).comp backward =
      terminalTreeCollapseComposite n hn := by
    ext x
    change terminalTreeCollapseComposite n hn
      ((terminalBouquetHomeomorph n hn)
        ((terminalBouquetHomeomorph n hn).symm x)) =
      terminalTreeCollapseComposite n hn x
    rw [Homeomorph.apply_symm_apply]
  have hright : forward.comp backward =
      ContinuousMap.id (terminalTreeCollapsedSpace n hn) := by
    ext x
    change (terminalBouquetHomeomorph n hn)
      ((terminalBouquetHomeomorph n hn).symm x) = x
    exact Homeomorph.apply_symm_apply _ _
  exact ⟨HQ.cast hleft hright⟩

#check terminalBouquetDescendHomotopy
#check terminalBouquetDescendHomotopy_apply
#check terminalBouquetHomotopyOfSource
#check terminalTreeCollapseFirstHomotopy_of_edgePatch

#print axioms terminalBouquetDescendHomotopy_apply
#print axioms terminalTreeCollapseFirstHomotopy_of_edgePatch

end MobiusTopology
