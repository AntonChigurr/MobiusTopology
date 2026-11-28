import MobiusTopology.TerminalBouquetHomotopyGluing

/-!
# Stage 6: assemble a family of based path homotopies into one global homotopy

This builds on TerminalBouquetHomotopyGluing. A homotopy of each based
loop is enough: no additional uniformity or joint-continuity hypothesis
is necessary, because the edge index is finite/discrete, and Mathlib's
compact-open exponential law glues the homotopies continuously.

In the first-collapse problem, the ONLY edge-local missing proposition is:
 the projected lifted root-a-b-root loop is path-homotopic rel endpoints
 to the direct quotient edge loop, for every actual non-tree edge.

This file proves the general gluing result, not that edge-local claim.
No sorry, admit, or axioms.
-/

namespace MobiusTopology

universe u

/-- A genuine jointly continuous family from a finite family of
based path homotopies, on the disjoint union of edge intervals. -/
noncomputable def terminalBouquetPathFamilySource
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type u} [TopologicalSpace Y] (base : Y)
    (p q : terminalBouquetIndex n hn → Path base base)
    (hs : ∀ e, (p e).Homotopic (q e)) :
    C(Set.Icc (0 : ℝ) 1 × terminalBouquetIntervals n hn, Y) := by
  let H : ∀ e, (p e).Homotopy (q e) :=
    fun e => Classical.choice (hs e)
  let cur : terminalBouquetIntervals n hn → C(Set.Icc (0 : ℝ) 1, Y) :=
    fun z => ⟨(fun t => (H z.1) (t, z.2)),
      (H z.1).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hcur : Continuous cur := by
    apply continuous_sigma
    intro e
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 =>
      H e (z.2, z.1))
    exact (H e).continuous.comp (continuous_snd.prodMk continuous_fst)
  let cc : C(terminalBouquetIntervals n hn, C(Set.Icc (0 : ℝ) 1, Y)) :=
    ⟨cur, hcur⟩
  have hc : Continuous
      (fun z : terminalBouquetIntervals n hn × Set.Icc (0 : ℝ) 1 =>
        cur z.1 z.2) :=
    ContinuousMap.continuous_uncurry_of_continuous cc
  exact ⟨fun z => cur z.2 z.1,
    hc.comp (continuous_snd.prodMk continuous_fst)⟩

/-- Every intermediate path in the family fixes its common starting
and ending point. Thus the family is automatically compatible with
all endpoint identifications of the concrete finite bouquet. -/
theorem terminalBouquetPathFamilySource_endpoint
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type u} [TopologicalSpace Y] (base : Y)
    (p q : terminalBouquetIndex n hn → Path base base)
    (hs : ∀ e, (p e).Homotopic (q e))
    (t : Set.Icc (0 : ℝ) 1)
    (z : terminalBouquetIntervals n hn)
    (hz : terminalBouquetIsEndpoint n hn z) :
    terminalBouquetPathFamilySource n hn base p q hs (t, z) = base := by
  rcases z with ⟨e, x⟩
  rcases hz with hx | hx
  · have heq : x = (0 : Set.Icc (0 : ℝ) 1) := Subtype.ext hx
    subst x
    change (Classical.choice (hs e)) (t, 0) = base
    exact (Classical.choice (hs e)).source t
  · have heq : x = (1 : Set.Icc (0 : ℝ) 1) := Subtype.ext hx
    subst x
    change (Classical.choice (hs e)) (t, 1) = base
    exact (Classical.choice (hs e)).target t

/-- A family of based path homotopies is compatible with the entire
bouquet setoid, at EVERY intermediate time, not just at times 0,1. -/
theorem terminalBouquetPathFamilySource_compatible
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type u} [TopologicalSpace Y] (base : Y)
    (p q : terminalBouquetIndex n hn → Path base base)
    (hs : ∀ e, (p e).Homotopic (q e)) :
    ∀ (t : Set.Icc (0 : ℝ) 1)
      (x y : terminalBouquetIntervals n hn),
      terminalBouquetSetoid n hn x y →
      terminalBouquetPathFamilySource n hn base p q hs (t, x) =
        terminalBouquetPathFamilySource n hn base p q hs (t, y) := by
  intro t x y hxy
  rcases hxy with rfl | ⟨hx, hy⟩
  · rfl
  · calc
      terminalBouquetPathFamilySource n hn base p q hs (t, x) = base :=
        terminalBouquetPathFamilySource_endpoint n hn base p q hs t x hx
      _ = terminalBouquetPathFamilySource n hn base p q hs (t, y) :=
        (terminalBouquetPathFamilySource_endpoint n hn base p q hs t y hy).symm

/-- The source homotopy starts at exactly the given first loop. -/
theorem terminalBouquetPathFamilySource_zero
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type u} [TopologicalSpace Y] (base : Y)
    (p q : terminalBouquetIndex n hn → Path base base)
    (hs : ∀ e, (p e).Homotopic (q e))
    (e : terminalBouquetIndex n hn)
    (x : Set.Icc (0 : ℝ) 1) :
    terminalBouquetPathFamilySource n hn base p q hs (0, ⟨e, x⟩) =
      p e x := by
  have h := (Classical.choice (hs e)).eval_zero
  have hx := congrArg (fun γ : Path base base => γ x) h
  change (Classical.choice (hs e)).toHomotopy (0, x) = p e x
  exact hx

/-- The source homotopy ends at exactly the second loop. -/
theorem terminalBouquetPathFamilySource_one
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type u} [TopologicalSpace Y] (base : Y)
    (p q : terminalBouquetIndex n hn → Path base base)
    (hs : ∀ e, (p e).Homotopic (q e))
    (e : terminalBouquetIndex n hn)
    (x : Set.Icc (0 : ℝ) 1) :
    terminalBouquetPathFamilySource n hn base p q hs (1, ⟨e, x⟩) =
      q e x := by
  have h := (Classical.choice (hs e)).eval_one
  have hx := congrArg (fun γ : Path base base => γ x) h
  change (Classical.choice (hs e)).toHomotopy (1, x) = q e x
  exact hx

/-- THE GLOBAL GLUING RESULT: if two maps on the finite bouquet
restrict to homotopic based loops on EACH edge, then the maps are
homotopic on the ENTIRE bouquet. This constructs a continuous two-
parameter homotopy; no generic HEP theorem is assumed. -/
theorem terminalBouquetHomotopic_of_pathwise
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type u} [TopologicalSpace Y] (base : Y)
    (f g : C(terminalBouquetSpace n hn, Y))
    (p q : terminalBouquetIndex n hn → Path base base)
    (hf : ∀ e : terminalBouquetIndex n hn,
      ∀ x : Set.Icc (0 : ℝ) 1,
        f (terminalBouquetIntervalMap n hn e x) = p e x)
    (hg : ∀ e : terminalBouquetIndex n hn,
      ∀ x : Set.Icc (0 : ℝ) 1,
        g (terminalBouquetIntervalMap n hn e x) = q e x)
    (hs : ∀ e, (p e).Homotopic (q e)) :
    f.Homotopic g := by
  let K := terminalBouquetPathFamilySource n hn base p q hs
  have hzero : ∀ z : terminalBouquetIntervals n hn,
      K (0, z) = f (terminalBouquetProjection n hn z) := by
    rintro ⟨e, x⟩
    exact (terminalBouquetPathFamilySource_zero n hn base p q hs e x).trans
      (hf e x).symm
  have hone : ∀ z : terminalBouquetIntervals n hn,
      K (1, z) = g (terminalBouquetProjection n hn z) := by
    rintro ⟨e, x⟩
    exact (terminalBouquetPathFamilySource_one n hn base p q hs e x).trans
      (hg e x).symm
  exact ⟨terminalBouquetHomotopyOfSource n hn f g K
    (terminalBouquetPathFamilySource_compatible n hn base p q hs)
    hzero hone⟩

#check terminalBouquetPathFamilySource
#check terminalBouquetPathFamilySource_endpoint
#check terminalBouquetPathFamilySource_compatible
#check terminalBouquetHomotopic_of_pathwise

#print axioms terminalBouquetHomotopic_of_pathwise

end MobiusTopology
