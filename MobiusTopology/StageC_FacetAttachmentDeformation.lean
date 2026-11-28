import MobiusTopology.StageC_RidgeConeContractible
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

/-!
# Stage C4: barycentric flow for a non-full facet attachment

This is a LOCAL C4 module. It constructs the finite minimum of the ridge
coordinates and the explicit ambient flow, and proves its elementary
fixed-point, endpoint and positivity properties.

IMPORTANT: a global `StrongDeformationCertificate` for `K ∪ Δ(F)` is NOT
asserted by this file. To obtain it one must additionally show:
* the coordinate sum of the flow remains 1;
* the flow preserves the newly attached simplex and its ridge union;
* the formula glues continuously to the identity on the old complex;
* the time-one map lands in the old complex.

No sorry, admit, axioms or opaque declarations are used here.
The file has not been compiled in the user's pinned Lean/mathlib environment.
-/

namespace MobiusTopology

/-- The minimum barycentric coordinate over the nonempty ridge index R. -/
noncomputable def StageC.facetRidgeMin
    (n : ℕ) (R : Finset (Vertex n)) (hR : R.Nonempty)
    (w : Vertex n → ℝ) : ℝ :=
  R.inf' hR w

/-- The finite minimum is below each participating coordinate. -/
theorem StageC.facetRidgeMin_le
    (n : ℕ) (R : Finset (Vertex n)) (hR : R.Nonempty)
    (w : Vertex n → ℝ) (v : Vertex n) (hv : v ∈ R) :
    StageC.facetRidgeMin n R hR w ≤ w v := by
  exact Finset.inf'_le w hv

/-- All nonnegative coordinates imply a nonnegative ridge minimum. -/
theorem StageC.facetRidgeMin_nonneg
    (n : ℕ) (R : Finset (Vertex n)) (hR : R.Nonempty)
    (w : Vertex n → ℝ) (hw : ∀ v, 0 ≤ w v) :
    0 ≤ StageC.facetRidgeMin n R hR w := by
  exact Finset.le_inf' hR w (by intro v hv; exact hw v)

/-- A zero ridge coordinate forces the minimum to be zero. -/
theorem StageC.facetRidgeMin_eq_zero_of_coord_zero
    (n : ℕ) (R : Finset (Vertex n)) (hR : R.Nonempty)
    (w : Vertex n → ℝ) (hw : ∀ v, 0 ≤ w v)
    (v : Vertex n) (hv : v ∈ R) (hv0 : w v = 0) :
    StageC.facetRidgeMin n R hR w = 0 := by
  apply le_antisymm
  · simpa only [hv0] using
      (StageC.facetRidgeMin_le n R hR w v hv)
  · exact StageC.facetRidgeMin_nonneg n R hR w hw

/-- The ridge minimum is attained at a vertex of R. -/
theorem StageC.facetRidgeMin_attained
    (n : ℕ) (R : Finset (Vertex n)) (hR : R.Nonempty)
    (w : Vertex n → ℝ) :
    ∃ v ∈ R, StageC.facetRidgeMin n R hR w = w v := by
  exact Finset.exists_mem_eq_inf' hR w

/-- The finite minimum varies continuously with the barycentric vector. -/
theorem StageC.facetRidgeMin_continuous
    (n : ℕ) (R : Finset (Vertex n)) (hR : R.Nonempty) :
    Continuous (fun w : Vertex n → ℝ => StageC.facetRidgeMin n R hR w) := by
  exact Continuous.finset_inf'_apply hR
    (by intro v hv; exact continuous_apply v)

/--
Move the minimum coordinate of R to an apex outside R.  At the apex we
add `t * |R| * m`; at each ridge vertex we subtract `t * m`.  Other
coordinates remain unchanged.  The `a ∉ R` precondition appears in the
subsequent lemmas (the definition itself is total).
-/
noncomputable def StageC.facetAttachFlow
    (n : ℕ) (R : Finset (Vertex n)) (hR : R.Nonempty)
    (a : Vertex n) (t : ℝ) (w : Vertex n → ℝ) :
    Vertex n → ℝ :=
  fun v =>
    if v = a then
      w v + t * (R.card : ℝ) * StageC.facetRidgeMin n R hR w
    else if v ∈ R then
      w v - t * StageC.facetRidgeMin n R hR w
    else w v

/-- At time zero the flow is the identity. -/
@[simp] theorem StageC.facetAttachFlow_zero
    (n : ℕ) (R : Finset (Vertex n)) (hR : R.Nonempty)
    (a : Vertex n) (w : Vertex n → ℝ) :
    StageC.facetAttachFlow n R hR a 0 w = w := by
  classical
  funext v
  by_cases hva : v = a
  · simp [StageC.facetAttachFlow, hva]
  · by_cases hvR : v ∈ R
    · simp [StageC.facetAttachFlow, hva, hvR]
    · simp [StageC.facetAttachFlow, hva, hvR]

/-- If the minimum vanishes, the entire deformation is stationary. -/
theorem StageC.facetAttachFlow_fixed_of_min_zero
    (n : ℕ) (R : Finset (Vertex n)) (hR : R.Nonempty)
    (a : Vertex n) (t : ℝ) (w : Vertex n → ℝ)
    (hm : StageC.facetRidgeMin n R hR w = 0) :
    StageC.facetAttachFlow n R hR a t w = w := by
  classical
  funext v
  by_cases hva : v = a
  · simp [StageC.facetAttachFlow, hva, hm]
  · by_cases hvR : v ∈ R
    · simp [StageC.facetAttachFlow, hva, hvR, hm]
    · simp [StageC.facetAttachFlow, hva, hvR]

/-- Every barycentric point on the ridge union is fixed by the flow. -/
theorem StageC.facetAttachFlow_fixed_on_ridges
    (n : ℕ) (R : Finset (Vertex n)) (hR : R.Nonempty)
    (a : Vertex n) (t : ℝ) (w : Vertex n → ℝ)
    (hw : IsBarycentric n w)
    (hr : ∃ v ∈ R, w v = 0) :
    StageC.facetAttachFlow n R hR a t w = w := by
  rcases hr with ⟨v, hvR, hv0⟩
  apply StageC.facetAttachFlow_fixed_of_min_zero n R hR a t w
  exact StageC.facetRidgeMin_eq_zero_of_coord_zero
    n R hR w hw.1 v hvR hv0

/-- One of the ridge coordinates is zero at the end of the deformation. -/
theorem StageC.facetAttachFlow_one_has_zero_ridge
    (n : ℕ) (R : Finset (Vertex n)) (hR : R.Nonempty)
    (a : Vertex n) (haR : a ∉ R) (w : Vertex n → ℝ) :
    ∃ v ∈ R, StageC.facetAttachFlow n R hR a 1 w v = 0 := by
  classical
  obtain ⟨v, hvR, hm⟩ :=
    StageC.facetRidgeMin_attained n R hR w
  refine ⟨v, hvR, ?_⟩
  have hva : v ≠ a := by
    intro hv
    exact haR (hv ▸ hvR)
  simp [StageC.facetAttachFlow, hva, hvR, hm]

/-- The flow never creates a nonzero coordinate outside the new facet. -/
theorem StageC.facetAttachFlow_zero_outside
    (n : ℕ) (F R : Finset (Vertex n)) (hR : R.Nonempty)
    (hRF : R ⊆ F) (a : Vertex n) (haF : a ∈ F)
    (t : ℝ) (w : Vertex n → ℝ) (v : Vertex n)
    (hvF : v ∉ F) (hwv : w v = 0) :
    StageC.facetAttachFlow n R hR a t w v = 0 := by
  have hva : v ≠ a := by
    intro h
    exact hvF (h ▸ haF)
  have hvR : v ∉ R := by
    intro h
    exact hvF (hRF h)
  simp [StageC.facetAttachFlow, hva, hvR, hwv]

/-- Coordinates remain nonnegative at all times in [0,1]. -/
theorem StageC.facetAttachFlow_nonneg
    (n : ℕ) (R : Finset (Vertex n)) (hR : R.Nonempty)
    (a : Vertex n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (w : Vertex n → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∀ v, 0 ≤ StageC.facetAttachFlow n R hR a t w v := by
  classical
  let m := StageC.facetRidgeMin n R hR w
  have hm : 0 ≤ m := StageC.facetRidgeMin_nonneg n R hR w hw
  intro v
  by_cases hva : v = a
  · have hc : 0 ≤ (R.card : ℝ) := Nat.cast_nonneg _
    have hplus : 0 ≤ t * (R.card : ℝ) * m :=
      mul_nonneg (mul_nonneg ht0 hc) hm
    simp only [StageC.facetAttachFlow, ite_eq_left hva]
    exact add_nonneg (hw v) hplus
  · by_cases hvR : v ∈ R
    · have hmin : m ≤ w v :=
        StageC.facetRidgeMin_le n R hR w v hvR
      have htm : t * m ≤ m := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hm]
      simp only [StageC.facetAttachFlow, ite_eq_right hva, ite_eq_left hvR]
      change 0 ≤ w v - t * m
      linarith
    · simpa [StageC.facetAttachFlow, hva, hvR] using hw v



theorem StageC.facetAttachFlow_continuous
    (n : ℕ) (R : Finset (Vertex n)) (hR : R.Nonempty)
    (a : Vertex n) :
    Continuous (fun z : ℝ × (Vertex n → ℝ) =>
      StageC.facetAttachFlow n R hR a z.1 z.2) := by
  classical
  have hm : Continuous (fun z : ℝ × (Vertex n → ℝ) =>
      StageC.facetRidgeMin n R hR z.2) :=
    (StageC.facetRidgeMin_continuous n R hR).comp continuous_snd
  apply continuous_pi
  intro v
  have hw : Continuous (fun z : ℝ × (Vertex n → ℝ) => z.2 v) :=
    (continuous_apply v).comp continuous_snd
  have ht : Continuous (fun z : ℝ × (Vertex n → ℝ) => z.1) :=
    continuous_fst
  have hplus : Continuous (fun z : ℝ × (Vertex n → ℝ) =>
      z.2 v + z.1 * (R.card : ℝ) *
        StageC.facetRidgeMin n R hR z.2) := by
    convert (hw.add ((ht.mul
      (continuous_const : Continuous
        (fun _ : ℝ × (Vertex n → ℝ) => (R.card : ℝ)))).mul hm)) using 1
  have hminus : Continuous (fun z : ℝ × (Vertex n → ℝ) =>
      z.2 v - z.1 * StageC.facetRidgeMin n R hR z.2) := by
    convert (hw.sub (ht.mul hm)) using 1
  by_cases hva : v = a
  · simpa only [StageC.facetAttachFlow, ite_eq_left hva] using hplus
  · by_cases hvR : v ∈ R
    · simpa only [StageC.facetAttachFlow, ite_eq_right hva, ite_eq_left hvR] using hminus
    · simpa only [StageC.facetAttachFlow, ite_eq_right hva, ite_eq_right hvR] using hw

/-!
Remaining C4 obligations, not disguised as theorems:
1. `sum facetAttachFlow = sum w` (mass conservation).
2. support preservation inside the attached facet.
3. relative pasting with the identity on the OLD realized complex.
4. `StrongDeformationCertificate` for the actual attachment.

A shelling order alone does not discharge these obligations.
-/

end MobiusTopology
