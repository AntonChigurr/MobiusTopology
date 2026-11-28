import MobiusTopology.StageC_C6_2_Final
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! C6.3, part A: the interior chart of a standard simplex and its
one-point compactification. The identification of the actual closed-cell
boundary quotient with this compactification is a separate remaining step. -/

namespace MobiusTopology
namespace StageC

open scoped BigOperators
noncomputable section

/-- The relative interior of a standard d-simplex. -/
def C63Interior (d : ℕ) :=
  {w : Fin (d + 1) → ℝ // (∀ i, 0 < w i) ∧ (∑ i, w i) = 1}

instance (d : ℕ) : TopologicalSpace (C63Interior d) :=
  inferInstanceAs (TopologicalSpace {w : Fin (d + 1) → ℝ //
    (∀ i, 0 < w i) ∧ (∑ i, w i) = 1})

/-- Logarithmic ratios, using vertex zero as reference. -/
def c63_chart (d : ℕ) (w : C63Interior d) : Fin d → ℝ :=
  fun i => Real.log (w.val i.succ / w.val 0)

/-- Normalizing denominator for the inverse chart. -/
def c63_denom (d : ℕ) (z : Fin d → ℝ) : ℝ :=
  1 + ∑ i, Real.exp (z i)

theorem c63_denom_pos (d : ℕ) (z : Fin d → ℝ) :
    0 < c63_denom d z := by
  unfold c63_denom
  have h : 0 ≤ ∑ i : Fin d, Real.exp (z i) :=
    Finset.sum_nonneg (fun i _ => (Real.exp_pos (z i)).le)
  linarith

/-- Inverse chart: normalized positive exponential coordinates. -/
def c63_unchart (d : ℕ) (z : Fin d → ℝ) : C63Interior d := by
  let D := c63_denom d z
  have hD : 0 < D := c63_denom_pos d z
  refine ⟨Fin.cons (1 / D) (fun i => Real.exp (z i) / D), ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (div_pos (by norm_num : (0 : ℝ) < 1) hD)
    · simpa using div_pos (Real.exp_pos (z j)) hD
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.sum_div, ← add_div]
    change D / D = 1
    exact div_self (ne_of_gt hD)

theorem c63_chart_unchart (d : ℕ) (z : Fin d → ℝ) :
    c63_chart d (c63_unchart d z) = z := by
  funext i
  have hD := ne_of_gt (c63_denom_pos d z)
  change Real.log
    ((@Fin.cons d (fun _ : Fin (d + 1) => ℝ)
      (1 / c63_denom d z)
      (fun j => Real.exp (z j) / c63_denom d z)) i.succ /
     (@Fin.cons d (fun _ : Fin (d + 1) => ℝ)
      (1 / c63_denom d z)
      (fun j => Real.exp (z j) / c63_denom d z)) 0) = z i
  simp only [Fin.cons_succ, Fin.cons_zero]
  have he : (Real.exp (z i) / c63_denom d z) /
      (1 / c63_denom d z) = Real.exp (z i) := by
    field_simp
  rw [he, Real.log_exp]

theorem c63_unchart_chart (d : ℕ) (w : C63Interior d) :
    c63_unchart d (c63_chart d w) = w := by
  have hw0 : 0 < w.val 0 := w.property.1 0
  have hw0ne := ne_of_gt hw0
  have he (i : Fin d) : Real.exp (c63_chart d w i) =
      w.val i.succ / w.val 0 :=
    Real.exp_log (div_pos (w.property.1 i.succ) hw0)
  have hs := w.property.2
  rw [Fin.sum_univ_succ] at hs
  have hD : c63_denom d (c63_chart d w) = 1 / w.val 0 := by
    unfold c63_denom
    simp only [he, ← Finset.sum_div]
    field_simp
    linarith
  apply Subtype.ext
  funext i
  change @Fin.cons d (fun _ : Fin (d + 1) => ℝ)
    (1 / c63_denom d (c63_chart d w))
    (fun j => Real.exp (c63_chart d w j) / c63_denom d (c63_chart d w)) i = w.val i
  rw [hD]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    field_simp
  · simp only [Fin.cons_succ, he]
    field_simp

theorem c63_eval_continuous (d : ℕ) (i : Fin (d + 1)) :
    Continuous (fun w : C63Interior d => w.val i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem c63_chart_continuous (d : ℕ) : Continuous (c63_chart d) := by
  apply continuous_pi
  intro i
  exact ((c63_eval_continuous d i.succ).div (c63_eval_continuous d 0)
    (fun w => ne_of_gt (w.property.1 0))).log
    (fun w => ne_of_gt (div_pos (w.property.1 i.succ) (w.property.1 0)))

theorem c63_denom_continuous (d : ℕ) : Continuous (c63_denom d) := by
  classical
  unfold c63_denom
  have hsum (S : Finset (Fin d)) :
      Continuous (fun z : Fin d → ℝ => ∑ i ∈ S, Real.exp (z i)) := by
    induction S using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : Fin d → ℝ => (0 : ℝ)))
    | @insert i S hi ih =>
      have hc : Continuous (fun z : Fin d → ℝ => Real.exp (z i)) :=
        Real.continuous_exp.comp (continuous_apply i)
      rw [show (fun z : Fin d → ℝ => ∑ j ∈ insert i S, Real.exp (z j)) =
          (fun z => Real.exp (z i) + ∑ j ∈ S, Real.exp (z j)) by
            funext z
            exact Finset.sum_insert hi]
      exact hc.add ih
  exact continuous_const.add (hsum Finset.univ)

theorem c63_unchart_continuous (d : ℕ) : Continuous (c63_unchart d) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Continuous (fun z : Fin d → ℝ => 1 / c63_denom d z)
    exact continuous_const.div (c63_denom_continuous d)
      (fun z => ne_of_gt (c63_denom_pos d z))
  · change Continuous (fun z : Fin d → ℝ => Real.exp (z j) / c63_denom d z)
    exact (Real.continuous_exp.comp (continuous_apply j)).div (c63_denom_continuous d)
      (fun z => ne_of_gt (c63_denom_pos d z))

/-- An actual homeomorphism, not merely a bijection of point sets. -/
def c63_interiorHomeomorph (d : ℕ) : C63Interior d ≃ₜ (Fin d → ℝ) where
  toFun := c63_chart d
  invFun := c63_unchart d
  left_inv := c63_unchart_chart d
  right_inv := c63_chart_unchart d
  continuous_toFun := c63_chart_continuous d
  continuous_invFun := c63_unchart_continuous d

/-- The standard unit d-sphere in Euclidean (d+1)-space. -/
abbrev C63Sphere (d : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- The one-point compactification of the relative interior is the standard sphere. -/
def c63_interiorCompactificationSphere (d : ℕ) :
    OnePoint (C63Interior d) ≃ₜ C63Sphere d :=
  (c63_interiorHomeomorph d).onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (ι := Fin (d + 1)) (V := Fin d → ℝ) (by simp))

#print axioms c63_interiorHomeomorph
#print axioms c63_interiorCompactificationSphere

end
end StageC
end MobiusTopology
