import Mathlib
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Independent statement of the Möbius ladder 3-cut theorem

This file uses only Mathlib imports. The definitions below are extracted
from the checked development, keeping their names and bodies. Elementary
proofs needed to define the spaces and the common sphere basepoint are
included; no collapse, normal-form or main-result proof is imported.
The only deliberate proof placeholder is the final challenge theorem.
-/

open scoped BigOperators
namespace MobiusTopology

abbrev Vertex (n : ℕ) := Fin (2 * n)


def Adjacent (n : ℕ) (a b : Vertex n) : Prop :=
  n ≥ 2 ∧
  (b.val = a.val + 1 ∨
   a.val = b.val + 1 ∨
   (a.val = 0 ∧ b.val + 1 = 2 * n) ∨
   (b.val = 0 ∧ a.val + 1 = 2 * n) ∨
   b.val = a.val + n ∨
   a.val = b.val + n)

/-- Three distinct vertices inducing a disconnected graph. -/
def IsDisconnectedTriple (n : ℕ)
    (a b c : Vertex n) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
  ((¬ Adjacent n a b ∧ ¬ Adjacent n a c) ∨
   (¬ Adjacent n a b ∧ ¬ Adjacent n b c) ∨
   (¬ Adjacent n a c ∧ ¬ Adjacent n b c))



/-- A face of the 3-cut complex of a Mobius ladder. -/
def IsCutFace (n : ℕ)
    (s : Set (Vertex n)) : Prop :=
  ∃ a b c : Vertex n,
    IsDisconnectedTriple n a b c ∧
    ∀ v ∈ s, v ≠ a ∧ v ≠ b ∧ v ≠ c



/-- Every subset of a cut-complex face is also a face. -/
theorem cutFace_downward_closed
    (n : ℕ) (s t : Set (Vertex n))
    (hst : t ⊆ s)
    (hs : IsCutFace n s) :
    IsCutFace n t := by
  obtain ⟨a, b, c, htrip, hdisj⟩ := hs
  refine ⟨a, b, c, htrip, ?_⟩
  intro v hv
  exact hdisj v (hst hv)





/-- A disconnected triple exists for n >= 4. -/
theorem disconnected_triple_exists (n : ℕ) (hn : n ≥ 4) :
    ∃ a b c : Vertex n, IsDisconnectedTriple n a b c := by
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨3, by omega⟩
  refine ⟨a, b, c, ?_⟩
  unfold IsDisconnectedTriple
  refine ⟨?_, ?_, ?_, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
  · simp [a, b]
  · simp [b, c]
  · simp [a, c]
  · intro h
    unfold Adjacent at h
    rcases h with ⟨_, h⟩
    dsimp [a, c] at h
    rcases h with h | h | h | h | h | h <;> omega
  · intro h
    unfold Adjacent at h
    rcases h with ⟨_, h⟩
    dsimp [b, c] at h
    rcases h with h | h | h | h | h | h <;> omega



/-- The empty set is a face of the 3-cut complex. -/
theorem empty_is_cut_face (n : ℕ) (hn : n ≥ 4) :
    IsCutFace n (∅ : Set (Vertex n)) := by
  obtain ⟨a, b, c, h⟩ := disconnected_triple_exists n hn
  refine ⟨a, b, c, h, ?_⟩
  intro v hv
  simp at hv


/-- A simplicial complex represented by its faces. -/
structure CutComplex (n : ℕ) where
  IsFace : Set (Vertex n) → Prop
  empty_face : IsFace ∅
  downward_closed :
    ∀ s t : Set (Vertex n),
      t ⊆ s → IsFace s → IsFace t

/-- The 3-cut complex of the Möbius ladder. -/
def mobiusCutComplex (n : ℕ) (hn : n ≥ 4) :
    CutComplex n where
  IsFace := IsCutFace n
  empty_face := empty_is_cut_face n hn
  downward_closed := by
    intro s t hst hs
    exact cutFace_downward_closed n s t hst hs

/-- The finite support of a real-valued coordinate vector. -/
noncomputable def barycentricSupport (n : ℕ)
    (w : Vertex n → ℝ) : Finset (Vertex n) := by
  classical
  exact Finset.univ.filter (fun v => w v ≠ 0)

@[simp] theorem mem_barycentricSupport_iff
    (n : ℕ) (w : Vertex n → ℝ) (v : Vertex n) :
    v ∈ barycentricSupport n w ↔ w v ≠ 0 := by
  classical
  simp [barycentricSupport]

/-- Nonnegative coordinates whose total mass is one. -/
def IsBarycentric (n : ℕ) (w : Vertex n → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1

/-- The concrete realization as a subset of finite-dimensional real space. -/
def barycentricRealization (n : ℕ) (K : CutComplex n) :
    Set (Vertex n → ℝ) :=
  {w | IsBarycentric n w ∧
    K.IsFace ((barycentricSupport n w) : Set (Vertex n))}

/-- The realization equipped with its actual subspace topology. -/
abbrev RealizedComplex (n : ℕ) (K : CutComplex n) : Type :=
  {w : Vertex n → ℝ // w ∈ barycentricRealization n K}

namespace StageC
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

/-- Precisely the relation identifying all points outside U, and no others. -/
def c633_boundarySetoid {X : Type*} (U : Set X) : Setoid X where
  r x y := x = y ∨ (x ∉ U ∧ y ∉ U)
  iseqv := by
    constructor
    · intro x; exact Or.inl rfl
    · intro x y h; exact h.elim (fun e => Or.inl e.symm) (fun e => Or.inr ⟨e.2,e.1⟩)
    · intro x y z h k
      rcases h with rfl | h
      · exact k
      rcases k with rfl | k
      · exact Or.inr h
      · exact Or.inr ⟨h.1,k.2⟩

abbrev C633Quotient {X : Type*} (U : Set X) := Quotient (c633_boundarySetoid U)

/-- Wedge model: actual quotient of the disjoint union of unit spheres. -/
def c644_basepoint (d : ℕ) : C63Sphere d :=
  c63_interiorCompactificationSphere d OnePoint.infty

abbrev C644SphereUnion (k d : ℕ) := Σ _ : Fin k, C63Sphere d

def c644_wedgeOpen (k d : ℕ) : Set (C644SphereUnion k d) :=
  {x | x.2 ≠ c644_basepoint d}

abbrev C644Wedge (k d : ℕ) := C633Quotient (c644_wedgeOpen k d)

end
end StageC
end MobiusTopology

open MobiusTopology MobiusTopology.StageC

/-- The geometric realization of the 3-cut complex of the Möbius ladder
on `2*n` vertices has the homotopy type of the indicated finite wedge
of standard spheres. -/
theorem MobiusTopology.StageC.principia_mobius_cut3 (n : ℕ) (hn : 4 ≤ n) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (RealizedComplex n (mobiusCutComplex n hn))
      (C644Wedge (2*n*n-8*n+1) (2*n-4))) := by
  sorry
