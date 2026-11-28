import MobiusTopology.StageC_ShellingRidgeCore
import MobiusTopology.ElementaryCollapseRetraction
import Mathlib.Tactic

/-!
# Stage C — explicit contraction of a proper ridge attachment

UNVERIFIED Lean candidate: requires compilation with the project's pinned
mathlib.  Mathematically, when R is a nonempty proper subset of a facet F,
the union of the ridges F \ {r}, r ∈ R, is a cone with any apex a ∈ F \ R.
We contract its concrete barycentric realization linearly to that apex.

The global relative collapse of a newly attached whole simplex (the min-flow)
is a separate lemma, as is the final bouquet identification.
-/

namespace MobiusTopology

/-- Straight-line flow towards the barycentric vertex a. -/
def StageC.coneFlow (n : ℕ) (a : Vertex n) (t : ℝ)
    (w : Vertex n → ℝ) : Vertex n → ℝ :=
  fun v => (1 - t) * w v + t * barycentricVertex n a v

/-- Convex combination of barycentric points stays barycentric. -/
theorem StageC.coneFlow_isBarycentric
    (n : ℕ) (a : Vertex n) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (w : Vertex n → ℝ) (hw : IsBarycentric n w) :
    IsBarycentric n (StageC.coneFlow n a t w) := by
  constructor
  · intro v
    have hleft : 0 ≤ (1 - t) * w v :=
      mul_nonneg (sub_nonneg.mpr ht1) (hw.1 v)
    have hright : 0 ≤ t * barycentricVertex n a v :=
      mul_nonneg ht0 ((barycentricVertex_isBarycentric n a).1 v)
    change 0 ≤ (1 - t) * w v + t * barycentricVertex n a v
    linarith
  · change (∑ v, ((1 - t) * w v + t * barycentricVertex n a v)) = 1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hw.2, (barycentricVertex_isBarycentric n a).2]
    ring

/-- The only vertex the cone flow can add to the support is its apex. -/
theorem StageC.coneFlow_support_subset
    (n : ℕ) (a : Vertex n) (t : ℝ) (w : Vertex n → ℝ) :
    barycentricSupport n (StageC.coneFlow n a t w) ⊆
      insert a (barycentricSupport n w) := by
  intro v hv
  by_cases hva : v = a
  · subst v
    simp
  · apply Finset.mem_insert.mpr
    right
    apply (mem_barycentricSupport_iff n w v).2
    intro hwzero
    have hfzero : StageC.coneFlow n a t w v = 0 := by
      simp [StageC.coneFlow, barycentricVertex, hva, hwzero]
    exact (mem_barycentricSupport_iff n _ v).1 hv hfzero

/-- The cone contraction remains in the ACTUAL ridge complex realization. -/
theorem StageC.coneFlow_mem_realization
    (n : ℕ) (F R : Finset (Vertex n)) (hR : R.Nonempty)
    (a : Vertex n) (haF : a ∈ F) (haR : a ∉ R)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (w : Vertex n → ℝ)
    (hw : w ∈ barycentricRealization n (StageC.ridgeComplex n F R hR)) :
    StageC.coneFlow n a t w ∈
      barycentricRealization n (StageC.ridgeComplex n F R hR) := by
  let K := StageC.ridgeComplex n F R hR
  refine ⟨StageC.coneFlow_isBarycentric n a t ht0 ht1 w hw.1, ?_⟩
  have hlarge :
      K.IsFace
        (Set.insert a
          ((barycentricSupport n w) : Set (Vertex n))) :=
    StageC.ridgeComplex_is_cone
      n F R hR a haF haR _ hw.2
  apply K.downward_closed
    (Set.insert a
      ((barycentricSupport n w) : Set (Vertex n)))
    ((barycentricSupport n (StageC.coneFlow n a t w)) :
      Set (Vertex n))
  · intro v hv
    have hv' : v ∈ (insert a (barycentricSupport n w) : Set (Vertex n)) :=
      by
        exact_mod_cast (StageC.coneFlow_support_subset n a t w (by exact_mod_cast hv))
    exact hv'
  · exact hlarge


/-- Ambient continuity, in the project’s pi-topology. -/
theorem StageC.coneFlow_continuous (n : ℕ) (a : Vertex n) :
    Continuous (fun z : ℝ × (Vertex n → ℝ) =>
      StageC.coneFlow n a z.1 z.2) := by
  apply continuous_pi
  intro v
  simp only [StageC.coneFlow]
  fun_prop

@[simp] theorem StageC.coneFlow_zero
    (n : ℕ) (a : Vertex n) (w : Vertex n → ℝ) :
    StageC.coneFlow n a 0 w = w := by
  funext v
  simp [StageC.coneFlow]

@[simp] theorem StageC.coneFlow_one
    (n : ℕ) (a : Vertex n) (w : Vertex n → ℝ) :
    StageC.coneFlow n a 1 w = barycentricVertex n a := by
  funext v
  simp [StageC.coneFlow]

@[simp] theorem StageC.coneFlow_apex
    (n : ℕ) (a : Vertex n) (t : ℝ) :
    StageC.coneFlow n a t (barycentricVertex n a) =
      barycentricVertex n a := by
  funext v
  simp [StageC.coneFlow]
  ring

/-- The actual continuous contraction of the realized ridge union. -/
def StageC.ridgeConeHomotopy
    (n : ℕ) (F R : Finset (Vertex n)) (hR : R.Nonempty)
    (a : Vertex n) (haF : a ∈ F) (haR : a ∉ R) :
    Set.Icc (0 : ℝ) 1 × RealizedComplex n (StageC.ridgeComplex n F R hR) →
      RealizedComplex n (StageC.ridgeComplex n F R hR) :=
  fun z => ⟨StageC.coneFlow n a (z.1 : ℝ) z.2.1,
    StageC.coneFlow_mem_realization n F R hR a haF haR
      (z.1 : ℝ) z.1.property.1 z.1.property.2 z.2.1 z.2.2⟩

theorem StageC.ridgeConeHomotopy_continuous
    (n : ℕ) (F R : Finset (Vertex n)) (hR : R.Nonempty)
    (a : Vertex n) (haF : a ∈ F) (haR : a ∉ R) :
    Continuous (StageC.ridgeConeHomotopy n F R hR a haF haR) := by
  unfold StageC.ridgeConeHomotopy
  apply Continuous.subtype_mk
  have hargs : Continuous
      (fun z : Set.Icc (0 : ℝ) 1 ×
        RealizedComplex n (StageC.ridgeComplex n F R hR) =>
        ((z.1 : ℝ), (z.2.1 : Vertex n → ℝ))) := by
    fun_prop
  exact (StageC.coneFlow_continuous n a).comp hargs

/-- Explicit strong deformation retract onto the one-point space.
    This requires NO Hurewicz or Whitehead theorem. -/
noncomputable def StageC.ridgeConeStrongDeformation
    (n : ℕ) (F R : Finset (Vertex n)) (hR : R.Nonempty)
    (a : Vertex n) (haF : a ∈ F) (haR : a ∉ R) :
    StrongDeformationCertificate
      (RealizedComplex n (StageC.ridgeComplex n F R hR)) PUnit where
  inclusion := fun _ =>
    ⟨barycentricVertex n a,
      barycentricVertex_mem_realization n _ a
        (StageC.ridgeComplex_apex_face n F R hR a haF haR)⟩
  retraction := fun _ => PUnit.unit
  homotopy := StageC.ridgeConeHomotopy n F R hR a haF haR
  inclusion_continuous := continuous_const
  retraction_continuous := continuous_const
  homotopy_continuous :=
    StageC.ridgeConeHomotopy_continuous n F R hR a haF haR
  retract_left_inverse := by
    intro y
    cases y
    rfl
  homotopy_at_zero := by
    intro x
    apply Subtype.ext
    exact StageC.coneFlow_zero n a x.1
  homotopy_at_one := by
    intro x
    apply Subtype.ext
    exact StageC.coneFlow_one n a x.1
  homotopy_fixed := by
    intro t y
    cases y
    apply Subtype.ext
    exact StageC.coneFlow_apex n a (t : ℝ)

end MobiusTopology
