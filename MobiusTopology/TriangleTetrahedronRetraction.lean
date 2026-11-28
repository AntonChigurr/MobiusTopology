import MobiusTopology.ElementaryCollapseRetraction

/-!
# Free triangle--tetrahedron collapses in barycentric coordinates

This file constructs a strong deformation certificate for an elementary
collapse with free triangle `{a,b,c}` and tetrahedral coface `{a,b,c,d}`.

It complements `edgeTriangleStrongDeformation`. The explicit flow removes
`m = min (w a) (w b) (w c)` from each free-triangle coordinate and adds
`3*m` to the fourth vertex. At time one, at least one free coordinate
vanishes. Every point in the surviving realization stays fixed.

The intended theorem is non-vacuous: its only geometric hypotheses are the
specified elementary collapse pair and four distinct vertices.

No proof placeholders or new axioms are introduced in this module.
The file must be compiled with your Lean/Mathlib project; this source has
not been independently kernel-checked in the assistant's environment.
-/

namespace MobiusTopology

/-- The minimum of the three barycentric weights on the free face. -/
def triangleTetraMinimum (n : ℕ) (a b c : Vertex n)
    (w : Vertex n → ℝ) : ℝ :=
  min (min (w a) (w b)) (w c)

/-- Subtract the same quantity from the three free vertices, transfer
its total to the unique vertex outside the free triangle. -/
def triangleTetraFlow
    (n : ℕ) (a b c d : Vertex n) (t : ℝ)
    (w : Vertex n → ℝ) : Vertex n → ℝ :=
  fun v =>
    w v +
    (if v = a then -(t * triangleTetraMinimum n a b c w) else 0) +
    (if v = b then -(t * triangleTetraMinimum n a b c w) else 0) +
    (if v = c then -(t * triangleTetraMinimum n a b c w) else 0) +
    (if v = d then 3 * t * triangleTetraMinimum n a b c w else 0)

/-- The homotopy begins at the identity. -/
theorem triangleTetraFlow_zero
    (n : ℕ) (a b c d : Vertex n) (w : Vertex n → ℝ) :
    triangleTetraFlow n a b c d 0 w = w := by
  funext v
  simp [triangleTetraFlow]

/-- If the three-coordinate minimum vanishes, the point is fixed. -/
theorem triangleTetraFlow_fixed
    (n : ℕ) (a b c d : Vertex n)
    (t : ℝ) (w : Vertex n → ℝ)
    (hm : triangleTetraMinimum n a b c w = 0) :
    triangleTetraFlow n a b c d t w = w := by
  funext v
  simp [triangleTetraFlow, hm]

/-- Conservation of total barycentric mass (without any positivity premise). -/
theorem triangleTetraFlow_sum
    (n : ℕ) (a b c d : Vertex n)
    (t : ℝ) (w : Vertex n → ℝ) :
    (∑ v, triangleTetraFlow n a b c d t w v) = ∑ v, w v := by
  classical
  unfold triangleTetraFlow
  simp only [Finset.sum_add_distrib]
  simp
  ring

/-- The ambient flow is continuous jointly in time and coordinates. -/
theorem triangleTetraFlow_continuous
    (n : ℕ) (a b c d : Vertex n) :
    Continuous (fun z : ℝ × (Vertex n → ℝ) =>
      triangleTetraFlow n a b c d z.1 z.2) := by
  apply continuous_pi
  intro v
  change Continuous (fun z : ℝ × (Vertex n → ℝ) =>
    z.2 v +
      (if v = a then -(z.1 * min (min (z.2 a) (z.2 b)) (z.2 c)) else 0) +
      (if v = b then -(z.1 * min (min (z.2 a) (z.2 b)) (z.2 c)) else 0) +
      (if v = c then -(z.1 * min (min (z.2 a) (z.2 b)) (z.2 c)) else 0) +
      (if v = d then 3 * z.1 * min (min (z.2 a) (z.2 b)) (z.2 c) else 0))
  split_ifs <;> fun_prop

/-- A zero weight at vertex a forces the flow to be stationary. -/
theorem triangleTetraFlow_fixed_of_a_zero
    (n : ℕ) (a b c d : Vertex n)
    (t : ℝ) (w : Vertex n → ℝ)
    (ha : w a = 0) (hb : 0 ≤ w b) (hc : 0 ≤ w c) :
    triangleTetraFlow n a b c d t w = w := by
  apply triangleTetraFlow_fixed
  unfold triangleTetraMinimum
  have hab : min (w a) (w b) = 0 := by
    rw [ha]
    exact min_eq_left hb
  rw [hab]
  exact min_eq_left hc

/-- A zero weight at vertex b forces the flow to be stationary. -/
theorem triangleTetraFlow_fixed_of_b_zero
    (n : ℕ) (a b c d : Vertex n)
    (t : ℝ) (w : Vertex n → ℝ)
    (ha : 0 ≤ w a) (hb : w b = 0) (hc : 0 ≤ w c) :
    triangleTetraFlow n a b c d t w = w := by
  apply triangleTetraFlow_fixed
  unfold triangleTetraMinimum
  have hab : min (w a) (w b) = 0 := by
    rw [hb]
    exact min_eq_right ha
  rw [hab]
  exact min_eq_left hc

/-- A zero weight at vertex c forces the flow to be stationary. -/
theorem triangleTetraFlow_fixed_of_c_zero
    (n : ℕ) (a b c d : Vertex n)
    (t : ℝ) (w : Vertex n → ℝ)
    (ha : 0 ≤ w a) (hb : 0 ≤ w b) (hc : w c = 0) :
    triangleTetraFlow n a b c d t w = w := by
  apply triangleTetraFlow_fixed
  unfold triangleTetraMinimum
  rw [hc]
  exact min_eq_right (le_min ha hb)

/-- Nonnegative coordinates remain nonnegative on the unit time interval. -/
theorem triangleTetraFlow_nonneg
    (n : ℕ) (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (w : Vertex n → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∀ v, 0 ≤ triangleTetraFlow n a b c d t w v := by
  let m : ℝ := triangleTetraMinimum n a b c w
  have hm0 : 0 ≤ m := le_min (le_min (hw a) (hw b)) (hw c)
  have hma : m ≤ w a := (min_le_left _ _).trans (min_le_left _ _)
  have hmb : m ≤ w b := (min_le_left _ _).trans (min_le_right _ _)
  have hmc : m ≤ w c := min_le_right _ _
  have htm : t * m ≤ m := by
    have hh : 0 ≤ (1 - t) * m :=
      mul_nonneg (sub_nonneg.mpr ht1) hm0
    nlinarith
  intro v
  by_cases hva : v = a
  · subst v
    have hpos : 0 ≤ w a - t * m := by linarith
    simpa [triangleTetraFlow, m, hab, hac, had, sub_eq_add_neg] using hpos
  · by_cases hvb : v = b
    · subst v
      have hpos : 0 ≤ w b - t * m := by linarith
      simpa [triangleTetraFlow, m, hab.symm, hbc, hbd,
        sub_eq_add_neg] using hpos
    · by_cases hvc : v = c
      · subst v
        have hpos : 0 ≤ w c - t * m := by linarith
        simpa [triangleTetraFlow, m, hac.symm, hbc.symm, hcd,
          sub_eq_add_neg] using hpos
      · by_cases hvd : v = d
        · subst v
          have hpos : 0 ≤ w d + 3 * t * m := by
            nlinarith [hw d, mul_nonneg ht0 hm0]
          simpa [triangleTetraFlow, m, had.symm, hbd.symm,
            hcd.symm] using hpos
        · simpa [triangleTetraFlow, hva, hvb, hvc, hvd] using hw v

/-- The homotopy preserves the barycentric normalization constraints. -/
theorem triangleTetraFlow_isBarycentric
    (n : ℕ) (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (w : Vertex n → ℝ) (hw : IsBarycentric n w) :
    IsBarycentric n (triangleTetraFlow n a b c d t w) := by
  constructor
  · exact triangleTetraFlow_nonneg n a b c d hab hac had hbc hbd hcd
      t ht0 ht1 w hw.1
  · rw [triangleTetraFlow_sum]
    exact hw.2

/-- Every coordinate outside the four tetrahedron vertices is unchanged. -/
theorem triangleTetraFlow_apply_outside
    (n : ℕ) (a b c d v : Vertex n)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d)
    (t : ℝ) (w : Vertex n → ℝ) :
    triangleTetraFlow n a b c d t w v = w v := by
  simp [triangleTetraFlow, hva, hvb, hvc, hvd]

/-- Flow support stays inside the tetrahedron whenever the initial
support was contained there. -/
theorem triangleTetraFlow_support_subset
    (n : ℕ) (a b c d : Vertex n)
    (t : ℝ) (w : Vertex n → ℝ)
    (h : barycentricSupport n w ⊆ ({a,b,c,d} : Finset (Vertex n))) :
    barycentricSupport n (triangleTetraFlow n a b c d t w) ⊆
      ({a,b,c,d} : Finset (Vertex n)) := by
  intro v hv
  by_contra hnot
  have hva : v ≠ a := by
    intro hEq
    subst v
    exact hnot (by simp)
  have hvb : v ≠ b := by
    intro hEq
    subst v
    exact hnot (by simp)
  have hvc : v ≠ c := by
    intro hEq
    subst v
    exact hnot (by simp)
  have hvd : v ≠ d := by
    intro hEq
    subst v
    exact hnot (by simp)
  have hw0 : w v = 0 := by
    by_contra hwne
    exact hnot (h ((mem_barycentricSupport_iff n w v).2 hwne))
  have hf0 : triangleTetraFlow n a b c d t w v = 0 := by
    rw [triangleTetraFlow_apply_outside n a b c d v hva hvb hvc hvd]
    exact hw0
  exact (mem_barycentricSupport_iff n _ v).1 hv hf0

/-- All three nonzero free-triangle coordinates force the free triangle
to be a face of the support. -/
private theorem free_triangle_subset_support
    (n : ℕ) (a b c : Vertex n) (w : Vertex n → ℝ)
    (ha : w a ≠ 0) (hb : w b ≠ 0) (hc : w c ≠ 0) :
    ({a,b,c} : Finset (Vertex n)) ⊆ barycentricSupport n w := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h | h | h
  · subst v
    exact (mem_barycentricSupport_iff n w a).2 ha
  · subst v
    exact (mem_barycentricSupport_iff n w b).2 hb
  · subst v
    exact (mem_barycentricSupport_iff n w c).2 hc

/-- The flow remains inside the original complex at all times. -/
theorem triangleTetraFlow_mem_realization
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hσ : σ = {a,b,c}) (hτ : τ = {a,b,c,d})
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (w : Vertex n → ℝ)
    (hw : w ∈ barycentricRealization n K) :
    triangleTetraFlow n a b c d t w ∈ barycentricRealization n K := by
  have hbar : IsBarycentric n (triangleTetraFlow n a b c d t w) :=
    triangleTetraFlow_isBarycentric n a b c d hab hac had hbc hbd hcd
      t ht0 ht1 w hw.1
  refine ⟨hbar, ?_⟩
  by_cases ha : w a = 0
  · rw [triangleTetraFlow_fixed_of_a_zero n a b c d t w ha
        (hw.1.1 b) (hw.1.1 c)]
    exact hw.2
  by_cases hb : w b = 0
  · rw [triangleTetraFlow_fixed_of_b_zero n a b c d t w
        (hw.1.1 a) hb (hw.1.1 c)]
    exact hw.2
  by_cases hc : w c = 0
  · rw [triangleTetraFlow_fixed_of_c_zero n a b c d t w
        (hw.1.1 a) (hw.1.1 b) hc]
    exact hw.2
  have hfree : σ ⊆ barycentricSupport n w := by
    rw [hσ]
    exact free_triangle_subset_support n a b c w ha hb hc
  have hcontained : barycentricSupport n w ⊆ τ := by
    rcases free_pair_support_cases n K σ τ hp w hw hfree with hs | ht
    · rw [hs]
      exact hp.2.2.2.1.subset
    · simpa only [ht] using (show τ ⊆ τ from fun _ hv => hv)
  have hnew : barycentricSupport n (triangleTetraFlow n a b c d t w) ⊆
      ({a,b,c,d} : Finset (Vertex n)) :=
    triangleTetraFlow_support_subset n a b c d t w (by
      rw [←hτ]
      exact hcontained)
  apply K.downward_closed
      (τ : Set (Vertex n))
      ((barycentricSupport n (triangleTetraFlow n a b c d t w)) : Set (Vertex n))
  · rw [hτ]
    exact hnew
  · exact hp.2.1

/-- At time one at least one of the three free-triangle weights vanishes. -/
theorem triangleTetraFlow_one_coordinate_zero
    (n : ℕ) (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (w : Vertex n → ℝ) :
    triangleTetraFlow n a b c d 1 w a = 0 ∨
    triangleTetraFlow n a b c d 1 w b = 0 ∨
    triangleTetraFlow n a b c d 1 w c = 0 := by
  rcases le_total (min (w a) (w b)) (w c) with hmin | hmin
  · rcases le_total (w a) (w b) with hab' | hba'
    · left
      have hac' : w a ≤ w c := by
        calc
          w a = min (w a) (w b) := (min_eq_left hab').symm
          _ ≤ w c := hmin
      have hm : triangleTetraMinimum n a b c w = w a := by
        simp [triangleTetraMinimum, min_eq_left hab', min_eq_left hac']
      simp [triangleTetraFlow, hab, hac, had, hm]
    · right
      left
      have hbc' : w b ≤ w c := by
        calc
          w b = min (w a) (w b) := (min_eq_right hba').symm
          _ ≤ w c := hmin
      have hm : triangleTetraMinimum n a b c w = w b := by
        simp [triangleTetraMinimum, min_eq_right hba', min_eq_left hbc']
      simp [triangleTetraFlow, hab.symm, hbc, hbd, hm]
  · right
    right
    have hm : triangleTetraMinimum n a b c w = w c := by
      exact min_eq_right hmin
    simp [triangleTetraFlow, hac.symm, hbc.symm, hcd, hm]

/-- At time one the removed free triangle is no longer entirely
contained in the support. -/
theorem triangleTetraFlow_one_free_triangle_missing
    (n : ℕ) (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (w : Vertex n → ℝ) :
    ¬ ({a,b,c} : Finset (Vertex n)) ⊆
        barycentricSupport n (triangleTetraFlow n a b c d 1 w) := by
  intro hs
  rcases triangleTetraFlow_one_coordinate_zero n a b c d hab hac had hbc hbd hcd w
      with ha | hb | hc
  · exact (mem_barycentricSupport_iff n _ a).1 (hs (by simp)) ha
  · exact (mem_barycentricSupport_iff n _ b).1 (hs (by simp)) hb
  · exact (mem_barycentricSupport_iff n _ c).1 (hs (by simp)) hc

/-- Time-one flow lies in the collapsed geometric realization. -/
theorem triangleTetraFlow_one_mem_collapsed
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hσ : σ = {a,b,c}) (hτ : τ = {a,b,c,d})
    (w : Vertex n → ℝ)
    (hw : w ∈ barycentricRealization n K) :
    triangleTetraFlow n a b c d 1 w ∈
      barycentricRealization n (collapsedComplex n K σ τ hp) := by
  apply (mem_collapsed_realization_iff n K σ τ hp _).2
  have hinside := triangleTetraFlow_mem_realization n K σ τ hp
    a b c d hab hac had hbc hbd hcd hσ hτ 1 (by norm_num) (by norm_num) w hw
  have hmissing := triangleTetraFlow_one_free_triangle_missing n a b c d
    hab hac had hbc hbd hcd w
  refine ⟨hinside, ?_, ?_⟩
  · intro heq
    apply hmissing
    simpa only [heq, hσ] using
      (show ({a,b,c} : Finset (Vertex n)) ⊆ {a,b,c} from fun _ hv => hv)
  · intro heq
    apply hmissing
    rw [heq]
    have hsubset : σ ⊆ τ := hp.2.2.2.1.subset
    simpa only [hσ] using hsubset

/-- All points in the surviving complex remain fixed at every time. -/
theorem triangleTetraFlow_fixed_on_collapsed
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c d : Vertex n)
    (hσ : σ = {a,b,c})
    (t : ℝ) (w : Vertex n → ℝ)
    (hw : w ∈ barycentricRealization n (collapsedComplex n K σ τ hp)) :
    triangleTetraFlow n a b c d t w = w := by
  have hmem := (mem_collapsed_realization_iff n K σ τ hp w).1 hw
  by_cases ha : w a = 0
  · exact triangleTetraFlow_fixed_of_a_zero n a b c d t w ha
      (hmem.1.1.1 b) (hmem.1.1.1 c)
  by_cases hb : w b = 0
  · exact triangleTetraFlow_fixed_of_b_zero n a b c d t w
      (hmem.1.1.1 a) hb (hmem.1.1.1 c)
  by_cases hc : w c = 0
  · exact triangleTetraFlow_fixed_of_c_zero n a b c d t w
      (hmem.1.1.1 a) (hmem.1.1.1 b) hc
  have hfree : σ ⊆ barycentricSupport n w := by
    rw [hσ]
    exact free_triangle_subset_support n a b c w ha hb hc
  rcases free_pair_support_cases n K σ τ hp w hmem.1 hfree with hs | ht
  · exact False.elim (hmem.2.1 hs)
  · exact False.elim (hmem.2.2 ht)

/-- Continuous deformation in the geometric realization of K. -/
def triangleTetraDeformation
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hσ : σ = {a,b,c}) (hτ : τ = {a,b,c,d}) :
    Set.Icc (0 : ℝ) 1 × RealizedComplex n K → RealizedComplex n K :=
  fun z => ⟨triangleTetraFlow n a b c d (z.1 : ℝ) z.2.1,
    triangleTetraFlow_mem_realization n K σ τ hp a b c d
      hab hac had hbc hbd hcd hσ hτ z.1 z.1.property.1 z.1.property.2
      z.2.1 z.2.2⟩

/-- The deformation is continuous in space and time. -/
theorem triangleTetraDeformation_continuous
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hσ : σ = {a,b,c}) (hτ : τ = {a,b,c,d}) :
    Continuous (triangleTetraDeformation n K σ τ hp a b c d
      hab hac had hbc hbd hcd hσ hτ) := by
  unfold triangleTetraDeformation
  apply Continuous.subtype_mk
  have hargs : Continuous (fun z : Set.Icc (0 : ℝ) 1 × RealizedComplex n K =>
      ((z.1 : ℝ), (z.2.1 : Vertex n → ℝ))) := by
    fun_prop
  exact (triangleTetraFlow_continuous n a b c d).comp hargs

/-- The endpoint map is target-valued, not merely an ambient function. -/
def triangleTetraRetraction
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hσ : σ = {a,b,c}) (hτ : τ = {a,b,c,d}) :
    RealizedComplex n K → RealizedComplex n (collapsedComplex n K σ τ hp) :=
  fun w => ⟨triangleTetraFlow n a b c d 1 w.1,
    triangleTetraFlow_one_mem_collapsed n K σ τ hp a b c d
      hab hac had hbc hbd hcd hσ hτ w.1 w.2⟩

/-- The endpoint retraction is continuous. -/
theorem triangleTetraRetraction_continuous
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hσ : σ = {a,b,c}) (hτ : τ = {a,b,c,d}) :
    Continuous (triangleTetraRetraction n K σ τ hp a b c d
      hab hac had hbc hbd hcd hσ hτ) := by
  unfold triangleTetraRetraction
  apply Continuous.subtype_mk
  have hargs : Continuous (fun w : RealizedComplex n K =>
      ((1 : ℝ), (w.1 : Vertex n → ℝ))) := by
    fun_prop
  exact (triangleTetraFlow_continuous n a b c d).comp hargs

/-- Strong deformation retraction for a genuine free triangle--tetrahedron
pair. The inclusion is the already-verified general subcomplex inclusion. -/
noncomputable def triangleTetraStrongDeformation
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hσ : σ = {a,b,c}) (hτ : τ = {a,b,c,d}) :
    StrongDeformationCertificate (RealizedComplex n K)
      (RealizedComplex n (collapsedComplex n K σ τ hp)) where
  inclusion := edgeTriangleInclusion n K σ τ hp
  retraction := triangleTetraRetraction n K σ τ hp a b c d
    hab hac had hbc hbd hcd hσ hτ
  homotopy := triangleTetraDeformation n K σ τ hp a b c d
    hab hac had hbc hbd hcd hσ hτ
  inclusion_continuous := edgeTriangleInclusion_continuous n K σ τ hp
  retraction_continuous := triangleTetraRetraction_continuous n K σ τ hp
    a b c d hab hac had hbc hbd hcd hσ hτ
  homotopy_continuous := triangleTetraDeformation_continuous n K σ τ hp
    a b c d hab hac had hbc hbd hcd hσ hτ
  retract_left_inverse := by
    intro y
    apply Subtype.ext
    change triangleTetraFlow n a b c d 1 y.1 = y.1
    exact triangleTetraFlow_fixed_on_collapsed n K σ τ hp
      a b c d hσ 1 y.1 y.2
  homotopy_at_zero := by
    intro x
    apply Subtype.ext
    change triangleTetraFlow n a b c d 0 x.1 = x.1
    exact triangleTetraFlow_zero n a b c d x.1
  homotopy_at_one := by
    intro x
    apply Subtype.ext
    rfl
  homotopy_fixed := by
    intro t y
    apply Subtype.ext
    change triangleTetraFlow n a b c d (t : ℝ) y.1 = y.1
    exact triangleTetraFlow_fixed_on_collapsed n K σ τ hp
      a b c d hσ t y.1 y.2

#print axioms triangleTetraFlow_one_mem_collapsed
#print axioms triangleTetraFlow_fixed_on_collapsed
#print axioms triangleTetraStrongDeformation

end MobiusTopology
