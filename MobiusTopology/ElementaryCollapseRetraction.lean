import MobiusTopology.GeometricRealization

/-!
# Edge–triangle elementary collapses as strong deformation retracts

This module uses the barycentric flow `edgeTriangleFlow` constructed in
`GeometricRealization.lean`.  No finite-case computations are used.

Scope: a genuine elementary collapse with free edge `{a,b}` and coface
`{a,b,c}`.  Collapses with a free *triangle* and a tetrahedral coface
require a separate higher-dimensional deformation construction.

The final certificate explicitly contains continuous inclusion, retraction,
and homotopy maps and verifies the endpoint and relative-fix conditions.
-/

namespace MobiusTopology

private theorem edgeTriangle_mem_support
    (n : ℕ) (w : Vertex n → ℝ)
    (v : Vertex n) (hv : w v ≠ 0) :
    v ∈ barycentricSupport n w :=
  (mem_barycentricSupport_iff n w v).2 hv

/-- Coordinates away from the three distinguished vertices never move. -/
theorem edgeTriangleFlow_apply_outside
    (n : ℕ) (a b c v : Vertex n)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
    (t : ℝ) (w : Vertex n → ℝ) :
    edgeTriangleFlow n a b c t w v = w v := by
  simp [edgeTriangleFlow, hva, hvb, hvc]

/-- The flow cannot create support outside the coface triangle. -/
theorem edgeTriangleFlow_support_subset
    (n : ℕ) (a b c : Vertex n)
    (t : ℝ) (w : Vertex n → ℝ)
    (h : barycentricSupport n w ⊆ ({a,b,c} : Finset (Vertex n))) :
    barycentricSupport n (edgeTriangleFlow n a b c t w) ⊆
      ({a,b,c} : Finset (Vertex n)) := by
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
  have hw0 : w v = 0 := by
    by_contra hwne
    exact hnot (h (edgeTriangle_mem_support n w v hwne))
  have hf0 : edgeTriangleFlow n a b c t w v = 0 := by
    rw [edgeTriangleFlow_apply_outside n a b c v hva hvb hvc]
    exact hw0
  exact (mem_barycentricSupport_iff n _ v).1 hv hf0

/-- If both endpoint weights are nonzero, the free edge lies in the support. -/
private theorem free_edge_subset_support
    (n : ℕ) (a b : Vertex n) (w : Vertex n → ℝ)
    (ha : w a ≠ 0) (hb : w b ≠ 0) :
    ({a,b} : Finset (Vertex n)) ⊆ barycentricSupport n w := by
  intro v hv
  rcases Finset.mem_insert.mp hv with h | h
  · subst v
    exact edgeTriangle_mem_support n w a ha
  · have hEq : v = b := Finset.mem_singleton.mp h
    subst v
    exact edgeTriangle_mem_support n w b hb

/-- The explicit deformation remains in the original realized complex.
The free-edge uniqueness hypothesis rules out all other cofaces. -/
theorem edgeTriangleFlow_mem_realization
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hσ : σ = {a,b}) (hτ : τ = {a,b,c})
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (w : Vertex n → ℝ)
    (hw : w ∈ barycentricRealization n K) :
    edgeTriangleFlow n a b c t w ∈ barycentricRealization n K := by
  have hbar : IsBarycentric n (edgeTriangleFlow n a b c t w) :=
    edgeTriangleFlow_isBarycentric n a b c hab hac hbc t ht0 ht1 w hw.1
  refine ⟨hbar, ?_⟩
  by_cases ha : w a = 0
  · rw [edgeTriangleFlow_fixed_of_left_zero n a b c t w ha (hw.1.1 b)]
    exact hw.2
  by_cases hb : w b = 0
  · rw [edgeTriangleFlow_fixed_of_right_zero n a b c t w (hw.1.1 a) hb]
    exact hw.2
  have hfree : σ ⊆ barycentricSupport n w := by
    rw [hσ]
    exact free_edge_subset_support n a b w ha hb
  have hcontained : barycentricSupport n w ⊆ τ := by
    rcases free_pair_support_cases n K σ τ hp w hw hfree with hs | ht
    · rw [hs]
      exact hp.2.2.2.1.subset
    · simpa only [ht] using (show τ ⊆ τ from fun _ hv => hv)
  have htriangle : barycentricSupport n w ⊆
      ({a,b,c} : Finset (Vertex n)) := by
    rw [← hτ]
    exact hcontained
  have hnew : barycentricSupport n (edgeTriangleFlow n a b c t w) ⊆
      ({a,b,c} : Finset (Vertex n)) :=
    edgeTriangleFlow_support_subset n a b c t w htriangle
  apply K.downward_closed
      (τ : Set (Vertex n))
      ((barycentricSupport n (edgeTriangleFlow n a b c t w)) : Set (Vertex n))
  · rw [hτ]
    exact hnew
  · exact hp.2.1

/-- At time one at least one endpoint of the removed edge has zero mass. -/
theorem edgeTriangleFlow_one_endpoint_zero
    (n : ℕ) (a b c : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (w : Vertex n → ℝ) :
    edgeTriangleFlow n a b c 1 w a = 0 ∨
    edgeTriangleFlow n a b c 1 w b = 0 := by
  rcases le_total (w a) (w b) with h | h
  · left
    simp [edgeTriangleFlow, hab, hac, min_eq_left h]
  · right
    simp [edgeTriangleFlow, hab.symm, hbc, min_eq_right h]

/-- The final-time point no longer contains the deleted free edge. -/
theorem edgeTriangleFlow_one_free_edge_missing
    (n : ℕ) (a b c : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (w : Vertex n → ℝ) :
    ¬ ({a,b} : Finset (Vertex n)) ⊆
      barycentricSupport n (edgeTriangleFlow n a b c 1 w) := by
  intro hsubset
  rcases edgeTriangleFlow_one_endpoint_zero n a b c hab hac hbc w with ha | hb
  · have hmem : a ∈ barycentricSupport n
        (edgeTriangleFlow n a b c 1 w) := hsubset (by simp)
    exact (mem_barycentricSupport_iff n _ a).1 hmem ha
  · have hmem : b ∈ barycentricSupport n
        (edgeTriangleFlow n a b c 1 w) := hsubset (by simp)
    exact (mem_barycentricSupport_iff n _ b).1 hmem hb

/-- The time-one deformation lands in the **actual collapsed realization**.
This conclusion uses both deleted-face exclusions, not just normalization. -/
theorem edgeTriangleFlow_one_mem_collapsed
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hσ : σ = {a,b}) (hτ : τ = {a,b,c})
    (w : Vertex n → ℝ)
    (hw : w ∈ barycentricRealization n K) :
    edgeTriangleFlow n a b c 1 w ∈
      barycentricRealization n (collapsedComplex n K σ τ hp) := by
  apply (mem_collapsed_realization_iff n K σ τ hp _).2
  have hinside := edgeTriangleFlow_mem_realization n K σ τ hp
      a b c hab hac hbc hσ hτ 1 (by norm_num) (by norm_num) w hw
  have hmissing := edgeTriangleFlow_one_free_edge_missing n a b c hab hac hbc w
  refine ⟨hinside, ?_, ?_⟩
  · intro heq
    apply hmissing
    simpa only [heq, hσ] using
      (show ({a,b} : Finset (Vertex n)) ⊆ {a,b} from fun _ hv => hv)
  · intro heq
    apply hmissing
    rw [heq]
    have hsubset : σ ⊆ τ := hp.2.2.2.1.subset
    simpa only [hσ] using hsubset

/-- A point already in the surviving complex is fixed at all times.
The proof crucially uses the uniqueness clause of the free pair. -/
theorem edgeTriangleFlow_fixed_on_collapsed
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c : Vertex n)
    (hσ : σ = {a,b})
    (t : ℝ) (w : Vertex n → ℝ)
    (hw : w ∈ barycentricRealization n (collapsedComplex n K σ τ hp)) :
    edgeTriangleFlow n a b c t w = w := by
  have hmem := (mem_collapsed_realization_iff n K σ τ hp w).1 hw
  by_cases ha : w a = 0
  · exact edgeTriangleFlow_fixed_of_left_zero n a b c t w ha (hmem.1.1.1 b)
  by_cases hb : w b = 0
  · exact edgeTriangleFlow_fixed_of_right_zero n a b c t w (hmem.1.1.1 a) hb
  have hfree : σ ⊆ barycentricSupport n w := by
    rw [hσ]
    exact free_edge_subset_support n a b w ha hb
  rcases free_pair_support_cases n K σ τ hp w hmem.1 hfree with hs | ht
  · exact False.elim (hmem.2.1 hs)
  · exact False.elim (hmem.2.2 ht)

/-- Inclusion of the surviving realization into the original space. -/
def edgeTriangleInclusion
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) :
    RealizedComplex n (collapsedComplex n K σ τ hp) → RealizedComplex n K :=
  fun w => ⟨w.1, collapsed_realization_subset n K σ τ hp w.2⟩

theorem edgeTriangleInclusion_continuous
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) :
    Continuous (edgeTriangleInclusion n K σ τ hp) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val

/-- Continuous deformation in the original realized complex. -/
def edgeTriangleDeformation
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hσ : σ = {a,b}) (hτ : τ = {a,b,c}) :
    Set.Icc (0 : ℝ) 1 × RealizedComplex n K → RealizedComplex n K :=
  fun z => ⟨edgeTriangleFlow n a b c (z.1 : ℝ) z.2.1,
    edgeTriangleFlow_mem_realization n K σ τ hp a b c hab hac hbc
      hσ hτ z.1 z.1.property.1 z.1.property.2 z.2.1 z.2.2⟩

theorem edgeTriangleDeformation_continuous
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hσ : σ = {a,b}) (hτ : τ = {a,b,c}) :
    Continuous (edgeTriangleDeformation n K σ τ hp a b c hab hac hbc hσ hτ) := by
  unfold edgeTriangleDeformation
  apply Continuous.subtype_mk
  have hargs : Continuous (fun z : Set.Icc (0 : ℝ) 1 × RealizedComplex n K =>
      ((z.1 : ℝ), (z.2.1 : Vertex n → ℝ))) := by
    fun_prop
  exact (edgeTriangleFlow_continuous n a b c).comp hargs

/-- Genuine target-valued retraction: the image lies in the smaller complex. -/
def edgeTriangleRetraction
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hσ : σ = {a,b}) (hτ : τ = {a,b,c}) :
    RealizedComplex n K → RealizedComplex n (collapsedComplex n K σ τ hp) :=
  fun w => ⟨edgeTriangleFlow n a b c 1 w.1,
    edgeTriangleFlow_one_mem_collapsed n K σ τ hp a b c hab hac hbc
      hσ hτ w.1 w.2⟩

theorem edgeTriangleRetraction_continuous
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hσ : σ = {a,b}) (hτ : τ = {a,b,c}) :
    Continuous (edgeTriangleRetraction n K σ τ hp a b c hab hac hbc hσ hτ) := by
  unfold edgeTriangleRetraction
  apply Continuous.subtype_mk
  have hargs : Continuous (fun w : RealizedComplex n K =>
      ((1 : ℝ), (w.1 : Vertex n → ℝ))) := by
    fun_prop
  exact (edgeTriangleFlow_continuous n a b c).comp hargs

/-- Explicit topological strong deformation retraction certificate.
The terms here are **functions between actual topological spaces**, not
just an equality of Euler characteristics or Betti numbers. -/
structure StrongDeformationCertificate
    (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  inclusion : Y → X
  retraction : X → Y
  homotopy : Set.Icc (0 : ℝ) 1 × X → X
  inclusion_continuous : Continuous inclusion
  retraction_continuous : Continuous retraction
  homotopy_continuous : Continuous homotopy
  retract_left_inverse : ∀ y : Y, retraction (inclusion y) = y
  homotopy_at_zero : ∀ x : X, homotopy (⟨0, by norm_num⟩, x) = x
  homotopy_at_one : ∀ x : X, homotopy (⟨1, by norm_num⟩, x) = inclusion (retraction x)
  homotopy_fixed : ∀ (t : Set.Icc (0 : ℝ) 1) (y : Y),
    homotopy (t, inclusion y) = inclusion y

/-- **Strong deformation retract of a genuine free edge–triangle collapse.**
No additional topological or continuity assumptions are required. -/
noncomputable def edgeTriangleStrongDeformation
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hσ : σ = {a,b}) (hτ : τ = {a,b,c}) :
    StrongDeformationCertificate (RealizedComplex n K)
      (RealizedComplex n (collapsedComplex n K σ τ hp)) where
  inclusion := edgeTriangleInclusion n K σ τ hp
  retraction := edgeTriangleRetraction n K σ τ hp a b c hab hac hbc hσ hτ
  homotopy := edgeTriangleDeformation n K σ τ hp a b c hab hac hbc hσ hτ
  inclusion_continuous := edgeTriangleInclusion_continuous n K σ τ hp
  retraction_continuous :=
    edgeTriangleRetraction_continuous n K σ τ hp a b c hab hac hbc hσ hτ
  homotopy_continuous :=
    edgeTriangleDeformation_continuous n K σ τ hp a b c hab hac hbc hσ hτ
  retract_left_inverse := by
    intro y
    apply Subtype.ext
    change edgeTriangleFlow n a b c 1 y.1 = y.1
    exact edgeTriangleFlow_fixed_on_collapsed n K σ τ hp a b c hσ 1 y.1 y.2
  homotopy_at_zero := by
    intro x
    apply Subtype.ext
    change edgeTriangleFlow n a b c 0 x.1 = x.1
    exact edgeTriangleFlow_zero n a b c x.1
  homotopy_at_one := by
    intro x
    apply Subtype.ext
    rfl
  homotopy_fixed := by
    intro t y
    apply Subtype.ext
    change edgeTriangleFlow n a b c (t : ℝ) y.1 = y.1
    exact edgeTriangleFlow_fixed_on_collapsed n K σ τ hp a b c hσ t y.1 y.2

#print axioms edgeTriangleFlow_one_mem_collapsed
#print axioms edgeTriangleFlow_fixed_on_collapsed
#print axioms edgeTriangleStrongDeformation

end MobiusTopology
