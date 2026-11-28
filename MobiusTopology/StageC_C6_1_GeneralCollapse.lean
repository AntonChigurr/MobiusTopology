import MobiusTopology.StageC_C5Final
import MobiusTopology.StageC_FacetAttachmentDeformation
import MobiusTopology.CollapseChainHomotopyEquiv

/-! General-dimensional geometric collapse. No dimension bound on the pair.
The second leg of C5 is realized here; the dual expansion leg still requires
transport to actual removable pairs. Compilation not tested locally. -/
namespace MobiusTopology
namespace StageC

open scoped BigOperators

private theorem c61_flow_mass (n : ℕ) (R : Finset (Vertex n))
    (hR : R.Nonempty) (a : Vertex n) (ha : a ∉ R)
    (t : ℝ) (w : Vertex n → ℝ) :
    (∑ v, facetAttachFlow n R hR a t w v) = ∑ v, w v := by
  classical
  let m := facetRidgeMin n R hR w
  have hpoint (v : Vertex n) :
      facetAttachFlow n R hR a t w v =
        w v + (if v = a then t * (R.card : ℝ) * m else 0) -
          (if v ∈ R then t * m else 0) := by
    by_cases hv : v = a
    · subst v
      simp [facetAttachFlow, ha, m]
    · by_cases hr : v ∈ R <;> simp [facetAttachFlow, hv, hr, m]
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum : (∑ v : Vertex n, if v ∈ R then t * m else 0) =
      (R.card : ℝ) * (t * m) := by
    rw [← Finset.sum_filter]
    simp
  rw [hsum]
  simp <;> ring

private theorem c61_apex {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) :
    ∃ a : Vertex n, a ∉ p.lower ∧ p.upper = insert a p.lower := by
  classical
  have hc : (p.upper \ p.lower).card = 1 := by
    rw [Finset.card_sdiff_of_subset p.lower_subset_upper, p.upper_card]
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  have ham : a ∈ p.upper \ p.lower := by rw [ha]; simp
  refine ⟨a, (Finset.mem_sdiff.mp ham).2, ?_⟩
  ext v
  constructor
  · intro hv
    by_cases hl : v ∈ p.lower
    · exact Finset.mem_insert_of_mem hl
    · have hmem : v ∈ p.upper \ p.lower := Finset.mem_sdiff.mpr ⟨hv, hl⟩
      rw [ha] at hmem
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hmem))
  · intro hv
    rcases Finset.mem_insert.mp hv with h | h
    · subst v
      exact (Finset.mem_sdiff.mp ham).1
    · exact p.lower_subset_upper h

private theorem c61_no_lower {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) (w : Vertex n → ℝ)
    (hw : w ∈ barycentricRealization n p.after) :
    ¬ p.lower ⊆ barycentricSupport n w := by
  intro h
  rcases p.cofaces_only _ hw.2.1 (by intro v hv; exact h hv) with hs | hs
  · exact hw.2.2.2 hs
  · exact hw.2.2.1 hs

private theorem c61_fixed {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) (a : Vertex n) (t : ℝ)
    (w : Vertex n → ℝ) (hw : IsBarycentric n w)
    (h : ¬ p.lower ⊆ barycentricSupport n w) :
    facetAttachFlow n p.lower p.lower_nonempty a t w = w := by
  classical
  apply facetAttachFlow_fixed_on_ridges n p.lower p.lower_nonempty a t w hw
  by_contra hn
  apply h
  intro v hv
  apply (mem_barycentricSupport_iff n w v).2
  intro hz
  exact hn ⟨v, hv, hz⟩

private theorem c61_inside {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) (a : Vertex n) (ha : a ∉ p.lower)
    (hu : p.upper = insert a p.lower)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (w : Vertex n → ℝ) (hw : w ∈ barycentricRealization n K) :
    facetAttachFlow n p.lower p.lower_nonempty a t w ∈
      barycentricRealization n K := by
  classical
  by_cases h : p.lower ⊆ barycentricSupport n w
  · have hs : barycentricSupport n w ⊆ p.upper := by
      rcases p.cofaces_only _ hw.2 (by intro v hv; exact h hv) with he | he
      · intro v hv
        have hv' : v ∈ (p.lower : Set (Vertex n)) := he ▸ hv
        exact p.lower_subset_upper hv'
      · intro v hv
        exact (show v ∈ (p.upper : Set (Vertex n)) from he ▸ hv)
    refine ⟨⟨facetAttachFlow_nonneg n p.lower p.lower_nonempty a t ht0 ht1 w hw.1.1, ?_⟩, ?_⟩
    · rw [c61_flow_mass n p.lower p.lower_nonempty a ha, hw.1.2]
    · apply K.downward_closed (p.upper : Set (Vertex n)) _ _ p.upper_face
      intro v hv
      by_contra hn
      have hz : w v = 0 := by
        by_contra hne
        exact hn (hs ((mem_barycentricSupport_iff n w v).2 hne))
      have ham : a ∈ p.upper := by rw [hu]; simp
      exact (mem_barycentricSupport_iff n _ v).1 hv
        (facetAttachFlow_zero_outside n p.upper p.lower p.lower_nonempty
          p.lower_subset_upper a ham t w v hn hz)
  · rw [c61_fixed p a t w hw.1 h]
    exact hw

private theorem c61_endpoint {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) (a : Vertex n) (ha : a ∉ p.lower)
    (hu : p.upper = insert a p.lower)
    (w : Vertex n → ℝ) (hw : w ∈ barycentricRealization n K) :
    facetAttachFlow n p.lower p.lower_nonempty a 1 w ∈
      barycentricRealization n p.after := by
  have hi := c61_inside p a ha hu 1 (by norm_num) (by norm_num) w hw
  obtain ⟨v, hv, hz⟩ := facetAttachFlow_one_has_zero_ridge n p.lower p.lower_nonempty a ha w
  have hn : ¬ p.lower ⊆ barycentricSupport n (facetAttachFlow n p.lower p.lower_nonempty a 1 w) := by
    intro h
    exact (mem_barycentricSupport_iff n _ v).1 (h hv) hz
  refine ⟨hi.1, hi.2, ?_, ?_⟩
  · intro he
    apply hn
    intro x hx
    have hx' : x ∈ (p.upper : Set (Vertex n)) := p.lower_subset_upper hx
    have hm : x ∈ (barycentricSupport n (facetAttachFlow n p.lower p.lower_nonempty a 1 w) : Set (Vertex n)) :=
      he.symm ▸ hx'
    exact hm
  · intro he
    apply hn
    intro x hx
    have hx' : x ∈ (p.lower : Set (Vertex n)) := hx
    have hm : x ∈ (barycentricSupport n (facetAttachFlow n p.lower p.lower_nonempty a 1 w) : Set (Vertex n)) :=
      he.symm ▸ hx'
    exact hm

noncomputable def c61_general_deformation {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) (a : Vertex n) (ha : a ∉ p.lower)
    (hu : p.upper = insert a p.lower) :
    StrongDeformationCertificate (RealizedComplex n K) (RealizedComplex n p.after) where
  inclusion := fun y => ⟨y.1, y.2.1, y.2.2.1⟩
  retraction := fun x => ⟨_, c61_endpoint p a ha hu x.1 x.2⟩
  homotopy := fun z => ⟨_, c61_inside p a ha hu z.1 z.1.property.1 z.1.property.2 z.2.1 z.2.2⟩
  inclusion_continuous := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  retraction_continuous := by
    apply Continuous.subtype_mk
    exact (facetAttachFlow_continuous n p.lower p.lower_nonempty a).comp
      (continuous_const.prodMk continuous_subtype_val)
  homotopy_continuous := by
    apply Continuous.subtype_mk
    exact (facetAttachFlow_continuous n p.lower p.lower_nonempty a).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  retract_left_inverse := by
    intro y
    apply Subtype.ext
    exact c61_fixed p a 1 y.1 y.2.1 (c61_no_lower p y.1 y.2)
  homotopy_at_zero := by
    intro x
    apply Subtype.ext
    exact facetAttachFlow_zero n p.lower p.lower_nonempty a x.1
  homotopy_at_one := by
    intro x
    rfl
  homotopy_fixed := by
    intro t y
    apply Subtype.ext
    exact c61_fixed p a t y.1 y.2.1 (c61_no_lower p y.1 y.2)

theorem c61_pair_realization {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) : HasRealizationHomotopyEquiv n K p.after := by
  obtain ⟨a, ha, hu⟩ := c61_apex p
  exact ⟨(c61_general_deformation p a ha hu).toHomotopyEquiv⟩

theorem c61_collapse_chain {n : ℕ} {K L : CutComplex n}
    (h : PairCollapseChain n K L) : HasRealizationHomotopyEquiv n K L := by
  induction h with
  | refl K => exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  | cons p rest ih =>
    obtain ⟨e⟩ := c61_pair_realization p
    obtain ⟨f⟩ := ih
    exact ⟨e.trans f⟩

theorem c61_corrected_graph_to_normal_form (n : ℕ) (hn : 4 ≤ n) :
    HasRealizationHomotopyEquiv n
      (graphDualCutComplex n hn (mobiusResidualEdgesCorrected n))
      (correctedConeNormalForm n hn).complex :=
  c61_collapse_chain (c5_corrected_graph_collapse_chain n hn)

#print axioms c61_general_deformation
#print axioms c61_pair_realization
#print axioms c61_collapse_chain
#print axioms c61_corrected_graph_to_normal_form
end StageC
end MobiusTopology
