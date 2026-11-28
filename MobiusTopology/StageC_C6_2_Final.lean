import MobiusTopology.StageC_C6_2_ConeQuotient

/-! Explicit extension of the cone contraction.  The removed mass is at
most t/2, so the normalization denominator is never zero. No HEP axiom. -/
namespace MobiusTopology
namespace StageC
set_option linter.style.setOption false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

open scoped BigOperators
noncomputable section

variable {n : ℕ} (P : ConeCellsNormalForm n)

private def c622_delta (F : Finset (Vertex n)) (t : ℝ)
    (w : Vertex n → ℝ) : ℝ :=
  if h : F.Nonempty then
    min (facetRidgeMin n F h w) (t / (2 * (↑(P.dimension + 1) : ℝ)))
  else 0

private theorem c622_delta_continuous (F : Finset (Vertex n)) :
    Continuous (fun z : ℝ × (Vertex n → ℝ) => c622_delta P F z.1 z.2) := by
  classical
  by_cases h : F.Nonempty
  · simp only [c622_delta, dite_eq_left h]
    exact ((facetRidgeMin_continuous n F h).comp continuous_snd).min
      (continuous_fst.div_const _)
  · simp only [c622_delta, dite_eq_right h]
    exact continuous_const

private theorem c622_delta_zero (F : Finset (Vertex n))
    (t : ℝ) (ht : 0 ≤ t) (w : Vertex n → ℝ) (hw : IsBarycentric n w)
    (h : ¬ F ⊆ barycentricSupport n w) : c622_delta P F t w = 0 := by
  classical
  have hF : F.Nonempty := by
    by_contra hn
    apply h
    intro v hv
    exact False.elim (hn ⟨v,hv⟩)
  have hz : ∃ v ∈ F, w v = 0 := by
    by_contra hn
    apply h
    intro v hv
    exact (mem_barycentricSupport_iff n w v).2 (fun he => hn ⟨v,hv,he⟩)
  obtain ⟨v,hv,hv0⟩ := hz
  rw [c622_delta, dite_eq_left hF,
    facetRidgeMin_eq_zero_of_coord_zero n F hF w hw.1 v hv hv0]
  apply min_eq_left
  positivity

private def c622_shift (t : ℝ) (w : Vertex n → ℝ) (v : Vertex n) : ℝ :=
  ∑ F ∈ P.critical, if v ∈ F then c622_delta P F t w else 0

private def c622_mass (t : ℝ) (w : Vertex n → ℝ) : ℝ :=
  ∑ v, c622_shift P t w v

private def c622_normal (t : ℝ) (w : Vertex n → ℝ) : Vertex n → ℝ :=
  fun v => (w v - c622_shift P t w v) / (1 - c622_mass P t w)

private def c622_flow (t : ℝ) (w : Vertex n → ℝ) : Vertex n → ℝ :=
  coneFlow n P.apex (t - 2 * c622_mass P t w) (c622_normal P t w)

private theorem c622_shift_core (t : ℝ) (ht : 0 ≤ t)
    (w : Vertex n → ℝ) (hw : w ∈ barycentricRealization n P.core) (v : Vertex n) :
    c622_shift P t w v = 0 := by
  classical
  unfold c622_shift
  apply Finset.sum_eq_zero
  intro F hF
  have hn : ¬ F ⊆ barycentricSupport n w := by
    intro hs
    apply P.criticalNotInCore F hF
    exact P.core.downward_closed _ _ (by intro x hx; exact hs hx) hw.2
  rw [c622_delta_zero P F t ht w hw.1 hn]
  split_ifs <;> rfl

private theorem c622_shift_cell (t : ℝ) (ht : 0 ≤ t)
    (w : Vertex n → ℝ) (hw : IsBarycentric n w)
    (F : Finset (Vertex n)) (hF : F ∈ P.critical)
    (hs : barycentricSupport n w = F) (v : Vertex n) :
    c622_shift P t w v = if v ∈ F then c622_delta P F t w else 0 := by
  classical
  unfold c622_shift
  apply Finset.sum_eq_single F
  · intro G hG hne
    have hn : ¬ G ⊆ barycentricSupport n w := by
      intro hsub
      rw [hs] at hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub
        (Nat.le_of_eq (P.critical_card_eq F G hF hG)))
    rw [c622_delta_zero P G t ht w hw hn]
    split_ifs <;> rfl
  · exact fun h => False.elim (h hF)

private theorem c622_mass_cell (t : ℝ) (ht : 0 ≤ t)
    (w : Vertex n → ℝ) (hw : IsBarycentric n w)
    (F : Finset (Vertex n)) (hF : F ∈ P.critical)
    (hs : barycentricSupport n w = F) :
    c622_mass P t w = (F.card : ℝ) * c622_delta P F t w := by
  classical
  unfold c622_mass
  simp_rw [c622_shift_cell P t ht w hw F hF hs]
  rw [← Finset.sum_filter]
  simp

private theorem c622_flow_core (t : ℝ) (ht : 0 ≤ t)
    (w : Vertex n → ℝ) (hw : w ∈ barycentricRealization n P.core) :
    c622_flow P t w = coneFlow n P.apex t w := by
  have hz (v : Vertex n) := c622_shift_core P t ht w hw v
  have hm : c622_mass P t w = 0 := by simp [c622_mass, hz]
  have hnormal : c622_normal P t w = w := by
    funext v
    simp [c622_normal, hz, hm]
  simp [c622_flow, hm, hnormal]

private theorem c622_cell_bounds (t : ℝ) (ht : 0 ≤ t)
    (w : Vertex n → ℝ) (hw : IsBarycentric n w)
    (F : Finset (Vertex n)) (hF : F ∈ P.critical)
    (hs : barycentricSupport n w = F) :
    0 ≤ c622_mass P t w ∧ c622_mass P t w ≤ t / 2 := by
  have hne : F.Nonempty := by
    apply Finset.card_pos.mp
    rw [P.criticalCard F hF]
    omega
  have hk : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  rw [c622_mass_cell P t ht w hw F hF hs, c622_delta, dite_eq_left hne]
  have hcap : 0 ≤ t / (2 * (↑(P.dimension + 1) : ℝ)) := by positivity
  constructor
  · exact mul_nonneg hk.le (le_min (facetRidgeMin_nonneg n F hne w hw.1) hcap)
  · calc
      _ ≤ (F.card : ℝ) * (t / (2 * (↑(P.dimension + 1) : ℝ))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hk.le
      _ = t / 2 := by
        rw [← P.criticalCard F hF]
        field_simp;

private theorem c622_mass_bounds (t : ℝ) (ht : 0 ≤ t)
    (x : RealizedComplex n P.complex) :
    0 ≤ c622_mass P t x.1 ∧ c622_mass P t x.1 ≤ t / 2 := by
  rcases P.support_core_or_critical x with hc | hF
  · have hw : x.1 ∈ barycentricRealization n P.core := ⟨x.2.1,hc⟩
    have hm : c622_mass P t x.1 = 0 := by
      simp [c622_mass, c622_shift_core P t ht x.1 hw]
    rw [hm]
    constructor <;> linarith
  · exact c622_cell_bounds P t ht x.1 x.2.1 _ hF rfl

private theorem c622_flow_mem (t : C62I)
    (x : RealizedComplex n P.complex) :
    c622_flow P (t : ℝ) x.1 ∈ barycentricRealization n P.complex := by
  classical
  let T : ℝ := t
  have ht : 0 ≤ T := t.property.1
  have ht1 : T ≤ 1 := t.property.2
  change c622_flow P T x.1 ∈ _
  rcases P.support_core_or_critical x with hc | hF
  · have hw : x.1 ∈ barycentricRealization n P.core := ⟨x.2.1,hc⟩
    rw [c622_flow_core P T ht x.1 hw]
    have h := coneFlow_mem_generalCone n P.core P.apex P.cone T ht ht1 x.1 hw
    exact ⟨h.1, Or.inl h.2⟩
  · let F := barycentricSupport n x.1
    have hFc : F ∈ P.critical := hF
    have hne : F.Nonempty := barycentricSupport_nonempty n x.1 x.2.1
    let d := c622_delta P F T x.1
    let r := c622_mass P T x.1
    let y := c622_normal P T x.1
    have hr := c622_mass_cell P T ht x.1 x.2.1 F hFc rfl
    change r = (F.card : ℝ) * d at hr
    have hb := c622_mass_bounds P T ht x
    change 0 ≤ r ∧ r ≤ T / 2 at hb
    have hden : 0 < 1 - r := by linarith [hb.2]
    have hd : d = min (facetRidgeMin n F hne x.1)
        (T / (2 * (↑(P.dimension + 1) : ℝ))) := by simp [d, c622_delta, hne]
    have hcoord (v : Vertex n) :
        y v = (x.1 v - (if v ∈ F then d else 0)) / (1-r) := by
      unfold y c622_normal
      rw [c622_shift_cell P T ht x.1 x.2.1 F hFc rfl]
    have hy : IsBarycentric n y := by
      constructor
      · intro v
        rw [hcoord]
        apply div_nonneg _ hden.le
        split_ifs with hv
        · rw [hd]
          exact sub_nonneg.mpr ((min_le_left _ _).trans
            (facetRidgeMin_le n F hne x.1 v hv))
        · simpa using x.2.1.1 v
      · change (∑ v, (x.1 v - c622_shift P T x.1 v) / (1-r)) = 1
        rw [← Finset.sum_div, Finset.sum_sub_distrib, x.2.1.2]
        change (1-r)/(1-r) = 1
        exact div_self (ne_of_gt hden)
    have hsub : barycentricSupport n y ⊆ F := by
      intro v hv
      by_contra hn
      have hz : x.1 v = 0 := by
        by_contra h
        exact hn ((mem_barycentricSupport_iff n x.1 v).2 h)
      have hyz : y v = 0 := by simp [hcoord, hn, hz]
      exact (mem_barycentricSupport_iff n y v).1 hv hyz
    have hs0 : 0 ≤ T - 2*r := by linarith [hb.2]
    have hs1 : T - 2*r ≤ 1 := by linarith [hb.1]
    change coneFlow n P.apex (T-2*r) y ∈ _
    by_cases hsmall : T / (2 * (↑(P.dimension + 1) : ℝ)) ≤ facetRidgeMin n F hne x.1
    · have hd' : d = T / (2 * (↑(P.dimension + 1) : ℝ)) := hd.trans (min_eq_right hsmall)
      have hk : (F.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hne))
      have hr' : r = T / 2 := by
        rw [hr, hd', ← P.criticalCard F hFc]
        field_simp
      have hzero : T - 2*r = 0 := by linarith
      rw [hzero, coneFlow_zero]
      exact ⟨hy, Or.inr ⟨F,hFc,by intro v hv; exact hsub hv⟩⟩
    · have hd' : d = facetRidgeMin n F hne x.1 := hd.trans (min_eq_left (le_of_not_ge hsmall))
      obtain ⟨v,hv,hm⟩ := facetRidgeMin_attained n F hne x.1
      have hz : y v = 0 := by rw [hcoord, ite_eq_left hv, hd', hm, sub_self, zero_div]
      have hproper : barycentricSupport n y ≠ F := by
        intro he
        have hmem : v ∈ barycentricSupport n y := by rw [he]; exact hv
        exact (mem_barycentricSupport_iff n y v).1 hmem hz
      have hycore : y ∈ barycentricRealization n P.core :=
        ⟨hy, P.boundaryInCore F hFc _ hsub hproper⟩
      have h := coneFlow_mem_generalCone n P.core P.apex P.cone _ hs0 hs1 y hycore
      exact ⟨h.1, Or.inl h.2⟩

-- A finite sum of continuous real-valued functions, proved locally
-- to avoid dependence on the name of a mathlib finite-sum lemma.
private theorem c622_continuous_sum {ι X : Type*} [TopologicalSpace X]
    (S : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
  | @insert i S hi ih =>
    have hfi : Continuous (f i) := hf i (Finset.mem_insert_self i S)
    have hfs : Continuous (fun x => ∑ j ∈ S, f j x) :=
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [show
    (fun x => ∑ j ∈ insert i S, f j x) =
    (fun x => f i x + ∑ j ∈ S, f j x) by
      funext x
      exact Finset.sum_insert hi]
    exact hfi.add hfs

private theorem c622_shift_continuous (v : Vertex n) :
    Continuous (fun z : ℝ × (Vertex n → ℝ) => c622_shift P z.1 z.2 v) := by
  classical
  unfold c622_shift
  apply c622_continuous_sum
  intro F hF
  by_cases hv : v ∈ F
  · simpa only [ite_eq_left hv] using c622_delta_continuous P F
  · simpa only [ite_eq_right hv] using
      (continuous_const : Continuous (fun _ : ℝ × (Vertex n → ℝ) => (0 : ℝ)))

set_option maxHeartbeats 8000000 in
-- This finite-sum proof requires substantially more elaboration than the default heartbeat limit.
private theorem c622_mass_continuous :
    Continuous (fun z : ℝ × (Vertex n → ℝ) => c622_mass P z.1 z.2) := by
  classical
  unfold c622_mass
  exact c622_continuous_sum (ι := Vertex n) (X := ℝ × (Vertex n → ℝ))
    Finset.univ
    (fun v z => c622_shift P z.1 z.2 v)
    (fun v (_ : v ∈ Finset.univ) => c622_shift_continuous P v)

private theorem c622_flow_continuous :
    Continuous (fun z : C62I × RealizedComplex n P.complex =>
      c622_flow P (z.1 : ℝ) z.2.1) := by
  let args : C62I × RealizedComplex n P.complex → ℝ × (Vertex n → ℝ) :=
    fun z => (z.1,z.2.1)
  have ha : Continuous args :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hm := (c622_mass_continuous P).comp ha
  have ht : Continuous (fun z : C62I × RealizedComplex n P.complex => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun z : C62I × RealizedComplex n P.complex =>
      c622_normal P (z.1 : ℝ) z.2.1) := by
    apply continuous_pi
    intro v
    have hv : Continuous (fun z : C62I × RealizedComplex n P.complex => z.2.1 v) :=
      (continuous_apply v).comp (continuous_subtype_val.comp continuous_snd)
    exact (hv.sub ((c622_shift_continuous P v).comp ha)).div
      (continuous_const.sub hm) (by
        intro z
        have hb := (c622_mass_bounds P (z.1 : ℝ) z.1.property.1 z.2).2
        have ht1 := z.1.property.2
        change 1 - c622_mass P (z.1 : ℝ) z.2.1 ≠ 0
        intro h
        linarith)
  exact (coneFlow_continuous n P.apex).comp
    ((ht.sub (continuous_const.mul hm)).prodMk hy)

private theorem c622_flow_zero (x : RealizedComplex n P.complex) :
    c622_flow P 0 x.1 = x.1 := by
  classical
  have hd (F : Finset (Vertex n)) : c622_delta P F 0 x.1 = 0 := by
    by_cases h : F.Nonempty
    · simp only [c622_delta, dite_eq_left h, zero_div]
      exact min_eq_right (facetRidgeMin_nonneg n F h x.1 x.2.1.1)
    · simp [c622_delta, h]
  have hz (v : Vertex n) : c622_shift P 0 x.1 v = 0 := by
    unfold c622_shift
    apply Finset.sum_eq_zero
    intro F hF
    rw [hd]
    split_ifs <;> rfl
  have hm : c622_mass P 0 x.1 = 0 := by simp [c622_mass, hz]
  have hy : c622_normal P 0 x.1 = x.1 := by funext v; simp [c622_normal, hz, hm]
  simp [c622_flow, hm, hy]

/-- Actual extension, with no additional hypothesis beyond the normal form. -/
noncomputable def c622_extension : C62Extension P where
  H := ⟨fun z => ⟨c622_flow P (z.1 : ℝ) z.2.1, c622_flow_mem P z.1 z.2⟩,
    (c622_flow_continuous P).subtype_mk _⟩
  at_zero := by intro x; apply Subtype.ext; exact c622_flow_zero P x
  on_core := by intro t x hx; exact c622_flow_core P (t : ℝ) t.property.1 x.1 hx

/-- Unconditional quotient equivalence for every cone-cells normal form. -/
noncomputable def c62_final :
    ContinuousMap.HomotopyEquiv (RealizedComplex n P.complex) P.coreQuotient :=
  c62_equiv_of_extension P (c622_extension P)

#print axioms c622_extension
#print axioms c62_final

end
end StageC
end MobiusTopology
