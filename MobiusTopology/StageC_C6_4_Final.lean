import MobiusTopology.StageC_C6_4_CellPartition
import Mathlib.Topology.Homeomorph.Lemmas

/-! C6.4: identification of the cone quotient with a finite wedge of spheres. -/

namespace MobiusTopology
namespace StageC
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {n : ℕ} (P : ConeCellsNormalForm n)

private def c644_vertexEquiv (F : C64Index P) :
    Fin (P.dimension + 1) ≃ F.val :=
  (Fintype.equivFinOfCardEq (by
    simpa using P.criticalCard F.val F.property)).symm

private theorem c644_sum_support (F : C64Index P) (w : Vertex n → ℝ)
    (hz : ∀ v ∉ F.val, w v = 0) :
    (∑ v : F.val, w v.val) = ∑ v, w v := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype (fun v : Vertex n => v ∈ F.val) w
  have hzero : (∑ v : {v : Vertex n // v ∉ F.val}, w v.val) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    exact hz v.val v.property
  rw [hzero, add_zero] at h
  convert h using 1
  apply Finset.sum_congr
  · ext v; simp
  · intro v _; rfl

private def c644_restrict (F : C64Index P) (x : c64_cell P F) :
    C63Interior P.dimension := by
  let e := c644_vertexEquiv P F
  refine ⟨fun i => x.val.val (e i).val, ?_, ?_⟩
  · intro i
    have h := (c64_cell_iff_nonzero P F x.val).1 x.property _ (e i).property
    exact lt_of_le_of_ne (x.val.property.1.1 _) (Ne.symm h)
  · have hz (v : Vertex n) (hv : v ∉ F.val) : x.val.val v = 0 := by
      by_contra h
      apply hv
      have hm := (mem_barycentricSupport_iff n x.val.val v).2 h
      rw [show barycentricSupport n x.val.val = F.val from x.property] at hm
      exact hm
    rw [e.sum_comp (fun v : F.val => x.val.val v.val)]
    rw [c644_sum_support P F _ hz]
    exact x.val.property.1.2

private def c644_extendWeight (F : C64Index P) (w : C63Interior P.dimension)
    (v : Vertex n) : ℝ := by
  classical
  exact if h : v ∈ F.val then w.val ((c644_vertexEquiv P F).symm ⟨v,h⟩) else 0

private theorem c644_extend_inside (F : C64Index P) (w : C63Interior P.dimension)
    (v : F.val) : c644_extendWeight P F w v.val = w.val ((c644_vertexEquiv P F).symm v) := by
  simp [c644_extendWeight, v.property]

private theorem c644_extend_outside (F : C64Index P) (w : C63Interior P.dimension)
    (v : Vertex n) (hv : v ∉ F.val) : c644_extendWeight P F w v = 0 := by
  simp [c644_extendWeight, hv]

private def c644_extend (F : C64Index P) (w : C63Interior P.dimension) :
    c64_cell P F := by
  classical
  let z := c644_extendWeight P F w
  have hs : barycentricSupport n z = F.val := by
    ext v
    rw [mem_barycentricSupport_iff]
    by_cases hv : v ∈ F.val
    · have he := c644_extend_inside P F w ⟨v,hv⟩
      change z v = _ at he
      simp [hv, he, ne_of_gt (w.property.1 _)]
    · simp [hv, z, c644_extend_outside P F w v hv]
  have hb : IsBarycentric n z := by
    constructor
    · intro v
      by_cases hv : v ∈ F.val
      · rw [show z v = _ from c644_extend_inside P F w ⟨v,hv⟩]
        exact (w.property.1 _).le
      · rw [show z v = 0 from c644_extend_outside P F w v hv]
    · rw [← c644_sum_support P F z (c644_extend_outside P F w)]
      simp only [z, c644_extend_inside]
      rw [(c644_vertexEquiv P F).symm.sum_comp w.val]
      exact w.property.2
  have hf : P.complex.IsFace (barycentricSupport n z : Set (Vertex n)) := by
    rw [hs]
    exact (P.face_iff_core_or_critical F.val).2 (Or.inr F.property)
  exact ⟨⟨z,hb,hf⟩,hs⟩

/-- Coordinate restriction and extension by zero are inverse homeomorphisms. -/
def c644_cellHomeo (F : C64Index P) : c64_cell P F ≃ₜ C63Interior P.dimension where
  toFun := c644_restrict P F
  invFun := c644_extend P F
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ F.val
    · change c644_extendWeight P F (c644_restrict P F x) v = x.val.val v
      rw [c644_extend_inside P F _ ⟨v,hv⟩]
      change x.val.val ((c644_vertexEquiv P F) ((c644_vertexEquiv P F).symm ⟨v,hv⟩)).val = _
      rw [Equiv.apply_symm_apply]
    · change c644_extendWeight P F (c644_restrict P F x) v = x.val.val v
      rw [c644_extend_outside P F _ v hv]
      by_contra h
      have hm := (mem_barycentricSupport_iff n x.val.val v).2 (Ne.symm h)
      rw [show barycentricSupport n x.val.val = F.val from x.property] at hm
      exact hv hm
  right_inv w := by
    apply Subtype.ext
    funext i
    change c644_extendWeight P F w ((c644_vertexEquiv P F) i).val = w.val i
    rw [c644_extend_inside P F w ((c644_vertexEquiv P F) i), Equiv.symm_apply_apply]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply ((c644_vertexEquiv P F) i).val).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    change Continuous (fun w : C63Interior P.dimension => c644_extendWeight P F w v)
    by_cases hv : v ∈ F.val
    · have he : (fun w : C63Interior P.dimension => c644_extendWeight P F w v) =
          (fun w : C63Interior P.dimension => w.val ((c644_vertexEquiv P F).symm ⟨v,hv⟩)) := by
        funext w
        exact c644_extend_inside P F w ⟨v,hv⟩
      rw [he]
      exact (continuous_apply _).comp continuous_subtype_val
    · have he : (fun w : C63Interior P.dimension => c644_extendWeight P F w v) =
          (fun _ : C63Interior P.dimension => (0 : ℝ)) := by
        funext w
        exact c644_extend_outside P F w v hv
      rw [he]
      exact continuous_const

-- The topology of C63Interior was defined explicitly in the chart module.
-- Register its inherited separation property for typeclass search.
local instance c644_interiorT2 (d : ℕ) : T2Space (C63Interior d) := by
  change T2Space {w : Fin (d + 1) → ℝ //
    (∀ i, 0 < w i) ∧ (∑ i, w i) = 1}
  infer_instance

abbrev C644Disjoint (k d : ℕ) := Σ _ : Fin k, C63Interior d

def c644_reindex (P : ConeCellsNormalForm n) :
    (Σ _ : C64Index P, C63Interior P.dimension) ≃ₜ C644Disjoint P.critical.card P.dimension := by
  let e : C64Index P ≃ Fin P.critical.card := Fintype.equivFinOfCardEq (by simp [C64Index])
  exact {
    toFun := fun x => ⟨e x.1,x.2⟩
    invFun := fun x => ⟨e.symm x.1,x.2⟩
    left_inv := by rintro ⟨i,x⟩; simp
    right_inv := by rintro ⟨i,x⟩; simp
    continuous_toFun := by
      apply continuous_sigma_iff.mpr
      intro i
      change Continuous (fun x : C63Interior P.dimension => (⟨e i, x⟩ : C644Disjoint P.critical.card P.dimension))
      exact (continuous_sigmaMk (σ := fun _ : Fin P.critical.card => C63Interior P.dimension) (i := e i))
    continuous_invFun := by
      apply continuous_sigma_iff.mpr
      intro i
      change Continuous (fun x : C63Interior P.dimension => (⟨e.symm i, x⟩ : Σ _ : C64Index P, C63Interior P.dimension))
      exact (continuous_sigmaMk (σ := fun _ : C64Index P => C63Interior P.dimension) (i := e.symm i)) }

private def c644_fiberwise : C64Cells P ≃ₜ (Σ _ : C64Index P, C63Interior P.dimension) where
  toFun x := ⟨x.1, c644_cellHomeo P x.1 x.2⟩
  invFun x := ⟨x.1, (c644_cellHomeo P x.1).symm x.2⟩
  left_inv := by rintro ⟨i,x⟩; simp
  right_inv := by rintro ⟨i,x⟩; simp
  continuous_toFun := by
    apply continuous_sigma_iff.mpr
    intro i
    exact (continuous_sigmaMk (σ := fun _ : C64Index P => C63Interior P.dimension) (i := i) : Continuous (fun x : C63Interior P.dimension => (⟨i,x⟩ : Σ _ : C64Index P, C63Interior P.dimension))).comp (c644_cellHomeo P i).continuous_toFun
  continuous_invFun := by
    apply continuous_sigma_iff.mpr
    intro i
    exact (continuous_sigmaMk (σ := fun F : C64Index P => ↥(c64_cell P F)) (i := i) : Continuous (fun x : c64_cell P i => (⟨i,x⟩ : C64Cells P))).comp (c644_cellHomeo P i).symm.continuous_toFun

def c644_standardCells : C64Cells P ≃ₜ C644Disjoint P.critical.card P.dimension :=
  (c644_fiberwise P).trans (c644_reindex P)

/-- Wedge model: actual quotient of the disjoint union of unit spheres. -/
def c644_basepoint (d : ℕ) : C63Sphere d :=
  c63_interiorCompactificationSphere d OnePoint.infty

abbrev C644SphereUnion (k d : ℕ) := Σ _ : Fin k, C63Sphere d

def c644_wedgeOpen (k d : ℕ) : Set (C644SphereUnion k d) :=
  {x | x.2 ≠ c644_basepoint d}

abbrev C644Wedge (k d : ℕ) := C633Quotient (c644_wedgeOpen k d)

private def c644_wedgeMap (k d : ℕ) (x : C644SphereUnion k d) :
    OnePoint (C644Disjoint k d) :=
  OnePoint.map (fun y => (⟨x.1,y⟩ : C644Disjoint k d))
    ((c63_interiorCompactificationSphere d).symm x.2)

private theorem c644_wedgeMap_continuous (k d : ℕ) : Continuous (c644_wedgeMap k d) := by
  apply continuous_sigma_iff.mpr
  intro i
  have hc : Topology.IsClosedEmbedding (fun y : C63Interior d => (⟨i,y⟩ : C644Disjoint k d)) :=
    Topology.IsClosedEmbedding.sigmaMk (i := i) (σ := fun _ : Fin k => C63Interior d)
  have hm : Continuous (OnePoint.map (fun y : C63Interior d => (⟨i,y⟩ : C644Disjoint k d))) := by
    apply OnePoint.continuous_map hc.continuous
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact hc.tendsto_cocompact
  exact hm.comp (c63_interiorCompactificationSphere d).symm.continuous_toFun

private theorem c644_wedgeMap_fibers (k d : ℕ) (x y : C644SphereUnion k d) :
    c644_wedgeMap k d x = c644_wedgeMap k d y ↔ (c633_boundarySetoid (c644_wedgeOpen k d)).r x y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  let e := c63_interiorCompactificationSphere d
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  change c644_wedgeMap k d ⟨i, e u⟩ = c644_wedgeMap k d ⟨j, e v⟩ ↔
    (⟨i, e u⟩ : C644SphereUnion k d) = ⟨j, e v⟩ ∨
      (¬ e u ≠ c644_basepoint d ∧ ¬ e v ≠ c644_basepoint d)
  refine OnePoint.rec ?_ (fun a => ?_) u <;> refine OnePoint.rec ?_ (fun b => ?_) v
  · simp [c644_wedgeMap, c644_basepoint, e]
  · simp [c644_wedgeMap, c644_basepoint, e]
  · simp [c644_wedgeMap, c644_basepoint, e]
  · simp [c644_wedgeMap, c644_basepoint, e]

private def c644_wedgeQuotMap (k d : ℕ) : C644Wedge k d → OnePoint (C644Disjoint k d) :=
  Quotient.lift (c644_wedgeMap k d) (fun x y h => (c644_wedgeMap_fibers k d x y).2 h)

/-- The finite wedge quotient is homeomorphic to the compactified disjoint interiors. -/
def c644_wedgeHomeo (k d : ℕ) (hk : 0 < k) : C644Wedge k d ≃ₜ OnePoint (C644Disjoint k d) := by
  letI : LocallyCompactSpace (C63Interior d) :=
    (c63_interiorHomeomorph d).locallyCompactSpace_iff.mpr inferInstance
  have hbij : Function.Bijective (c644_wedgeQuotMap k d) := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro a b h
      exact Quotient.sound ((c644_wedgeMap_fibers k d a b).1 h)
    · intro x
      refine OnePoint.rec ?_ (fun y => ?_) x
      · exact ⟨Quotient.mk _ ⟨⟨0,hk⟩,c644_basepoint d⟩, by simp [c644_wedgeQuotMap, c644_wedgeMap, c644_basepoint]⟩
      · exact ⟨Quotient.mk _ ⟨y.1,c63_interiorCompactificationSphere d (OnePoint.some y.2)⟩, by simp [c644_wedgeQuotMap, c644_wedgeMap]⟩
  let e := Equiv.ofBijective (c644_wedgeQuotMap k d) hbij
  letI : T2Space (C63Interior d) :=
    (c63_interiorHomeomorph d).isEmbedding.t2Space
  letI : T2Space (C644Disjoint k d) :=
    inferInstance
  letI : LocallyCompactSpace (C644Disjoint k d) := by
    constructor
    rintro ⟨i, x⟩ U hU
    let f : C63Interior d → C644Disjoint k d :=
      fun y => ⟨i, y⟩
    have hf : Topology.IsOpenEmbedding f :=
      Topology.IsOpenEmbedding.sigmaMk
        (i := i) (σ := fun _ : Fin k => C63Interior d)
    have hpre : f ⁻¹' U ∈ nhds x :=
      hf.continuous.continuousAt hU
    obtain ⟨K, hK, hsub, hcompact⟩ :=
      local_compact_nhds hpre
    refine ⟨f '' K, ?_, ?_, hcompact.image hf.continuous⟩
    · exact hf.isOpenMap.image_mem_nhds hK
    · rintro _ ⟨y, hy, rfl⟩
      exact hsub hy
  letI : T2Space (OnePoint (C644Disjoint k d)) :=
    inferInstance
  have he : Continuous e := by
    apply continuous_quot_lift
    exact c644_wedgeMap_continuous k d
  exact he.homeoOfEquivCompactToT2

/-- Actual cone quotient, identified with the quotient of standard unit spheres. -/
def c644_normalFormWedge (hk : 0 < P.critical.card) :
    P.coreQuotient ≃ₜ C644Wedge P.critical.card P.dimension :=
  (c64_quotientCells P).trans ((c644_standardCells P).onePointCongr.trans
    (c644_wedgeHomeo P.critical.card P.dimension hk).symm)

def c64_final (n : ℕ) (hn : 4 ≤ n) :
    (correctedConeNormalForm n hn).coreQuotient ≃ₜ C644Wedge (2*n*n-8*n+1) (2*n-4) := by
  have hk : 0 < (correctedConeNormalForm n hn).critical.card := by
    rw [correctedNormalForm_critical_count]
    omega
  have h := c644_normalFormWedge (correctedConeNormalForm n hn) hk
  rw [correctedNormalForm_critical_count, correctedNormalForm_dimension] at h
  exact h

#print axioms c644_cellHomeo
#print axioms c644_wedgeHomeo
#print axioms c64_final

end
end StageC
end MobiusTopology
