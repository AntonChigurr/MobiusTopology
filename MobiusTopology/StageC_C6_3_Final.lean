import MobiusTopology.StageC_C6_3_SimplexSphere
import Mathlib.Analysis.Convex.StdSimplex

namespace MobiusTopology
namespace StageC

noncomputable section
open scoped BigOperators

/-- Collapse the complement of an open subspace to the added point. -/
def c633_collapse {X : Type*} (U : Set X) (x : X) : OnePoint U := by
  classical
  exact if h : x ∈ U then (↑(⟨x,h⟩ : U) : OnePoint U) else OnePoint.infty

theorem c633_collapse_continuous {X : Type*} [TopologicalSpace X] [T2Space X]
    (U : Set X) (hU : IsOpen U) : Continuous (c633_collapse U) := by
  classical
  rw [continuous_def]
  intro s hs
  let A : Set U := OnePoint.some ⁻¹' s
  by_cases h : (OnePoint.infty : OnePoint U) ∈ s
  · have hc : IsCompact Aᶜ := (OnePoint.isOpen_iff_of_mem h).mp hs |>.2
    have hclosed : IsClosed ((Subtype.val : U → X) '' Aᶜ) :=
      (hc.image continuous_subtype_val).isClosed
    have he : c633_collapse U ⁻¹' s = ((Subtype.val : U → X) '' Aᶜ)ᶜ := by
      ext x
      by_cases hx : x ∈ U
      · simp [c633_collapse, hx, A, Set.mem_image]
      · simp [c633_collapse, hx, h, A, Set.mem_image]
    rw [he]
    exact hclosed.isOpen_compl
  · have ho : IsOpen A := (OnePoint.isOpen_iff_of_notMem h).mp hs
    have he : c633_collapse U ⁻¹' s = (Subtype.val : U → X) '' A := by
      ext x
      constructor
      · intro hx
        by_cases hu : x ∈ U
        · exact ⟨⟨x,hu⟩, by simpa [c633_collapse, hu, A] using hx, rfl⟩
        · exact False.elim (h (by simpa [c633_collapse, hu] using hx))
      · rintro ⟨y,hy,rfl⟩
        simpa [c633_collapse, y.property, A] using hy
    rw [he]
    exact hU.isOpenMap_subtype_val A ho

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

theorem c633_fibers {X : Type*} (U : Set X) (x y : X) :
    c633_collapse U x = c633_collapse U y ↔ (c633_boundarySetoid U).r x y := by
  classical
  change _ ↔ x = y ∨ (x ∉ U ∧ y ∉ U)
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · simp [c633_collapse, hx, hy, Subtype.ext_iff]
  · simp [c633_collapse, hx, hy]
    intro e; exact hy (e ▸ hx)
  · simp [c633_collapse, hx, hy]
    intro e; exact hx (e.symm ▸ hy)
  · simp [c633_collapse, hx, hy]

abbrev C633Quotient {X : Type*} (U : Set X) := Quotient (c633_boundarySetoid U)

def c633_quotientMap {X : Type*} (U : Set X) : C633Quotient U → OnePoint U :=
  Quotient.lift (c633_collapse U) (fun x y h => (c633_fibers U x y).2 h)

theorem c633_quotient_bijective {X : Type*} (U : Set X) (hU : ∃ x, x ∉ U) :
    Function.Bijective (c633_quotientMap U) := by
  constructor
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro x y h
    exact Quotient.sound ((c633_fibers U x y).1 h)
  · intro z
    refine OnePoint.rec ?_ (fun y => ?_) z
    · obtain ⟨x,hx⟩ := hU
      exact ⟨Quotient.mk _ x, by simp [c633_quotientMap, c633_collapse, hx]⟩
    · exact ⟨Quotient.mk _ y.val, by simp [c633_quotientMap, c633_collapse, y.property]⟩

theorem c633_quotient_continuous {X : Type*} [TopologicalSpace X] [T2Space X]
    (U : Set X) (hU : IsOpen U) : Continuous (c633_quotientMap U) := by
  apply continuous_quot_lift
  exact c633_collapse_continuous U hU

abbrev C633Simplex (d : ℕ) :=
  {w : Fin (d + 1) → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

def c633_openInterior (d : ℕ) : Set (C633Simplex d) :=
  {x | ∀ i, 0 < x.val i}

theorem c633_openInterior_open (d : ℕ) : IsOpen (c633_openInterior d) := by
  have he : c633_openInterior d = ⋂ i : Fin (d+1), {x : C633Simplex d | 0 < x.val i} := by
    ext x; simp [c633_openInterior]
  rw [he]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const
    ((continuous_apply i).comp continuous_subtype_val))

theorem c633_boundary_nonempty (d : ℕ) (hd : 0 < d) :
    ∃ x : C633Simplex d, x ∉ c633_openInterior d := by
  classical
  let w : Fin (d + 1) → ℝ := fun i => if i = 0 then 1 else 0
  have hw : w ∈ stdSimplex ℝ (Fin (d+1)) := by
    constructor
    · intro i; dsimp [w]; split <;> norm_num
    · simp [w]
  refine ⟨⟨w,hw⟩, ?_⟩
  intro h
  have hh := h (⟨1, by omega⟩ : Fin (d+1))
  change 0 < w ⟨1, by omega⟩ at hh
  have hn : (⟨1, by omega⟩ : Fin (d+1)) ≠ 0 := by
    intro e
    have he := congrArg Fin.val e
    simp at he
  simp [w, hn] at hh

def c633_interiorHomeo (d : ℕ) : c633_openInterior d ≃ₜ C63Interior d where
  toFun x := ⟨x.val.val, x.property, x.val.property.2⟩
  invFun x := ⟨⟨x.val, (fun i => (x.property.1 i).le), x.property.2⟩, x.property.1⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

/-- Actual closed simplex modulo its entire boundary. -/
abbrev C633SimplexBoundaryQuotient (d : ℕ) := C633Quotient (c633_openInterior d)

def c633_compactificationSphere (d : ℕ) : OnePoint (c633_openInterior d) ≃ₜ C63Sphere d :=
  (c633_interiorHomeo d).onePointCongr.trans (c63_interiorCompactificationSphere d)

/-- The boundary quotient is homeomorphic to the standard sphere. -/
def c63_final (d : ℕ) (hd : 0 < d) : C633SimplexBoundaryQuotient d ≃ₜ C63Sphere d := by
  letI : CompactSpace (C633Simplex d) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (d+1)))
  let f := c633_quotientMap (c633_openInterior d)
  let g := c633_compactificationSphere d
  let e := (Equiv.ofBijective f (c633_quotient_bijective _ (c633_boundary_nonempty d hd))).trans g.toEquiv
  have he : Continuous e := g.continuous_toFun.comp
    (c633_quotient_continuous _ (c633_openInterior_open d))
  exact he.homeoOfEquivCompactToT2

#print axioms c633_collapse_continuous
#print axioms c633_quotient_bijective
#print axioms c63_final

end
end StageC
end MobiusTopology
