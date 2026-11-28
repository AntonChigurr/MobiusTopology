import MobiusTopology.StageC_C6_1_Final
import MobiusTopology.StageC_ConeCellsToWedge_Part3_Quotient
import MobiusTopology.TerminalTreeClosedQuotient
import Mathlib.Topology.CompactOpen

/-! C6.2, quotient bridge. The actual remaining obligation is construction
of a continuous extension of the cone contraction. The assembly below
is conditional on that explicit geometric datum, not on an assumed
homotopy equivalence. No claim that C6.2 is finished is made here. -/

namespace MobiusTopology
namespace StageC

universe u

abbrev C62I := Set.Icc (0 : ℝ) 1

variable {n : ℕ} (P : ConeCellsNormalForm n)

instance c62_quotientTopology : TopologicalSpace P.coreQuotient :=
  inferInstanceAs (TopologicalSpace (Quotient P.coreSetoid))

def c62_coreCarrier : Set (RealizedComplex n P.complex) :=
  {x | x.1 ∈ barycentricRealization n P.core}

theorem c62_core_closed :
    IsClosed (c62_coreCarrier P) := by
  have hclosed := supportFaceLocus_isClosed n P.core
  have heq : c62_coreCarrier P =
      Subtype.val ⁻¹'
        {w : Vertex n → ℝ |
          P.core.IsFace
            ((barycentricSupport n w) : Set (Vertex n))} := by
    ext x
    change
      x.1 ∈ barycentricRealization n P.core ↔
        P.core.IsFace
          ((barycentricSupport n x.1) : Set (Vertex n))
    exact ⟨fun h => h.2,
      fun h => ⟨x.2.1, h⟩⟩
  rw [heq]
  exact hclosed.preimage continuous_subtype_val
noncomputable def c62_apexPoint :
    RealizedComplex n P.complex :=
  ⟨barycentricVertex n P.apex,
    barycentricVertex_mem_realization n P.complex P.apex
      (Or.inl (isConeAt_apex_face n P.core P.apex P.cone))⟩
theorem c62_apex_mem_core : c62_apexPoint P ∈ c62_coreCarrier P :=
  barycentricVertex_mem_realization n P.core P.apex
    (isConeAt_apex_face n P.core P.apex P.cone)

theorem c62_projection_quotient : Topology.IsQuotientMap P.toCoreQuotient := by
  let : Setoid (RealizedComplex n P.complex) := P.coreSetoid
  change Topology.IsQuotientMap
    (Quotient.mk' : RealizedComplex n P.complex → P.coreQuotient)
  exact isQuotientMap_quotient_mk'

noncomputable def c62_projection : C(RealizedComplex n P.complex, P.coreQuotient) :=
  ⟨P.toCoreQuotient, (c62_projection_quotient P).continuous⟩

/-- Jointly continuous descent, using the same compact-open argument as
TerminalBouquetHomotopyGluing. No product quotient assumption. -/
noncomputable def c62_descend {Y : Type u} [TopologicalSpace Y]
    (H : C(C62I × RealizedComplex n P.complex, Y))
    (hcompat : ∀ (t : C62I) (x y : RealizedComplex n P.complex),
      P.coreRelated x y → H (t, x) = H (t, y)) :
    C(C62I × P.coreQuotient, Y) := by
  let cur : RealizedComplex n P.complex → C(C62I,Y) :=
    fun x => ⟨fun t => H (t,x),
      H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hcur : Continuous cur := by
    apply ContinuousMap.continuous_of_continuous_uncurry cur
    change Continuous (fun z : RealizedComplex n P.complex × C62I => H (z.2,z.1))
    exact H.continuous.comp (continuous_snd.prodMk continuous_fst)
  have hrespect : ∀ x y : RealizedComplex n P.complex,
      P.coreSetoid.r x y → cur x = cur y := by
    intro x y hxy
    apply ContinuousMap.ext
    intro t
    exact hcompat t x y hxy
  let g : P.coreQuotient → C(C62I,Y) := Quotient.lift cur hrespect
  have hg : Continuous g := by
    apply (c62_projection_quotient P).continuous_iff.mpr
    change Continuous cur
    exact hcur
  let gc : C(P.coreQuotient,C(C62I,Y)) := ⟨g,hg⟩
  have hu : Continuous (fun z : P.coreQuotient × C62I => g z.1 z.2) :=
    ContinuousMap.continuous_uncurry_of_continuous gc
  exact ⟨fun z => g z.2 z.1, hu.comp (continuous_snd.prodMk continuous_fst)⟩

theorem c62_descend_apply {Y : Type u} [TopologicalSpace Y]
    (H : C(C62I × RealizedComplex n P.complex, Y))
    (hcompat : ∀ (t : C62I) (x y : RealizedComplex n P.complex),
      P.coreRelated x y → H (t, x) = H (t, y))
    (t : C62I) (x : RealizedComplex n P.complex) :
    c62_descend P H hcompat (t,P.toCoreQuotient x) = H (t,x) := by
  rfl

/-- The remaining geometric extension problem, expressed as an actual
continuous map with its pointwise boundary laws. This is not an axiom. -/
structure C62Extension where
  H : C(C62I × RealizedComplex n P.complex, RealizedComplex n P.complex)
  at_zero : ∀ x, H (0,x) = x
  on_core : ∀ (t : C62I) (x : RealizedComplex n P.complex),
    x ∈ c62_coreCarrier P → (H (t,x)).1 = coneFlow n P.apex (t : ℝ) x.1

variable (E : C62Extension P)

theorem c62_extension_preserves_core (t : C62I)
    (x : RealizedComplex n P.complex) (hx : x ∈ c62_coreCarrier P) :
    E.H (t,x) ∈ c62_coreCarrier P := by
  change (E.H (t,x)).1 ∈ barycentricRealization n P.core
  rw [E.on_core t x hx]
  exact coneFlow_mem_generalCone n P.core P.apex P.cone
    (t : ℝ) t.property.1 t.property.2 x.1 hx

theorem c62_extension_endpoint (x : RealizedComplex n P.complex)
    (hx : x ∈ c62_coreCarrier P) : E.H (1,x) = c62_apexPoint P := by
  apply Subtype.ext
  rw [E.on_core 1 x hx]
  exact coneFlow_one n P.apex x.1

theorem c62_endpoint_respects (x y : RealizedComplex n P.complex)
    (h : P.coreSetoid.r x y) : E.H (1,x) = E.H (1,y) := by
  rcases h with hxy | hcore
  · subst y
    rfl
  · exact (c62_extension_endpoint P E x hcore.1).trans
      (c62_extension_endpoint P E y hcore.2).symm

/-- The endpoint of the extended contraction descends to the inverse
candidate on the actual quotient. -/
noncomputable def c62_inverse : C(P.coreQuotient, RealizedComplex n P.complex) := by
  let g : P.coreQuotient → RealizedComplex n P.complex :=
    Quotient.lift (fun x => E.H (1,x)) (c62_endpoint_respects P E)
  refine ⟨g, ?_⟩
  apply (c62_projection_quotient P).continuous_iff.mpr
  change Continuous (fun x : RealizedComplex n P.complex => E.H (1,x))
  exact E.H.continuous.comp (continuous_const.prodMk continuous_id)

@[simp] theorem c62_inverse_apply (x : RealizedComplex n P.complex) :
    c62_inverse P E (P.toCoreQuotient x) = E.H (1,x) := by
  rfl

noncomputable def c62_quotientSource : C(C62I × RealizedComplex n P.complex, P.coreQuotient) :=
  (c62_projection P).comp E.H

theorem c62_quotientSource_respects (t : C62I)
    (x y : RealizedComplex n P.complex) (h : P.coreRelated x y) :
    c62_quotientSource P E (t,x) = c62_quotientSource P E (t,y) := by
  rcases h with he | ⟨hx,hy⟩
  · subst y
    rfl
  · exact P.toCoreQuotient_eq_of_mem_core _ _
      (c62_extension_preserves_core P E t x hx)
      (c62_extension_preserves_core P E t y hy)

noncomputable def c62_leftHomotopy :
    (ContinuousMap.id (RealizedComplex n P.complex)).Homotopy
      ((c62_inverse P E).comp (c62_projection P)) where
  toContinuousMap := E.H
  map_zero_left := E.at_zero
  map_one_left := by
    intro x
    rfl

noncomputable def c62_rightHomotopy :
    (ContinuousMap.id P.coreQuotient).Homotopy
      ((c62_projection P).comp (c62_inverse P E)) where
  toContinuousMap := c62_descend P (c62_quotientSource P E)
    (c62_quotientSource_respects P E)
  map_zero_left := by
    intro z
    refine Quotient.inductionOn z ?_
    intro x
    change c62_descend P (c62_quotientSource P E)
      (c62_quotientSource_respects P E) (0,P.toCoreQuotient x) = P.toCoreQuotient x
    rw [c62_descend_apply]
    change P.toCoreQuotient (E.H (0,x)) = P.toCoreQuotient x
    rw [E.at_zero]
  map_one_left := by
    intro z
    refine Quotient.inductionOn z ?_
    intro x
    change c62_descend P (c62_quotientSource P E)
      (c62_quotientSource_respects P E) (1,P.toCoreQuotient x) =
        P.toCoreQuotient (E.H (1,x))
    rw [c62_descend_apply]
    rfl

/-- Conditional assembly; C62Extension still has to be constructed. -/
noncomputable def c62_equiv_of_extension :
    ContinuousMap.HomotopyEquiv (RealizedComplex n P.complex) P.coreQuotient where
  toFun := c62_projection P
  invFun := c62_inverse P E
  left_inv := ⟨(c62_leftHomotopy P E).symm⟩
  right_inv := ⟨(c62_rightHomotopy P E).symm⟩

#print axioms c62_core_closed
#print axioms c62_projection_quotient
#print axioms c62_descend
#print axioms c62_equiv_of_extension

end StageC
end MobiusTopology
