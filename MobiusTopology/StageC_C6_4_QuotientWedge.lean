import MobiusTopology.StageC_C6_3_Final

/-! C6.4 part A. Identify the actual cone quotient with the one-point
compactification of its open complement. Establish the open partition
of that complement by critical interiors. The reindexing by standard
simplex interiors and the finite wedge homeomorphism remain separate. -/

namespace MobiusTopology
namespace StageC

noncomputable section
open scoped BigOperators

variable {n : ℕ} (P : ConeCellsNormalForm n)

abbrev C64X := RealizedComplex n P.complex

def c64_openPart : Set (C64X P) := (c62_coreCarrier P)ᶜ

theorem c64_openPart_open : IsOpen (c64_openPart P) :=
  (c62_core_closed P).isOpen_compl

theorem c64_outside_nonempty : ∃ x : C64X P, x ∉ c64_openPart P := by
  refine ⟨c62_apexPoint P, ?_⟩
  simpa [c64_openPart] using c62_apex_mem_core P

/-- Compactness in the ambient finite-dimensional simplex, not an
assumption about the quotient topology. -/
theorem c64_realization_compact (K : CutComplex n) :
    IsCompact (barycentricRealization n K) := by
  have he : barycentricRealization n K =
      stdSimplex ℝ (Vertex n) ∩
        {w : Vertex n → ℝ |
          K.IsFace ((barycentricSupport n w) : Set (Vertex n))} := by
    rfl
  rw [he]
  exact (isCompact_stdSimplex ℝ (Vertex n)).inter_right
    (supportFaceLocus_isClosed n K)

theorem c64_fibers (x y : C64X P) :
    c633_collapse (c64_openPart P) x =
      c633_collapse (c64_openPart P) y ↔ P.coreSetoid.r x y := by
  rw [c633_fibers]
  change (x = y ∨ (x ∉ c64_openPart P ∧ y ∉ c64_openPart P)) ↔
    (x = y ∨ (x.val ∈ barycentricRealization n P.core ∧
      y.val ∈ barycentricRealization n P.core))
  simp [c64_openPart, c62_coreCarrier]

def c64_quotientMap : P.coreQuotient → OnePoint (c64_openPart P) :=
  Quotient.lift (c633_collapse (c64_openPart P))
    (fun x y h => (c64_fibers P x y).2 h)

theorem c64_quotientMap_continuous : Continuous (c64_quotientMap P) := by
  apply continuous_quot_lift
  exact c633_collapse_continuous _ (c64_openPart_open P)

theorem c64_quotientMap_bijective : Function.Bijective (c64_quotientMap P) := by
  constructor
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro x y h
    exact Quotient.sound ((c64_fibers P x y).1 h)
  · intro z
    refine OnePoint.rec ?_ (fun y => ?_) z
    · obtain ⟨x, hx⟩ := c64_outside_nonempty P
      exact ⟨Quotient.mk _ x, by simp [c64_quotientMap, c633_collapse, hx]⟩
    · exact ⟨Quotient.mk _ y.val,
        by simp [c64_quotientMap, c633_collapse, y.property]⟩

/-- The actual quotient of the normal form, with its actual topology. -/
def c64_quotientCompactification :
    P.coreQuotient ≃ₜ OnePoint (c64_openPart P) := by
  letI : CompactSpace (C64X P) :=
    isCompact_iff_compactSpace.mp (c64_realization_compact P.complex)
  letI : LocallyCompactSpace (c64_openPart P) :=
    (c64_openPart_open P).locallyCompactSpace
  letI : CompactSpace P.coreQuotient :=
    inferInstanceAs (CompactSpace (Quotient P.coreSetoid))
  let e := Equiv.ofBijective (c64_quotientMap P) (c64_quotientMap_bijective P)
  have he : Continuous e := c64_quotientMap_continuous P
  exact he.homeoOfEquivCompactToT2

abbrev C64Index := {F : Finset (Vertex n) // F ∈ P.critical}

/-- The open cell is specified by exact support, not just containment. -/
def c64_cell (F : C64Index P) : Set (C64X P) :=
  {x | barycentricSupport n x.val = F.val}

theorem c64_cell_subset_openPart (F : C64Index P) :
    c64_cell P F ⊆ c64_openPart P := by
  intro x hx hcore
  have hnot := (P.mem_core_iff_support_not_critical x).1 hcore
  apply hnot
  change barycentricSupport n x.val = F.val at hx
  rw [hx]
  exact F.property

/-- Full support on a critical cell is equivalent to nonzero coordinates
on that cell: no larger support is possible in the normal form. -/
theorem c64_cell_iff_nonzero (F : C64Index P) (x : C64X P) :
    x ∈ c64_cell P F ↔ ∀ v ∈ F.val, x.val v ≠ 0 := by
  constructor
  · intro h v hv
    apply (mem_barycentricSupport_iff n x.val v).1
    change barycentricSupport n x.val = F.val at h
    rw [h]
    exact hv
  · intro h
    have hs : F.val ⊆ barycentricSupport n x.val := by
      intro v hv
      exact (mem_barycentricSupport_iff n x.val v).2 (h v hv)
    rcases P.support_core_or_critical x with hc | hc
    · exfalso
      apply P.criticalNotInCore F.val F.property
      exact P.core.downward_closed _ _ (by exact_mod_cast hs) hc
    · have hcard := P.critical_card_eq F.val (barycentricSupport n x.val)
          F.property hc
      exact (Finset.eq_of_subset_of_card_le hs (Nat.le_of_eq hcard.symm)).symm

theorem c64_cell_open (F : C64Index P) : IsOpen (c64_cell P F) := by
  have he : c64_cell P F = ⋂ v : F.val,
      {x : C64X P | x.val v.val ≠ 0} := by
    ext x
    rw [c64_cell_iff_nonzero]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h v
      exact h v.val v.property
    · intro h v hv
      exact h ⟨v, hv⟩
  rw [he]
  apply isOpen_iInter_of_finite
  intro v
  let f : C64X P → ℝ := fun x => x.val v.val
  have hf : Continuous f :=
    (continuous_apply v.val).comp continuous_subtype_val
  have hc : IsClosed (f ⁻¹' ({0} : Set ℝ)) :=
    isClosed_singleton.preimage hf
  have ho := hc.isOpen_compl
  convert ho using 1
  ext x
  simp [f]

theorem c64_cells_cover (x : C64X P) (hx : x ∈ c64_openPart P) :
    ∃! F : C64Index P, x ∈ c64_cell P F := by
  have hnot : x.val ∉ barycentricRealization n P.core := hx
  have hc : barycentricSupport n x.val ∈ P.critical := by
    by_contra h
    exact hnot ((P.mem_core_iff_support_not_critical x).2 h)
  refine ⟨⟨barycentricSupport n x.val, hc⟩, rfl, ?_⟩
  intro F hF
  apply Subtype.ext
  exact hF.symm

#print axioms c64_quotientCompactification
#print axioms c64_cell_open
#print axioms c64_cells_cover

end
end StageC
end MobiusTopology
