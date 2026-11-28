import MobiusTopology.StageC_C6_4_QuotientWedge

/-! C6.4 part B: the actual open complement is homeomorphic to the
 topological disjoint union of the actual critical cell interiors.
 This does not yet identify the individual cells with standard spheres. -/
namespace MobiusTopology
namespace StageC
noncomputable section

variable {n : ℕ} (P : ConeCellsNormalForm n)

abbrev C64Cells := Σ F : C64Index P, c64_cell P F

private def c64_cellInclusion (F : C64Index P) (x : c64_cell P F) :
    c64_openPart P := ⟨x.val, c64_cell_subset_openPart P F x.property⟩

private theorem c64_cellInclusion_continuous (F : C64Index P) :
    Continuous (c64_cellInclusion P F) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val

private theorem c64_cellInclusion_open (F : C64Index P) :
    IsOpenMap (c64_cellInclusion P F) := by
  intro U hU
  have h : IsOpen (Subtype.val '' U : Set (C64X P)) :=
    (c64_cell_open P F).isOpenMap_subtype_val U hU
  have he : c64_cellInclusion P F '' U =
      (Subtype.val : c64_openPart P → C64X P) ⁻¹'
        ((Subtype.val : c64_cell P F → C64X P) '' U) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, hey⟩
      exact ⟨y, hy, Subtype.ext hey⟩
  rw [he]
  exact h.preimage continuous_subtype_val

def c64_cellsMap : C64Cells P → c64_openPart P :=
  fun x => c64_cellInclusion P x.1 x.2

theorem c64_cellsMap_continuous : Continuous (c64_cellsMap P) := by
  apply continuous_sigma_iff.mpr
  intro F
  exact c64_cellInclusion_continuous P F

theorem c64_cellsMap_open : IsOpenMap (c64_cellsMap P) := by
  intro U hU
  have he : c64_cellsMap P '' U =
      ⋃ F : C64Index P,
        c64_cellInclusion P F ''
    ((fun y : c64_cell P F =>
    (⟨F, y⟩ : C64Cells P)) ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨⟨F,y⟩,hy,rfl⟩
      exact Set.mem_iUnion.mpr ⟨F,y,hy,rfl⟩
    · intro hx
      obtain ⟨F,y,hy,heq⟩ := Set.mem_iUnion.mp hx
      exact ⟨⟨F,y⟩,hy,heq⟩
  rw [he]
  apply isOpen_iUnion
  intro F
  exact c64_cellInclusion_open P F _ (hU.preimage continuous_sigmaMk)

theorem c64_cellsMap_bijective : Function.Bijective (c64_cellsMap P) := by
  constructor
  · rintro ⟨F,x⟩ ⟨G,y⟩ h
    have hxy : x.val = y.val := congrArg Subtype.val h
    have hF : barycentricSupport n x.val.val = F.val := x.property
    have hG : barycentricSupport n y.val.val = G.val := y.property
    have hFG : F = G := by
      apply Subtype.ext
      rw [← hF, ← hG, hxy]
    subst G
    have h' : x = y := Subtype.ext hxy
    subst y
    rfl
  · intro x
    obtain ⟨F,hF,_⟩ := c64_cells_cover P x.val x.property
    exact ⟨⟨F,⟨x.val,hF⟩⟩, Subtype.ext rfl⟩

/-- Actual disjoint-union topology, not just a pointwise decomposition. -/
def c64_cellsHomeomorph : C64Cells P ≃ₜ c64_openPart P :=
  (Equiv.ofBijective (c64_cellsMap P) (c64_cellsMap_bijective P)).toHomeomorphOfContinuousOpen
    (c64_cellsMap_continuous P) (c64_cellsMap_open P)

/-- Actual cone quotient as the compactification of the disjoint cells. -/
def c64_quotientCells : P.coreQuotient ≃ₜ OnePoint (C64Cells P) :=
  (c64_quotientCompactification P).trans (c64_cellsHomeomorph P).symm.onePointCongr

#print axioms c64_cellsHomeomorph
#print axioms c64_quotientCells

end
end StageC
end MobiusTopology
