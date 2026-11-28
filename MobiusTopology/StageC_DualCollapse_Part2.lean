import MobiusTopology.StageC_DualCollapse_Part1
import Mathlib.Tactic

/-!
# C5 Part II: the dual of a free collapse is a free expansion

The `RemovablePair` and `dualFace` definitions are imported from the
compiled C5 Part I module.  This file only proves finite combinatorics:
Alexander-complementation reverses the two faces of a removable pair;
the resulting two faces are absent before and present after the removal;
and the smaller new face has no other cofaces.

This is NOT a geometric `HomotopyEquiv` and does not replace C6.
No proof placeholders or additional axioms.

Compilation status: UNVERIFIED in the user's Lean/mathlib environment.
-/

namespace MobiusTopology
namespace StageC

/-- Complementation in the finite vertex set is an involution. -/
theorem dualComplement_involutive {n : ℕ}
    (s : Finset (Vertex n)) :
    Finset.univ \ (Finset.univ \ s) = s := by
  ext v
  simp

/-- Equality of complements, expressed with the coercion to `Set`. -/
theorem dualComplement_coe_eq_iff {n : ℕ}
    (s t : Finset (Vertex n)) :
    (((Finset.univ \ s : Finset (Vertex n)) : Set (Vertex n)) =
       (t : Set (Vertex n))) ↔
      s = Finset.univ \ t := by
  constructor
  · intro h
    have hfin : Finset.univ \ s = t := Finset.coe_injective h
    have hc :=
      congrArg (fun u : Finset (Vertex n) => Finset.univ \ u) hfin
    simpa only [dualComplement_involutive] using hc
  · intro h
    rw [h]
    exact congrArg
      (fun u : Finset (Vertex n) => (u : Set (Vertex n)))
      (dualComplement_involutive t)

/-- Small face of the dual expansion: complement of the removed upper face. -/
def RemovablePair.dualLower {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) : Finset (Vertex n) :=
  Finset.univ \ p.upper

/-- Large face of the dual expansion: complement of the removed lower face. -/
def RemovablePair.dualUpper {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) : Finset (Vertex n) :=
  Finset.univ \ p.lower

/-- An elementary collapse reverses inclusion under complements. -/
theorem RemovablePair.dualLower_subset_dualUpper
    {n : ℕ} {K : CutComplex n} (p : RemovablePair n K) :
    p.dualLower ⊆ p.dualUpper := by
  intro v hv
  have hvnot : v ∉ p.upper := by
    simpa [RemovablePair.dualLower] using hv
  simp only [RemovablePair.dualUpper, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  intro hvlow
  exact hvnot (p.lower_subset_upper hvlow)

/-- Complements retain the codimension-one difference of the free pair. -/
theorem RemovablePair.dualUpper_card
    {n : ℕ} {K : CutComplex n} (p : RemovablePair n K) :
    p.dualUpper.card = p.dualLower.card + 1 := by
  have hl : p.dualUpper.card =
      Fintype.card (Vertex n) - p.lower.card := by
    change (Finset.univ \ p.lower).card = _
    exact Finset.card_univ_sdiff p.lower
  have hu : p.dualLower.card =
      Fintype.card (Vertex n) - p.upper.card := by
    change (Finset.univ \ p.upper).card = _
    exact Finset.card_univ_sdiff p.upper
  have hbound : p.upper.card ≤ Fintype.card (Vertex n) :=
    Finset.card_le_univ p.upper
  have hstep : p.upper.card = p.lower.card + 1 :=
    p.upper_card
  omega

/-- Precise change of the Alexander-dual face predicate after removal. -/
theorem RemovablePair.dualFace_after_iff_two_added
    {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) (s : Finset (Vertex n)) :
    dualFace n p.after s ↔
      dualFace n K s ∨ s = p.dualLower ∨ s = p.dualUpper := by
  rw [p.dualFace_after_iff s]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ((dualComplement_coe_eq_iff s p.upper).mp h))
    · exact Or.inr (Or.inr ((dualComplement_coe_eq_iff s p.lower).mp h))
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ((dualComplement_coe_eq_iff s p.upper).mpr h))
    · exact Or.inr (Or.inr ((dualComplement_coe_eq_iff s p.lower).mpr h))

/-- The small face added on the dual side was genuinely absent before. -/
theorem RemovablePair.dualLower_not_old
    {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) :
    ¬ dualFace n K p.dualLower := by
  intro h
  apply h
  simpa [RemovablePair.dualLower, dualComplement_involutive]
    using p.upper_face

/-- The large face added on the dual side was genuinely absent before. -/
theorem RemovablePair.dualUpper_not_old
    {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) :
    ¬ dualFace n K p.dualUpper := by
  have hlow : K.IsFace (p.lower : Set (Vertex n)) := by
    apply K.downward_closed (p.upper : Set (Vertex n))
      (p.lower : Set (Vertex n))
    · intro v hv
      exact p.lower_subset_upper hv
    · exact p.upper_face
  intro h
  apply h
  simpa [RemovablePair.dualUpper, dualComplement_involutive]
    using hlow

/-- Both complementary faces are present after removal. -/
theorem RemovablePair.dualLower_new
    {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) :
    dualFace n p.after p.dualLower := by
  apply (p.dualFace_after_iff_two_added p.dualLower).mpr
  exact Or.inr (Or.inl rfl)

theorem RemovablePair.dualUpper_new
    {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) :
    dualFace n p.after p.dualUpper := by
  apply (p.dualFace_after_iff_two_added p.dualUpper).mpr
  exact Or.inr (Or.inr rfl)

/-- The smaller added dual face has exactly two cofaces, itself and the
    larger added face.  This is the free-pair condition for the expansion. -/
theorem RemovablePair.dual_after_cofaces_only
    {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K)
    (s : Finset (Vertex n))
    (hs : dualFace n p.after s)
    (hsub : p.dualLower ⊆ s) :
    s = p.dualLower ∨ s = p.dualUpper := by
  rcases (p.dualFace_after_iff_two_added s).mp hs with
    hold | hsmall | hlarge
  · have hc : Finset.univ \ s ⊆ p.upper := by
      intro v hv
      by_contra hvupper
      have hvnot : v ∉ s := (Finset.mem_sdiff.mp hv).2
      have hvdual : v ∈ p.dualLower := by
        apply Finset.mem_sdiff.mpr
        exact ⟨Finset.mem_univ v, hvupper⟩
      exact hvnot (hsub hvdual)
    have hset :
        (((Finset.univ \ s : Finset (Vertex n)) : Set (Vertex n))) ⊆
          (p.upper : Set (Vertex n)) := by
      intro v hv
      exact hc hv
    have hface :
        K.IsFace (((Finset.univ \ s : Finset (Vertex n)) : Set (Vertex n))) :=
      K.downward_closed (p.upper : Set (Vertex n))
        ((Finset.univ \ s : Finset (Vertex n)) : Set (Vertex n))
        hset p.upper_face
    exact False.elim (hold hface)
  · exact Or.inl hsmall
  · exact Or.inr hlarge

/-- A finite, checkable certificate for an Alexander-dual elementary
    expansion. The theorem below constructs this from *any* removable pair.
    It is a combinatorial certificate; geometric realization is separate. -/
structure DualExpansionData (n : ℕ) where
  oldFaces : Finset (Vertex n) → Prop
  expandedFaces : Finset (Vertex n) → Prop
  lower : Finset (Vertex n)
  upper : Finset (Vertex n)
  lower_subset_upper : lower ⊆ upper
  upper_card : upper.card = lower.card + 1
  new_iff : ∀ s, expandedFaces s ↔
    oldFaces s ∨ s = lower ∨ s = upper
  lower_not_old : ¬ oldFaces lower
  upper_not_old : ¬ oldFaces upper
  lower_new : expandedFaces lower
  upper_new : expandedFaces upper
  cofaces_only : ∀ s, expandedFaces s → lower ⊆ s →
    s = lower ∨ s = upper

/-- Main result of C5 Part II: a simplicial elementary collapse yields an
    elementary expansion of the Alexander dual, with the order reversed. -/
def RemovablePair.toDualExpansion
    {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) : DualExpansionData n where
  oldFaces := dualFace n K
  expandedFaces := dualFace n p.after
  lower := p.dualLower
  upper := p.dualUpper
  lower_subset_upper := p.dualLower_subset_dualUpper
  upper_card := p.dualUpper_card
  new_iff := p.dualFace_after_iff_two_added
  lower_not_old := p.dualLower_not_old
  upper_not_old := p.dualUpper_not_old
  lower_new := p.dualLower_new
  upper_new := p.dualUpper_new
  cofaces_only := p.dual_after_cofaces_only

end StageC
end MobiusTopology
