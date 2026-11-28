import MobiusTopology.StageC_ConeCellsToWedge_Part2
import Mathlib.Tactic

/-!
# C6 Part III: the quotient collapsing the cone core

This module supplies the EXACT underlying quotient set used in the wedge
construction. It does NOT yet show that this quotient is homeomorphic to a
bouquet, or that the quotient map is a homotopy equivalence.

No sorry, admit, or extra axioms are used. This file is an UNCOMPILED candidate
for the project's pinned Lean/mathlib version.
-/

namespace MobiusTopology
namespace StageC

variable {n : ℕ} (P : ConeCellsNormalForm n)

/-- Two points become identified precisely when they coincide already, or
    both belong to the realized conical core. -/
def ConeCellsNormalForm.coreRelated
    (x y : RealizedComplex n P.complex) : Prop :=
  x = y ∨
    (x.1 ∈ barycentricRealization n P.core ∧
      y.1 ∈ barycentricRealization n P.core)

/-- Collapsing one subcomplex really defines an equivalence relation. -/
theorem ConeCellsNormalForm.coreRelated_equivalence :
    Equivalence (P.coreRelated) := by
  constructor
  · intro x
    exact Or.inl rfl
  · intro x y h
    rcases h with hxy | ⟨hx, hy⟩
    · exact Or.inl hxy.symm
    · exact Or.inr ⟨hy, hx⟩
  · intro x y z hxy hyz
    rcases hxy with hxy | ⟨hx, hy⟩
    · subst y
      exact hyz
    rcases hyz with hyz | ⟨_, hz⟩
    · subst z
      exact Or.inr ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hz⟩

/-- Setoid whose unique nontrivial equivalence class is the core. -/
def ConeCellsNormalForm.coreSetoid :
    Setoid (RealizedComplex n P.complex) where
  r := P.coreRelated
  iseqv := P.coreRelated_equivalence

/-- The topological quotient candidate X/|C|. The quotient topology is
    inherited from the ambient realization by Lean's Quotient instance. -/
def ConeCellsNormalForm.coreQuotient : Type :=
  Quotient P.coreSetoid

/-- Canonical map of points to quotient classes. -/
def ConeCellsNormalForm.toCoreQuotient
    (x : RealizedComplex n P.complex) : P.coreQuotient :=
  Quotient.mk P.coreSetoid x

/-- Every two points in the cone core have the same quotient image. -/
theorem ConeCellsNormalForm.toCoreQuotient_eq_of_mem_core
    (x y : RealizedComplex n P.complex)
    (hx : x.1 ∈ barycentricRealization n P.core)
    (hy : y.1 ∈ barycentricRealization n P.core) :
    P.toCoreQuotient x = P.toCoreQuotient y := by
  apply Quotient.sound
  exact Or.inr ⟨hx, hy⟩

/-- No two distinct points outside the cone get identified. -/
theorem ConeCellsNormalForm.eq_of_toCoreQuotient_eq_of_not_mem_core
    (x y : RealizedComplex n P.complex)
    (hx : x.1 ∉ barycentricRealization n P.core)
    (hxy : P.toCoreQuotient x = P.toCoreQuotient y) :
    x = y := by
  have hrel : P.coreRelated x y := Quotient.exact hxy
  rcases hrel with heq | ⟨hcore, _⟩
  · exact heq
  · exact False.elim (hx hcore)

/-- Each quotient class outside the base point corresponds to a unique
    point with full support in a unique critical simplex. -/
theorem ConeCellsNormalForm.critical_of_unequal_quotient_classes
    (x y : RealizedComplex n P.complex)
    (hx : x.1 ∉ barycentricRealization n P.core)
    (_hy : y.1 ∉ barycentricRealization n P.core)
    (hxy : P.toCoreQuotient x = P.toCoreQuotient y) :
    barycentricSupport n x.1 = barycentricSupport n y.1 := by
  have h : x = y :=
    P.eq_of_toCoreQuotient_eq_of_not_mem_core x y hx hxy
  rw [h]

end StageC
end MobiusTopology
