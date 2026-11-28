import MobiusTopology.StageC_ConeCellsToWedge
import Mathlib.Tactic

/-!
# Stage C6 — Part II: exact geometric carrier decomposition

For a normal form consisting of a simplicial cone C and full-boundary
critical facets, the following is proved without additional axioms:

1. A critical facet cannot contain the cone apex.
2. A point in the attached complex is either in the realized cone or has
   support exactly one critical facet.
3. A point is in the realized cone iff its support is not critical.
4. The boundary of every attached facet lies in the realized cone.
5. Interiors of distinct critical facets do not intersect, and their
   common points are in the realized cone.

This is a prerequisite for defining the quotient by the cone and gluing
maps from the critical simplices.  It DOES NOT construct a HomotopyEquiv
or prove the quotient is a wedge of spheres.

The file is a candidate for the user's pinned Lean/mathlib.  It is not
locally Lean-compiled and has no sorry/admit/new axiom declarations.
-/

namespace MobiusTopology
namespace StageC

variable {n : ℕ} (P : ConeCellsNormalForm n)

/-- A critical facet cannot contain the apex of the cone. Otherwise,
    its proper face obtained by deleting the apex lies in the core, and
    the cone condition would put the entire facet in the core. -/
theorem ConeCellsNormalForm.apex_not_mem_critical
    (F : Finset (Vertex n)) (hF : F ∈ P.critical) :
    P.apex ∉ F := by
  classical
  intro ha
  have hsub : F.erase P.apex ⊆ F := Finset.erase_subset _ _
  have hproper : F.erase P.apex ≠ F := by
    intro heq
    have hmem : P.apex ∈ F.erase P.apex := by
      rw [heq]
      exact ha
    have hn : P.apex ∉ F.erase P.apex := by simp
    exact hn hmem
  have hface : P.core.IsFace
      ((F.erase P.apex : Finset (Vertex n)) : Set (Vertex n)) :=
    P.boundaryInCore F hF (F.erase P.apex) hsub hproper
  have hcone : P.core.IsFace
      (Set.insert P.apex ((F.erase P.apex : Finset (Vertex n)) : Set (Vertex n))) :=
    P.cone _ hface
  have hwhole : P.core.IsFace (F : Set (Vertex n)) := by
    have hset : (F : Set (Vertex n)) =
        Set.insert P.apex ((F.erase P.apex) : Set (Vertex n)) := by
      ext v
      simp only [Finset.mem_coe]
      constructor
      · intro hvF
        by_cases hv : v = P.apex
        · exact Or.inl hv
        · exact Or.inr (Finset.mem_erase.mpr ⟨hv, hvF⟩)
      · rintro (hv | hvF)
        · rw [hv]
          exact ha
        · exact (Finset.mem_erase.mp hvF).2
    rw [hset]
    exact hcone
  exact (P.criticalNotInCore F hF) hwhole


/-- Every barycentric point of the normal form is either in the core
    or in the relative interior of a listed critical facet. -/
theorem ConeCellsNormalForm.support_core_or_critical
    (w : RealizedComplex n P.complex) :
    P.core.IsFace ((barycentricSupport n w.1) : Set (Vertex n)) ∨
      barycentricSupport n w.1 ∈ P.critical := by
  exact (P.face_iff_core_or_critical (barycentricSupport n w.1)).mp w.2.2

/-- Complete characterization of core points in terms of support.
    This is the key decomposition for the topological quotient X/C. -/
theorem ConeCellsNormalForm.mem_core_iff_support_not_critical
    (w : RealizedComplex n P.complex) :
    w.1 ∈ barycentricRealization n P.core ↔
      barycentricSupport n w.1 ∉ P.critical := by
  constructor
  · intro hw hcrit
    exact (P.criticalNotInCore (barycentricSupport n w.1) hcrit) hw.2
  · intro hnot
    have hcases := P.support_core_or_critical w
    exact ⟨w.2.1, hcases.resolve_right hnot⟩

/-- All proper faces of a critical simplex have realizations in C. -/
theorem ConeCellsNormalForm.proper_support_mem_core
    (F : Finset (Vertex n)) (hF : F ∈ P.critical)
    (w : RealizedComplex n P.complex)
    (hsub : barycentricSupport n w.1 ⊆ F)
    (hne : barycentricSupport n w.1 ≠ F) :
    w.1 ∈ barycentricRealization n P.core := by
  exact ⟨w.2.1,
    P.boundaryInCore F hF (barycentricSupport n w.1) hsub hne⟩

/-- For a point supported in a critical facet, being in the core
    is precisely the failure to have full support. -/
theorem ConeCellsNormalForm.mem_core_iff_proper_support
    (F : Finset (Vertex n)) (hF : F ∈ P.critical)
    (w : RealizedComplex n P.complex)
    (hsub : barycentricSupport n w.1 ⊆ F) :
    w.1 ∈ barycentricRealization n P.core ↔
      barycentricSupport n w.1 ≠ F := by
  constructor
  · intro hw heq
    have hwhole : P.core.IsFace (F : Set (Vertex n)) := by
      simpa only [heq] using hw.2
    exact (P.criticalNotInCore F hF) hwhole
  · intro hne
    exact P.proper_support_mem_core F hF w hsub hne

/-- Any two different critical facets have the same cardinality. -/
theorem ConeCellsNormalForm.critical_card_eq
    (F G : Finset (Vertex n))
    (hF : F ∈ P.critical) (hG : G ∈ P.critical) :
    F.card = G.card := by
  rw [P.criticalCard F hF, P.criticalCard G hG]

/-- A point in two different attached simplices necessarily lies
    in the cone, since it cannot have full support in either one. -/
theorem ConeCellsNormalForm.two_critical_cells_meet_in_core
    (F G : Finset (Vertex n))
    (hF : F ∈ P.critical) (hG : G ∈ P.critical)
    (hFG : F ≠ G)
    (w : RealizedComplex n P.complex)
    (hWF : barycentricSupport n w.1 ⊆ F)
    (hWG : barycentricSupport n w.1 ⊆ G) :
    w.1 ∈ barycentricRealization n P.core := by
  apply P.proper_support_mem_core F hF w hWF
  intro heq
  have hsub : F ⊆ G := by
    simpa only [heq] using hWG
  have hcard : G.card ≤ F.card := by
    exact Nat.le_of_eq (P.critical_card_eq F G hF hG).symm
  exact hFG (Finset.eq_of_subset_of_card_le hsub hcard)

/-- Two *interiors* of different critical cells cannot share a point. -/
theorem ConeCellsNormalForm.critical_interiors_disjoint
    (F G : Finset (Vertex n)) (hFG : F ≠ G)
    (w : RealizedComplex n P.complex)
    (hWF : barycentricSupport n w.1 = F)
    (hWG : barycentricSupport n w.1 = G) : False := by
  exact hFG (hWF.symm.trans hWG)

/-- Equivalently, a point outside the cone belongs to the unique
    critical cell indexed by its own support. -/
theorem ConeCellsNormalForm.unique_critical_support_of_not_core
    (w : RealizedComplex n P.complex)
    (hw : w.1 ∉ barycentricRealization n P.core) :
    ∃! F : Finset (Vertex n),
      F ∈ P.critical ∧ barycentricSupport n w.1 = F := by
  have hs : barycentricSupport n w.1 ∈ P.critical := by
    by_contra hnot
    exact hw ((P.mem_core_iff_support_not_critical w).2 hnot)
  refine ⟨barycentricSupport n w.1, ⟨hs, rfl⟩, ?_⟩
  intro G hG
  exact hG.2.symm

end StageC
end MobiusTopology
