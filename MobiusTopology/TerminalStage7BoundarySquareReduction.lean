import MobiusTopology.TerminalStage7GlobalBoundaryPairs
import Mathlib.Tactic

/-!
# Stage 7F — reduce the actual relative boundary squared to a coefficient formula

This file uses the REAL relative boundary of the missing cut faces, not a
replacement boundary or a placeholder chain complex.

1. Define the composite `∂_d ∘ ∂_(d+1)` as a Z-linear map.
2. Reduce its vanishing on every finitely supported chain to vanishing on
   the unit generators, using `Finsupp.lhom_ext`.
3. Reduce the generator statement to its scalar coefficients.
4. Show that the already-proven global double-deletion cancellation forces
   `∂²=0` as soon as the exact coefficient-expansion equality is supplied.

The coefficient-expansion hypothesis is deliberately VISIBLE in the final
reduction theorem.  This file does not pretend to have proved it.
There are no sorry/admit/new axiom declarations.
-/

namespace MobiusTopology

/-- The actual consecutive relative boundary maps, assembled as one
    Z-linear map. The target is the d-vertex missing-face chain group. -/
noncomputable def terminalStage7RelativeBoundarySquare
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7RelativeChains n hn (d + 2) →ₗ[ℤ]
      terminalStage7RelativeChains n hn d :=
  (terminalStage7RelativeBoundary n hn d).comp
    (terminalStage7RelativeBoundary n hn (d + 1))

/-- The boundary really sends a unit basis element to the explicitly
    defined signed boundary generator from Stage7IntegralHomologyPrelude. -/
theorem terminalStage7RelativeBoundary_single_one
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1)) :
    terminalStage7RelativeBoundary n hn d
      (Finsupp.single s (1 : ℤ)) =
      terminalStage7RelativeBoundaryGenerator n hn d s := by
  simp [terminalStage7RelativeBoundary]

/-- The square on a unit generator is exactly the boundary of that
    generator's explicit signed boundary, without any extra assumptions. -/
theorem terminalStage7RelativeBoundarySquare_single_one
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 2)) :
    terminalStage7RelativeBoundarySquare n hn d
        (Finsupp.single s (1 : ℤ)) =
      terminalStage7RelativeBoundary n hn d
        (terminalStage7RelativeBoundaryGenerator n hn (d + 1) s) := by
  change terminalStage7RelativeBoundary n hn d
      (terminalStage7RelativeBoundary n hn (d + 1)
        (Finsupp.single s (1 : ℤ))) = _
  rw [terminalStage7RelativeBoundary_single_one]

/-- A Z-linear operator on the missing-face free module vanishes iff
    it vanishes on all unit generators. This is an *equivalence*, not a
    new hypothesis about chains. -/
theorem terminalStage7RelativeBoundarySquare_eq_zero_iff
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7RelativeBoundarySquare n hn d = 0 ↔
      ∀ s : terminalStage7MissingCutIndex n hn (d + 2),
        terminalStage7RelativeBoundarySquare n hn d
          (Finsupp.single s (1 : ℤ)) = 0 := by
  constructor
  · intro h s
    rw [h]
    simp
  · intro h
    apply Finsupp.lhom_ext
    intro s a
    rw [← Finsupp.smul_single_one s a]
    rw [LinearMap.map_smul]
    rw [h s]
    simp

/-- It suffices to compute every coordinate on each unit generator.
    This cleanly separates linear algebra from the remaining finset
    combinatorics of the projected relative boundary. -/
theorem terminalStage7RelativeBoundarySquare_eq_zero_of_coefficients
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (hzero : ∀ (s : terminalStage7MissingCutIndex n hn (d + 2))
      (t : terminalStage7MissingCutIndex n hn d),
      (terminalStage7RelativeBoundarySquare n hn d
        (Finsupp.single s (1 : ℤ))) t = 0) :
    terminalStage7RelativeBoundarySquare n hn d = 0 := by
  apply (terminalStage7RelativeBoundarySquare_eq_zero_iff n hn d).2
  intro s
  ext t
  exact hzero s t

/-- ONE PRECISE MISSING EQUATION for finishing the chain-complex
    differential. Once the actual Finsupp composite coefficient is
    expanded into the ordered double-deletion sum, the sum cancellation
    proved in `TerminalStage7GlobalBoundaryPairs` finishes `∂²=0`.

    Unlike a hypothetical 'square-zero axiom', this obligation is a
    concrete equality between two already-defined Z-valued functions. -/
theorem terminalStage7RelativeBoundarySquare_eq_zero_of_expansion
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (hexpand : ∀ (s : terminalStage7MissingCutIndex n hn (d + 2))
      (t : terminalStage7MissingCutIndex n hn d),
      (terminalStage7RelativeBoundarySquare n hn d
        (Finsupp.single s (1 : ℤ))) t =
        ∑ uv ∈ s.1.product s.1,
          terminalStage7DoubleDeletionTerm n s.1 t.1 uv) :
    terminalStage7RelativeBoundarySquare n hn d = 0 := by
  apply terminalStage7RelativeBoundarySquare_eq_zero_of_coefficients n hn d
  intro s t
  rw [hexpand s t]
  exact terminalStage7_missingDoubleDeletionSum_eq_zero n hn d s t

#check terminalStage7RelativeBoundary_single_one
#check terminalStage7RelativeBoundarySquare_single_one
#check terminalStage7RelativeBoundarySquare_eq_zero_iff
#check terminalStage7RelativeBoundarySquare_eq_zero_of_coefficients
#check terminalStage7RelativeBoundarySquare_eq_zero_of_expansion
#print axioms terminalStage7RelativeBoundarySquare_eq_zero_of_expansion

end MobiusTopology
