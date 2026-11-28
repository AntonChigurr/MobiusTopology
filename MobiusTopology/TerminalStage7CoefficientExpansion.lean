import MobiusTopology.TerminalStage7BoundarySquareReduction
import Mathlib.Tactic

/-!
# Stage 7G: expand the ACTUAL relative boundary coefficients

We retain the already verified missing-face basis, integer orientation
signs and `terminalStage7RelativeBoundary` from the existing project.

The first identity below computes a coefficient of an actual projected
boundary generator.  Its essential step is that an equality of the
underlying finite faces determines equality of subtype indices.

The second identity expands the true linear combination coefficient,
with arbitrary integral coefficients. It is intended as the bridge to
Stage 7E's verified double-deletion finite sum.

IMPORTANT: This module does not assert the global boundary-square theorem.
It is a candidate Lean proof, and must be built against the user's Mathlib
version before its claims can be treated as verified.
No `sorry`, `admit`, custom axioms or `native_decide`.
-/

namespace MobiusTopology

/-- If two missing facet indices have the same underlying finite face,
then the indices are equal (independently of the chosen proof of missingness). -/
theorem terminalStage7_missingFacet_index_eq
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1))
    (v : Vertex n) (hv : v ∈ s.1)
    (hm : ¬ (mobiusCutComplex n hn).IsFace
      ((s.1.erase v : Finset (Vertex n)) : Set (Vertex n)))
    (t : terminalStage7MissingCutIndex n hn d)
    (heq : s.1.erase v = t.1) :
    terminalStage7MissingFacet n hn d s v hv hm = t := by
  apply Subtype.ext
  exact heq

/-- The coefficient of a fixed missing `d`-face in the projected
boundary of an actual missing `(d+1)`-face. This formula uses only the
underlying faces, with no equality between dependent proof fields. -/
theorem terminalStage7RelativeBoundaryGenerator_coeff
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1))
    (t : terminalStage7MissingCutIndex n hn d) :
    (terminalStage7RelativeBoundaryGenerator n hn d s) t =
      ∑ w ∈ s.1.attach,
        if s.1.erase w.1 = t.1 then
          terminalStage7IncidenceSign n s.1 w.1
        else 0 := by
  classical
  unfold terminalStage7RelativeBoundaryGenerator
  rw [Finset.sum_apply' t]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases hm : ¬ (mobiusCutComplex n hn).IsFace
      ((s.1.erase w.1 : Finset (Vertex n)) : Set (Vertex n))
  · simp only [dite_eq_left hm]
    by_cases heq : s.1.erase w.1 = t.1
    · have hid : terminalStage7MissingFacet n hn d s w.1 w.2 hm = t :=
        terminalStage7_missingFacet_index_eq n hn d s w.1 w.2 hm t heq
      simp [hid, heq]
    · have hne : terminalStage7MissingFacet n hn d s w.1 w.2 hm ≠ t := by
        intro hi
        exact heq (congrArg Subtype.val hi)
      simp [hne, heq]
  · simp only [dite_eq_right hm]
    have hne : s.1.erase w.1 ≠ t.1 := by
      intro heq
      apply hm
      simpa [heq] using t.property.2
    simp [hne]

/-- A linear combination of boundary generators has coefficient equal
to the corresponding integral linear combination of coefficients. -/
theorem terminalStage7RelativeBoundary_coeff
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7RelativeChains n hn (d + 1))
    (t : terminalStage7MissingCutIndex n hn d) :
    (terminalStage7RelativeBoundary n hn d c) t =
      ∑ s ∈ c.support, c s *
        (terminalStage7RelativeBoundaryGenerator n hn d s) t := by
  classical
  simp [terminalStage7RelativeBoundary, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply]

/-- Directly usable coefficient formula for the composition, expressed
using only the already constructed first-boundary generator. -/
theorem terminalStage7RelativeBoundarySquare_coeff
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 2))
    (t : terminalStage7MissingCutIndex n hn d) :
    (terminalStage7RelativeBoundarySquare n hn d
      (Finsupp.single s (1 : ℤ))) t =
      ∑ u ∈ (terminalStage7RelativeBoundaryGenerator n hn (d + 1) s).support,
        (terminalStage7RelativeBoundaryGenerator n hn (d + 1) s) u *
        (terminalStage7RelativeBoundaryGenerator n hn d u) t := by
  rw [terminalStage7RelativeBoundarySquare_single_one]
  exact terminalStage7RelativeBoundary_coeff n hn d
    (terminalStage7RelativeBoundaryGenerator n hn (d + 1) s) t

#check terminalStage7_missingFacet_index_eq
#check terminalStage7RelativeBoundaryGenerator_coeff
#check terminalStage7RelativeBoundary_coeff
#check terminalStage7RelativeBoundarySquare_coeff

#print axioms terminalStage7RelativeBoundaryGenerator_coeff
#print axioms terminalStage7RelativeBoundarySquare_coeff

end MobiusTopology
