import MobiusTopology.TerminalStage7CoefficientExpansion
import Mathlib.Tactic

/-!
# Stage 7H — candidate full proof that the relative differential squares to zero

This file targets the ACTUAL integer linear map
`terminalStage7RelativeBoundary`, rather than an auxiliary sum.

The only substantive step is to expand a generator coefficient into the
already verified double-deletion sum.  The sign-reversing involution
proved in `TerminalStage7GlobalBoundaryPairs` then makes every coefficient
zero.  This source contains no `sorry`, `admit`, `axiom`, or `native_decide`.

IMPORTANT: This is a candidate for compilation in the user's Lake project.
A successful build, rather than textual inspection, determines whether
all proof scripts are accepted by the exact installed Mathlib version.
-/

namespace MobiusTopology

/-- Integer-linear extension on a generator with arbitrary coefficient. -/
theorem terminalStage7RelativeBoundary_single_scaled
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1)) (a : ℤ) :
    terminalStage7RelativeBoundary n hn d (Finsupp.single s a) =
      a • terminalStage7RelativeBoundaryGenerator n hn d s := by
  calc
    terminalStage7RelativeBoundary n hn d (Finsupp.single s a) =
        terminalStage7RelativeBoundary n hn d
          (a • Finsupp.single s (1 : ℤ)) := by
            rw [Finsupp.smul_single_one]
    _ = a • terminalStage7RelativeBoundary n hn d
          (Finsupp.single s (1 : ℤ)) := by
            rw [map_smul]
    _ = a • terminalStage7RelativeBoundaryGenerator n hn d s := by
            rw [terminalStage7RelativeBoundary_single_one]

/-- Under a missing target face, a two-deletion equality forces the
intermediate face to be missing too. -/
theorem terminalStage7_intermediate_missing_of_final
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 2))
    (t : terminalStage7MissingCutIndex n hn d)
    (u v : Vertex n)
    (heq : (s.1.erase u).erase v = t.1) :
    ¬ (mobiusCutComplex n hn).IsFace
       ((s.1.erase u : Finset (Vertex n)) : Set (Vertex n)) := by
  apply terminalStage7_missingCut_upward n hn t.1 (s.1.erase u)
  · intro x hx
    rw [← heq] at hx
    exact (Finset.mem_erase.mp hx).2
  · exact t.property.2

/-- On a fixed first deletion, the projected second boundary coefficient
is the signed sum over all actual second deletions.  This deliberately
keeps the dependent missing-facet proof on the left only. -/
theorem terminalStage7_second_deletion_term_coeff
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 2))
    (t : terminalStage7MissingCutIndex n hn d)
    (w : {v : Vertex n // v ∈ s.1}) :
    (terminalStage7RelativeBoundary n hn d
      (by classical
       exact if h : ¬ (mobiusCutComplex n hn).IsFace
          ((s.1.erase w.1 : Finset (Vertex n)) : Set (Vertex n)) then
        Finsupp.single (terminalStage7MissingFacet n hn (d + 1)
          s w.1 w.2 h) (terminalStage7IncidenceSign n s.1 w.1)
       else 0)) t =
      ∑ v ∈ (s.1.erase w.1).attach,
        terminalStage7DoubleDeletionTerm n s.1 t.1 (w.1, v.1) := by
  classical
  by_cases hm : ¬ (mobiusCutComplex n hn).IsFace
          ((s.1.erase w.1 : Finset (Vertex n)) : Set (Vertex n))
  · simp only [dite_eq_left hm]
    rw [terminalStage7RelativeBoundary_single_scaled]
    rw [Finsupp.smul_apply, smul_eq_mul]
    rw [terminalStage7RelativeBoundaryGenerator_coeff]
    change terminalStage7IncidenceSign n s.1 w.1 *
        (∑ v ∈ (s.1.erase w.1).attach,
          if (s.1.erase w.1).erase v.1 = t.1 then
            terminalStage7IncidenceSign n (s.1.erase w.1) v.1
          else 0) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    have hne : w.1 ≠ v.1 := by
      intro heq
      exact (Finset.mem_erase.mp v.property).1 heq.symm
    by_cases heq : (s.1.erase w.1).erase v.1 = t.1
    · simp [terminalStage7DoubleDeletionTerm, hne, heq]
    · simp [terminalStage7DoubleDeletionTerm, hne, heq]
  · simp only [dite_eq_right hm, map_zero, Finsupp.zero_apply]
    symm
    apply Finset.sum_eq_zero
    intro v hv
    have hne : w.1 ≠ v.1 := by
      intro heq
      exact (Finset.mem_erase.mp v.property).1 heq.symm
    have htarget : (s.1.erase w.1).erase v.1 ≠ t.1 := by
      intro heq
      exact hm (terminalStage7_intermediate_missing_of_final
        n hn d s t w.1 v.1 heq)
    simp [terminalStage7DoubleDeletionTerm, hne, htarget]

/-- Expansion of the ACTUAL differential squared on a generator,
indexed by first and second deletions. -/
theorem terminalStage7RelativeBoundarySquare_coeff_nested
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 2))
    (t : terminalStage7MissingCutIndex n hn d) :
    (terminalStage7RelativeBoundarySquare n hn d
        (Finsupp.single s (1 : ℤ))) t =
      ∑ w ∈ s.1.attach,
        ∑ v ∈ (s.1.erase w.1).attach,
          terminalStage7DoubleDeletionTerm n s.1 t.1 (w.1, v.1) := by
  classical
  rw [terminalStage7RelativeBoundarySquare_single_one]
  unfold terminalStage7RelativeBoundaryGenerator
  rw [map_sum]
  rw [Finset.sum_apply' t]
  apply Finset.sum_congr rfl
  intro w hw
  exact terminalStage7_second_deletion_term_coeff n hn d s t w

/-- A sum over two successive deletions is the sum over all ordered
pairs: the diagonal vanishes, and erase simply removes that diagonal. -/
theorem terminalStage7_erasedDoubleSum_eq_product
    (n : ℕ) (s t : Finset (Vertex n)) :
    (∑ w ∈ s.attach,
       ∑ v ∈ (s.erase w.1).attach,
         terminalStage7DoubleDeletionTerm n s t (w.1, v.1)) =
      ∑ uv ∈ s.product s,
        terminalStage7DoubleDeletionTerm n s t uv := by
  classical
  symm
  change (∑ uv ∈ s ×ˢ s,
    terminalStage7DoubleDeletionTerm n s t uv) = _
  rw [Finset.sum_product]
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.sum_attach]
  have h := Finset.sum_erase_add s
    (fun v => terminalStage7DoubleDeletionTerm n s t (u, v)) u.2
  rw [terminalStage7_doubleDeletionTerm_diagonal, add_zero] at h
  rw [← Finset.sum_attach (s := s.erase u.1)] at h
  rw [← Finset.sum_attach (s := s)] at h
  exact h.symm

/-- The exact missing coefficient equality omitted from the preceding
conditional reduction is now discharged by the two finite-sum expansions. -/
theorem terminalStage7RelativeBoundarySquare_coeff_doubleSum
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 2))
    (t : terminalStage7MissingCutIndex n hn d) :
    (terminalStage7RelativeBoundarySquare n hn d
      (Finsupp.single s (1 : ℤ))) t =
      ∑ uv ∈ s.1.product s.1,
        terminalStage7DoubleDeletionTerm n s.1 t.1 uv := by
  calc
    _ = (∑ w ∈ s.1.attach,
      ∑ v ∈ (s.1.erase w.1).attach,
        terminalStage7DoubleDeletionTerm n s.1 t.1 (w.1, v.1)) :=
      terminalStage7RelativeBoundarySquare_coeff_nested n hn d s t
    _ = _ := terminalStage7_erasedDoubleSum_eq_product n s.1 t.1

/-- Main stage-7 chain result: the actual integer-valued relative
boundary is a differential in every nonnegative degree. -/
theorem terminalStage7RelativeBoundarySquare_eq_zero
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7RelativeBoundarySquare n hn d = 0 := by
  apply terminalStage7RelativeBoundarySquare_eq_zero_of_expansion n hn d
  intro s t
  exact terminalStage7RelativeBoundarySquare_coeff_doubleSum n hn d s t

#check terminalStage7RelativeBoundarySquare_coeff_doubleSum
#check terminalStage7RelativeBoundarySquare_eq_zero
#print axioms terminalStage7RelativeBoundarySquare_coeff_doubleSum
#print axioms terminalStage7RelativeBoundarySquare_eq_zero

end MobiusTopology
