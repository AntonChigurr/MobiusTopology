import MobiusTopology.TerminalStage7BoundaryCancellation
import Mathlib.Tactic

/-!
# Stage 7E — global cancellation of ordered double-deletion coefficients

The previous module proved the local integer sign identity for a pair of
vertices. Here we sum over ALL ordered pairs (u,v) in a finite face s.
The involution (u,v) ↦ (v,u) cancels the two terms associated to every
codimension-two face t. The diagonal has coefficient zero.

This is a genuine, unconditional finite-sum theorem over ℤ. No new axioms,
`sorry` or extra hypotheses about the Möbius complex are introduced.

IMPORTANT: This result is the combinatorial heart of ∂² = 0, but it does
NOT YET identify the double sum with the coefficients of the already
constructed `terminalStage7RelativeBoundary` composite. That final
Finsupp coefficient-expansion lemma remains to be proved separately.
-/

namespace MobiusTopology

/-- The signed contribution from deleting two ordered vertices of `s`
    and obtaining the target codimension-two face `t`.

    Terms with equal vertices, or the wrong final face, are zero. -/
def terminalStage7DoubleDeletionTerm
    (n : ℕ) (s t : Finset (Vertex n))
    (uv : Vertex n × Vertex n) : ℤ :=
  if uv.1 = uv.2 then 0
  else if (s.erase uv.1).erase uv.2 = t then
    terminalStage7IncidenceSign n s uv.1 *
      terminalStage7IncidenceSign n (s.erase uv.1) uv.2
  else 0

/-- Swapping two indices reverses their integral coefficient whenever
    both vertices belong to the source simplex. -/
theorem terminalStage7_doubleDeletionTerm_swap_cancel
    (n : ℕ) (s t : Finset (Vertex n))
    (u v : Vertex n) (hu : u ∈ s) (hv : v ∈ s) :
    terminalStage7DoubleDeletionTerm n s t (u, v) +
      terminalStage7DoubleDeletionTerm n s t (v, u) = 0 := by
  classical
  by_cases heq : u = v
  · subst v
    simp [terminalStage7DoubleDeletionTerm]
  · have hne' : v ≠ u := Ne.symm heq
    by_cases htarget : (s.erase u).erase v = t
    · have htarget' : (s.erase v).erase u = t := by
        rw [terminalStage7_double_erase_comm n s v u]
        exact htarget
      have hsign := terminalStage7_two_deletion_sign_cancel
        n s u v hu hv heq
      simpa [terminalStage7DoubleDeletionTerm, heq, hne',
        htarget, htarget'] using hsign
    · have htarget' : (s.erase v).erase u ≠ t := by
        rw [terminalStage7_double_erase_comm n s v u]
        exact htarget
      simp [terminalStage7DoubleDeletionTerm, heq, hne',
        htarget, htarget']

/-- The diagonal has no double-deletion contribution. -/
theorem terminalStage7_doubleDeletionTerm_diagonal
    (n : ℕ) (s t : Finset (Vertex n)) (u : Vertex n) :
    terminalStage7DoubleDeletionTerm n s t (u, u) = 0 := by
  simp [terminalStage7DoubleDeletionTerm]

/-- MAIN GLOBAL SUM: all signed two-step face-incidence coefficients
    cancel on every possible target face, for arbitrary finite `s,t`.

    The proof is a genuine sign-reversing involution on the entire finite
    set `s.product s`, not a pointwise sign check masquerading as a sum. -/
theorem terminalStage7_doubleDeletionSum_eq_zero
    (n : ℕ) (s t : Finset (Vertex n)) :
    ∑ uv ∈ s.product s, terminalStage7DoubleDeletionTerm n s t uv = 0 := by
  classical
  apply Finset.sum_involution
    (fun uv (_ : uv ∈ s.product s) => (uv.2, uv.1))
  · intro uv huv
    rcases uv with ⟨u, v⟩
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    exact terminalStage7_doubleDeletionTerm_swap_cancel n s t u v hu hv
  · intro uv huv hterm hfix
    rcases uv with ⟨u, v⟩
    have heq : u = v := (congrArg Prod.fst hfix).symm
    subst v
    exact hterm (terminalStage7_doubleDeletionTerm_diagonal n s t u)
  · intro uv huv
    exact Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp huv).2, (Finset.mem_product.mp huv).1⟩
  · intro uv huv
    rfl

/-- Applied to the actual (d+2)-vertex relative generator and an
    actual d-vertex missing face: its entire double-deletion coefficient
    vanishes integrally. -/
theorem terminalStage7_missingDoubleDeletionSum_eq_zero
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 2))
    (t : terminalStage7MissingCutIndex n hn d) :
    ∑ uv ∈ s.1.product s.1,
      terminalStage7DoubleDeletionTerm n s.1 t.1 uv = 0 := by
  exact terminalStage7_doubleDeletionSum_eq_zero n s.1 t.1

/-- Uniform output: no degree restriction, no additional local
    hypotheses, and the result holds for every possible relative target. -/
theorem terminalStage7_allMissingDoubleCoefficients_vanish
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 2)) :
    ∀ t : terminalStage7MissingCutIndex n hn d,
      ∑ uv ∈ s.1.product s.1,
        terminalStage7DoubleDeletionTerm n s.1 t.1 uv = 0 := by
  intro t
  exact terminalStage7_missingDoubleDeletionSum_eq_zero n hn d s t

#check terminalStage7_doubleDeletionTerm_swap_cancel
#check terminalStage7_doubleDeletionSum_eq_zero
#check terminalStage7_missingDoubleDeletionSum_eq_zero
#print axioms terminalStage7_doubleDeletionSum_eq_zero
#print axioms terminalStage7_allMissingDoubleCoefficients_vanish

end MobiusTopology
