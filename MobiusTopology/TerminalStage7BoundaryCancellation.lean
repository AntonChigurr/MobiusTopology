import MobiusTopology.TerminalStage7FinalBridgeAudit
import Mathlib.Tactic

/-!
# Stage 7D — integral cancellation of the two deletion orders

This module isolates the sign computation behind ∂ ∘ ∂ = 0 for the
relative chains already defined in TerminalStage7IntegralHomologyPrelude.

For two different vertices u and v of a simplex s, the coefficients
of the paths
  s -> s.erase u -> (s.erase u).erase v
and
  s -> s.erase v -> (s.erase v).erase u
are additive inverses over the INTEGERS.  Moreover, whenever the
final two-deletion face is missing from the cut complex, both
intermediate facets are missing too.  Thus quotienting out the faces
of the cut complex does not spoil cancellation.

This is the required local coefficient identity, NOT YET the global
proof that the Finsupp linear maps satisfy ∂ ∘ ∂ = 0. The latter
still requires regrouping the finite sums by unordered vertex pairs.

No sorry, admit, axiom, or native_decide.
-/

namespace MobiusTopology

private theorem terminalStage7_filter_erase_commutes
    (n : ℕ) (s : Finset (Vertex n)) (u v : Vertex n) :
    (s.erase u).filter (fun w => w < v) =
      (s.filter (fun w => w < v)).erase u := by
  classical
  ext w
  simp only [Finset.mem_filter, Finset.mem_erase]
  tauto

/-- Removing u decreases the number of s-vertices below v by exactly
one if u < v, and leaves that number unchanged otherwise. -/
theorem terminalStage7_below_erase_shift
    (n : ℕ) (s : Finset (Vertex n)) (u v : Vertex n)
    (hu : u ∈ s) :
    terminalStage7Below n (s.erase u) v + (if u < v then 1 else 0) =
      terminalStage7Below n s v := by
  classical
  have hfilter := terminalStage7_filter_erase_commutes n s u v
  by_cases huv : u < v
  · have hmem : u ∈ s.filter (fun w => w < v) :=
      Finset.mem_filter.mpr ⟨hu, huv⟩
    have hc := Finset.card_erase_add_one hmem
    dsimp [terminalStage7Below]
    rw [hfilter]
    simpa [huv] using hc
  · have herase : (s.filter (fun w => w < v)).erase u =
        s.filter (fun w => w < v) := by
      ext w
      by_cases hw : w = u
      · subst w
        simp [huv]
      · simp [hw]
    dsimp [terminalStage7Below]
    rw [hfilter, herase]
    simp [huv]

/-- Two successive vertex deletions commute, even for vertices not
contained in the original finite set. -/
theorem terminalStage7_double_erase_comm
    (n : ℕ) (s : Finset (Vertex n)) (u v : Vertex n) :
    (s.erase u).erase v = (s.erase v).erase u := by
  classical
  ext w
  simp only [Finset.mem_erase]
  tauto

/-- Essential oriented simplicial sign cancellation. This is an
identity in ℤ, NOT only modulo 2. The vertices must be distinct. -/
theorem terminalStage7_two_deletion_sign_cancel
    (n : ℕ) (s : Finset (Vertex n)) (u v : Vertex n)
    (hu : u ∈ s) (hv : v ∈ s) (huv_ne : u ≠ v) :
    terminalStage7IncidenceSign n s u *
      terminalStage7IncidenceSign n (s.erase u) v +
    terminalStage7IncidenceSign n s v *
      terminalStage7IncidenceSign n (s.erase v) u = 0 := by
  unfold terminalStage7IncidenceSign
  let A := terminalStage7Below n s u
  let B := terminalStage7Below n s v
  let C := terminalStage7Below n (s.erase u) v
  let D := terminalStage7Below n (s.erase v) u
  change (-1 : ℤ) ^ A * (-1 : ℤ) ^ C +
      (-1 : ℤ) ^ B * (-1 : ℤ) ^ D = 0
  rcases lt_trichotomy u v with huv | heq | hvu
  · have hC : C + 1 = B := by
      dsimp [C, B]
      simpa [huv] using terminalStage7_below_erase_shift n s u v hu
    have hnot : ¬ v < u := not_lt_of_ge (le_of_lt huv)
    have hD : D = A := by
      dsimp [D, A]
      simpa [hnot] using terminalStage7_below_erase_shift n s v u hv
    have hsum : A + C + 1 = B + D := by omega
    have hcancel : (-1 : ℤ) ^ (A + C) +
        (-1 : ℤ) ^ (B + D) = 0 := by
      rw [← hsum, pow_succ]
      ring
    simpa only [pow_add] using hcancel
  · exact False.elim (huv_ne heq)
  · have hnot : ¬ u < v := not_lt_of_ge (le_of_lt hvu)
    have hC : C = B := by
      dsimp [C, B]
      simpa [hnot] using terminalStage7_below_erase_shift n s u v hu
    have hD : D + 1 = A := by
      dsimp [D, A]
      simpa [hvu] using terminalStage7_below_erase_shift n s v u hv
    have hsum : B + D + 1 = A + C := by omega
    have hcancel : (-1 : ℤ) ^ (A + C) +
        (-1 : ℤ) ^ (B + D) = 0 := by
      rw [← hsum, pow_succ]
      ring
    simpa only [pow_add] using hcancel

/-- If a codimension-two face is missing from the cut complex, then
both codimension-one intermediate facets are missing. This is why
relative boundary coefficients still cancel in pairs. -/
theorem terminalStage7_missing_double_erase_facets
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) (u v : Vertex n)
    (hmissing : ¬ (mobiusCutComplex n hn).IsFace
      (((s.erase u).erase v : Finset (Vertex n)) : Set (Vertex n))) :
    (¬ (mobiusCutComplex n hn).IsFace
      ((s.erase u : Finset (Vertex n)) : Set (Vertex n))) ∧
    (¬ (mobiusCutComplex n hn).IsFace
      ((s.erase v : Finset (Vertex n)) : Set (Vertex n))) := by
  constructor
  · apply terminalStage7_missingCut_upward n hn
      ((s.erase u).erase v) (s.erase u)
    · intro w hw
      exact (Finset.mem_erase.mp hw).2
    · exact hmissing
  · apply terminalStage7_missingCut_upward n hn
      ((s.erase u).erase v) (s.erase v)
    · intro w hw
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      have hwu : w ∈ s.erase u := (Finset.mem_erase.mp hw).2
      have hws : w ∈ s := (Finset.mem_erase.mp hwu).2
      exact Finset.mem_erase.mpr ⟨hwv, hws⟩
    · exact hmissing

/-- The two oriented coefficient contributions have the same target
missing face, exist as relative terms, and sum to zero. -/
theorem terminalStage7_relative_pair_cancellation
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) (u v : Vertex n)
    (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v)
    (hmissing : ¬ (mobiusCutComplex n hn).IsFace
      (((s.erase u).erase v : Finset (Vertex n)) : Set (Vertex n))) :
    (s.erase u).erase v = (s.erase v).erase u ∧
    (¬ (mobiusCutComplex n hn).IsFace
      ((s.erase u : Finset (Vertex n)) : Set (Vertex n))) ∧
    (¬ (mobiusCutComplex n hn).IsFace
      ((s.erase v : Finset (Vertex n)) : Set (Vertex n))) ∧
    (terminalStage7IncidenceSign n s u *
      terminalStage7IncidenceSign n (s.erase u) v +
     terminalStage7IncidenceSign n s v *
      terminalStage7IncidenceSign n (s.erase v) u = 0) := by
  refine ⟨terminalStage7_double_erase_comm n s u v, ?_, ?_,
    terminalStage7_two_deletion_sign_cancel n s u v hu hv huv⟩
  · exact (terminalStage7_missing_double_erase_facets n hn s u v hmissing).1
  · exact (terminalStage7_missing_double_erase_facets n hn s u v hmissing).2

#check terminalStage7_below_erase_shift
#check terminalStage7_double_erase_comm
#check terminalStage7_two_deletion_sign_cancel
#check terminalStage7_missing_double_erase_facets
#check terminalStage7_relative_pair_cancellation

#print axioms terminalStage7_two_deletion_sign_cancel
#print axioms terminalStage7_relative_pair_cancellation

end MobiusTopology
