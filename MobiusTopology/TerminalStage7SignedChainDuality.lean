import MobiusTopology.TerminalStage7ChainBasisDuality
import Mathlib.Tactic

/-!
# Stage 7A: signed incidence for finite combinatorial Alexander duality

This file proves the integral ORIENTATION identity behind the chain-level
Alexander duality map, not merely a bijection of generators.

For a finite ordered vertex set V, write b(S,v) for the number of vertices
of S lying strictly below v. Give S the sign
  omega(S) = (-1)^(sum_{v in S} b(V,v)).

If v belongs to S and T is its complement, then
  omega(S) * (-1)^b(T,v) = omega(S\\{v}) * (-1)^b(S,v).
This is precisely the sign needed to identify the relative boundary
on missing faces with the dual coboundary on complementary dual faces.

No chain differential, chain-map theorem, or homology isomorphism is
claimed by this file. No sorry, admit, axioms, or native_decide.
-/

namespace MobiusTopology

/-! ## 1. Number of vertices below a given vertex. -/

def terminalStage7Below (n : ℕ) (s : Finset (Vertex n)) (v : Vertex n) : ℕ :=
  (s.filter (fun w => w < v)).card

/-- A finite initial interval partitions into its elements from S
and its elements from the complement of S. -/
theorem terminalStage7_below_complement_add
    (n : ℕ) (s : Finset (Vertex n)) (v : Vertex n) :
    terminalStage7Below n s v +
      terminalStage7Below n (Finset.univ \ s) v =
      terminalStage7Below n Finset.univ v := by
  classical
  let A := s.filter (fun w => w < v)
  let B := (Finset.univ \ s).filter (fun w => w < v)
  have hdisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    have hxs : x ∈ s := (Finset.mem_filter.mp hxA).1
    have hxns : x ∉ s :=
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxB).1).2
    exact hxns hxs
  have hunion : A ∪ B = Finset.univ.filter (fun w => w < v) := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  change terminalStage7Below n Finset.univ v =
    terminalStage7Below n s v +
      terminalStage7Below n (Finset.univ \ s) v at hcard
  omega

/-! ## 2. Explicit orientation twist. -/

/-- A canonical order-dependent exponent for the orientation twist. -/
def terminalStage7OrientationWeight
    (n : ℕ) (s : Finset (Vertex n)) : ℕ :=
  s.sum (fun v => terminalStage7Below n Finset.univ v)

/-- Removing one vertex subtracts its global order rank. -/
theorem terminalStage7_orientationWeight_erase
    (n : ℕ) (s : Finset (Vertex n)) (v : Vertex n)
    (hv : v ∈ s) :
    terminalStage7OrientationWeight n (s.erase v) +
      terminalStage7Below n Finset.univ v =
      terminalStage7OrientationWeight n s := by
  classical
  exact Finset.sum_erase_add s
    (fun x => terminalStage7Below n Finset.univ x) hv

/-- The two integral signs appearing in the dual chain formula. -/
def terminalStage7OrientationSign
    (n : ℕ) (s : Finset (Vertex n)) : ℤ :=
  (-1 : ℤ) ^ terminalStage7OrientationWeight n s

def terminalStage7IncidenceSign
    (n : ℕ) (s : Finset (Vertex n)) (v : Vertex n) : ℤ :=
  (-1 : ℤ) ^ terminalStage7Below n s v

/-- The elementary parity identity: adding an even exponent does
not change a power of -1. -/
theorem terminalStage7_negOne_pow_add_even (a b : ℕ) :
    (-1 : ℤ) ^ (a + 2 * b) = (-1 : ℤ) ^ a := by
  rw [pow_add]
  have heven : (-1 : ℤ) ^ (2 * b) = 1 := by
    rw [pow_mul]
    norm_num
  rw [heven]
  simp

/-- Exact equality of the exponents modulo an even integer.
This is the nontrivial finite-order calculation. -/
theorem terminalStage7_orientation_exponent_identity
    (n : ℕ) (s : Finset (Vertex n)) (v : Vertex n)
    (hv : v ∈ s) :
    terminalStage7OrientationWeight n s +
      terminalStage7Below n (Finset.univ \ s) v =
    terminalStage7OrientationWeight n (s.erase v) +
      terminalStage7Below n s v +
      2 * terminalStage7Below n (Finset.univ \ s) v := by
  have hsum := terminalStage7_orientationWeight_erase n s v hv
  have hpart := terminalStage7_below_complement_add n s v
  omega

/-- MAIN SIGNED INCIDENCE IDENTITY.
The coefficient of a missing-face boundary transported by complement
agrees with the coefficient of the dual coface (including signs).
There is no mod-2 reduction: this is an equality over the INTEGERS. -/
theorem terminalStage7_signed_incidence
    (n : ℕ) (s : Finset (Vertex n)) (v : Vertex n)
    (hv : v ∈ s) :
    terminalStage7OrientationSign n s *
      terminalStage7IncidenceSign n (Finset.univ \ s) v =
    terminalStage7OrientationSign n (s.erase v) *
      terminalStage7IncidenceSign n s v := by
  unfold terminalStage7OrientationSign terminalStage7IncidenceSign
  rw [← pow_add, ← pow_add]
  rw [terminalStage7_orientation_exponent_identity n s v hv]
  exact terminalStage7_negOne_pow_add_even
    (terminalStage7OrientationWeight n (s.erase v) +
      terminalStage7Below n s v)
    (terminalStage7Below n (Finset.univ \ s) v)

/-- Signed incidence and complementary vertex insertion, in the form
used when generating the coboundary matrix from the relative boundary. -/
theorem terminalStage7_signed_complement_erase
    (n : ℕ) (s : Finset (Vertex n)) (v : Vertex n)
    (hv : v ∈ s) :
    (Finset.univ \ s.erase v = insert v (Finset.univ \ s)) ∧
    (terminalStage7OrientationSign n s *
      terminalStage7IncidenceSign n (Finset.univ \ s) v =
     terminalStage7OrientationSign n (s.erase v) *
      terminalStage7IncidenceSign n s v) := by
  exact ⟨terminalStage7_complement_erase n s v,
    terminalStage7_signed_incidence n s v hv⟩

/-! ## 3. Explicit check against actual missing-face indices. -/

theorem terminalStage7_signed_missing_face
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn d)
    (v : Vertex n) (hv : v ∈ s.1) :
    terminalStage7OrientationSign n s.1 *
      terminalStage7IncidenceSign n
        (terminalStage7MissingDualEquiv n hn d s).1 v =
    terminalStage7OrientationSign n (s.1.erase v) *
      terminalStage7IncidenceSign n s.1 v := by
  change terminalStage7OrientationSign n s.1 *
    terminalStage7IncidenceSign n (Finset.univ \ s.1) v = _
  exact terminalStage7_signed_incidence n s.1 v hv

#check terminalStage7_below_complement_add
#check terminalStage7_orientationWeight_erase
#check terminalStage7_signed_incidence
#check terminalStage7_signed_complement_erase
#check terminalStage7_signed_missing_face
#print axioms terminalStage7_signed_incidence
#print axioms terminalStage7_signed_missing_face

end MobiusTopology
