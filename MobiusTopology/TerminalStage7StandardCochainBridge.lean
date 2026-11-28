import MobiusTopology.TerminalStage7AlexanderChainBridge
import Mathlib.Tactic

/-!
# Stage 7B — canonical integral dual cofaces and orientation normalization

This module continues the ACTUAL chain bridge from
`TerminalStage7AlexanderChainBridge`. It does two things independently:

* It constructs the ordinary oriented simplicial **coface** operator on the
  finite face bases of the Alexander dual, using the vertex order of `Fin (2*n)`.
* It constructs an involutive integer orientation change of basis and
  conjugates the already verified relative differential by it.  This
  normalized differential is proven to square to zero unconditionally.

The remaining Alexander-duality step is the equality of these two LINEAR
operators, not merely an identification of their underlying faces.  The
orientation identity needed for this equality has already been verified,
but the required finite-sum reindexing is not asserted as complete here.

-/

namespace MobiusTopology

/-! ## A. Actual cofaces of actual dual faces -/

/-- The coface of a dual face obtained by adjoining a genuinely new
    vertex, with its cardinality and face membership proved. -/
noncomputable def terminalStage7DualInsert
    (n : ℕ) (d : ℕ)
    (t : terminalStage7DualIndex n (d + 1))
    (v : Vertex n)
    (hv : v ∈ Finset.univ \ t.1)
    (hf : (mobiusDualComplex n).IsFace
      ((insert v t.1 : Finset (Vertex n)) : Set (Vertex n))) :
    terminalStage7DualIndex n d := by
  classical
  refine ⟨insert v t.1, ?_⟩
  constructor
  · have hnot : v ∉ t.1 := (Finset.mem_sdiff.mp hv).2
    have hi : (insert v t.1).card = t.1.card + 1 :=
      Finset.card_insert_of_notMem hnot
    have ht : t.1.card + (d + 1) = 2*n := t.property.1
    omega
  · exact hf

/-- The underlying face of the new dual coface is exactly insertion. -/
theorem terminalStage7DualInsert_val
    (n : ℕ) (d : ℕ)
    (t : terminalStage7DualIndex n (d + 1))
    (v : Vertex n)
    (hv : v ∈ Finset.univ \ t.1)
    (hf : (mobiusDualComplex n).IsFace
      ((insert v t.1 : Finset (Vertex n)) : Set (Vertex n))) :
    (terminalStage7DualInsert n d t v hv hf).1 = insert v t.1 := rfl

/-- Two coface indices with equal underlying finite faces are equal,
    regardless of their dependent face-membership proofs. -/
theorem terminalStage7DualInsert_eq_of_val
    (n : ℕ) (d : ℕ)
    (t : terminalStage7DualIndex n (d + 1))
    (v : Vertex n)
    (hv : v ∈ Finset.univ \ t.1)
    (hf : (mobiusDualComplex n).IsFace
      ((insert v t.1 : Finset (Vertex n)) : Set (Vertex n)))
    (u : terminalStage7DualIndex n d)
    (heq : insert v t.1 = u.1) :
    terminalStage7DualInsert n d t v hv hf = u := by
  apply Subtype.ext
  exact heq

/-- This uses the ACTUAL simplicial coface relation and the usual
    integer sign of a vertex insertion in an increasing ordering. -/
noncomputable def terminalStage7StandardCofaceGenerator
    (n : ℕ) (d : ℕ)
    (t : terminalStage7DualIndex n (d + 1)) :
    terminalStage7DualCochains n d := by
  classical
  exact (Finset.univ \ t.1).attach.sum (fun w =>
    if hf : (mobiusDualComplex n).IsFace
        ((insert w.1 t.1 : Finset (Vertex n)) : Set (Vertex n)) then
      Finsupp.single (terminalStage7DualInsert n d t w.1 w.2 hf)
        (terminalStage7IncidenceSign n t.1 w.1)
    else 0)

/-- The **standard, independently defined** integral coface operator.
    Unlike `terminalStage7DualTransportBoundary`, this is defined
    directly by insertion of a vertex into a dual face. -/
noncomputable def terminalStage7StandardCoboundary
    (n : ℕ) (d : ℕ) :
    terminalStage7DualCochains n (d + 1) →ₗ[ℤ]
      terminalStage7DualCochains n d :=
  Finsupp.linearCombination ℤ
    (terminalStage7StandardCofaceGenerator n d)

/-- Coefficient of a fixed actual dual coface in the standard
    simplicial coboundary of a single dual simplex. -/
theorem terminalStage7StandardCofaceGenerator_coeff
    (n : ℕ) (d : ℕ)
    (t : terminalStage7DualIndex n (d + 1))
    (u : terminalStage7DualIndex n d) :
    (terminalStage7StandardCofaceGenerator n d t) u =
      ∑ w ∈ (Finset.univ \ t.1).attach,
        if insert w.1 t.1 = u.1 then
          terminalStage7IncidenceSign n t.1 w.1
        else 0 := by
  classical
  unfold terminalStage7StandardCofaceGenerator
  rw [Finset.sum_apply' u]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases hf : (mobiusDualComplex n).IsFace
      ((insert w.1 t.1 : Finset (Vertex n)) : Set (Vertex n))
  · simp only [dite_eq_left hf]
    by_cases heq : insert w.1 t.1 = u.1
    · have hid : terminalStage7DualInsert n d t w.1 w.2 hf = u :=
        terminalStage7DualInsert_eq_of_val n d t w.1 w.2 hf u heq
      simp [hid, heq]
    · have hne : terminalStage7DualInsert n d t w.1 w.2 hf ≠ u := by
        intro hi
        exact heq (congrArg Subtype.val hi)
      simp [hne, heq]
  · simp only [dite_eq_right hf]
    have hne : insert w.1 t.1 ≠ u.1 := by
      intro heq
      apply hf
      simpa [heq] using u.property.2
    simp [hne]

/-- Standard coboundary on the unit generator. -/
theorem terminalStage7StandardCoboundary_single_one
    (n : ℕ) (d : ℕ)
    (t : terminalStage7DualIndex n (d + 1)) :
    terminalStage7StandardCoboundary n d (Finsupp.single t (1 : ℤ)) =
      terminalStage7StandardCofaceGenerator n d t := by
  simp [terminalStage7StandardCoboundary]

/-- The same identity for arbitrary integral generator coefficients. -/
theorem terminalStage7StandardCoboundary_single
    (n : ℕ) (d : ℕ)
    (t : terminalStage7DualIndex n (d + 1)) (a : ℤ) :
    terminalStage7StandardCoboundary n d (Finsupp.single t a) =
      a • terminalStage7StandardCofaceGenerator n d t := by
  calc
    _ = terminalStage7StandardCoboundary n d
          (a • Finsupp.single t (1 : ℤ)) := by rw [Finsupp.smul_single_one]
    _ = a • terminalStage7StandardCoboundary n d
          (Finsupp.single t (1 : ℤ)) := by rw [map_smul]
    _ = a • terminalStage7StandardCofaceGenerator n d t := by
      rw [terminalStage7StandardCoboundary_single_one]

/-- A coefficient formula for an arbitrary standard simplicial cochain. -/
theorem terminalStage7StandardCoboundary_coeff
    (n : ℕ) (d : ℕ)
    (c : terminalStage7DualCochains n (d + 1))
    (u : terminalStage7DualIndex n d) :
    (terminalStage7StandardCoboundary n d c) u =
      ∑ t ∈ c.support, c t *
        (terminalStage7StandardCofaceGenerator n d t) u := by
  classical
  simp [terminalStage7StandardCoboundary, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply]

/-! ## B. Orientation signs are genuine integer units -/

/-- The orientation weight is a sign: its square is one in Z. -/
theorem terminalStage7_orientationSign_mul_self
    (n : ℕ) (s : Finset (Vertex n)) :
    terminalStage7OrientationSign n s *
      terminalStage7OrientationSign n s = (1 : ℤ) := by
  unfold terminalStage7OrientationSign
  rw [← pow_add]
  have h : terminalStage7OrientationWeight n s +
      terminalStage7OrientationWeight n s =
        2 * terminalStage7OrientationWeight n s := by omega
  rw [h, pow_mul]
  norm_num

/-- Every orientation sign is its own inverse, in the actual integers. -/
theorem terminalStage7_orientationSign_mul_cancel
    (n : ℕ) (s : Finset (Vertex n)) (a : ℤ) :
    (terminalStage7OrientationSign n s) *
      (terminalStage7OrientationSign n s * a) = a := by
  rw [← mul_assoc, terminalStage7_orientationSign_mul_self]
  simp

/-- The signed facet/coface identity, arranged to show the EXACT
    coefficient needed after an orientation change of basis. -/
theorem terminalStage7_incidence_after_gauge
    (n : ℕ) (s : Finset (Vertex n)) (v : Vertex n)
    (hv : v ∈ s) :
    terminalStage7OrientationSign n s *
      (terminalStage7IncidenceSign n s v *
        terminalStage7OrientationSign n (s.erase v)) =
      terminalStage7IncidenceSign n (Finset.univ \ s) v := by
  have h := terminalStage7_signed_incidence n s v hv
  have hmul := congrArg
    (fun a : ℤ => terminalStage7OrientationSign n s * a) h
  calc
    _ = terminalStage7OrientationSign n s *
          (terminalStage7OrientationSign n (s.erase v) *
            terminalStage7IncidenceSign n s v) := by
          rw [mul_comm (terminalStage7IncidenceSign n s v)]
    _ = (terminalStage7OrientationSign n s *
          terminalStage7OrientationSign n s) *
            terminalStage7IncidenceSign n (Finset.univ \ s) v := by
          calc
            _ = terminalStage7OrientationSign n s *
                (terminalStage7OrientationSign n s *
                  terminalStage7IncidenceSign n (Finset.univ \ s) v) := by
                    rw [hmul]
            _ = _ := by rw [mul_assoc]
    _ = _ := by rw [terminalStage7_orientationSign_mul_self]; simp

/-! ## C. Explicit orientation-normalizing integer endomorphism -/

/-- Multiply each dual simplex by the sign of its complementary
    missing face. This is a diagonal Z-linear map. -/
noncomputable def terminalStage7DualOrientationGauge
    (n : ℕ) (d : ℕ) :
    terminalStage7DualCochains n d →ₗ[ℤ]
      terminalStage7DualCochains n d :=
  Finsupp.linearCombination ℤ (fun t =>
    Finsupp.single t
      (terminalStage7OrientationSign n (Finset.univ \ t.1)))

/-- Explicit evaluation of the diagonal orientation change on a
    finitely-supported basis vector with arbitrary integer coefficient. -/
theorem terminalStage7DualOrientationGauge_single
    (n : ℕ) (d : ℕ)
    (t : terminalStage7DualIndex n d) (a : ℤ) :
    terminalStage7DualOrientationGauge n d (Finsupp.single t a) =
      Finsupp.single t
        (a * terminalStage7OrientationSign n (Finset.univ \ t.1)) := by
  simp [terminalStage7DualOrientationGauge, Finsupp.linearCombination_single, Finsupp.smul_single]

/-- The orientation gauge is a genuine involution on every integer
    dual-face cochain, not just a pointwise sign convention. -/
theorem terminalStage7DualOrientationGauge_involutive
    (n : ℕ) (d : ℕ) (c : terminalStage7DualCochains n d) :
    terminalStage7DualOrientationGauge n d
      (terminalStage7DualOrientationGauge n d c) = c := by
  classical
  have hlinear :
      (terminalStage7DualOrientationGauge n d).comp
        (terminalStage7DualOrientationGauge n d) =
        LinearMap.id := by
    apply Finsupp.lhom_ext
    intro t a
    change terminalStage7DualOrientationGauge n d
        (terminalStage7DualOrientationGauge n d (Finsupp.single t a)) =
      Finsupp.single t a
    rw [terminalStage7DualOrientationGauge_single]
    rw [terminalStage7DualOrientationGauge_single]
    congr 1
    have hs := terminalStage7_orientationSign_mul_self n
      (Finset.univ \ t.1)
    calc
      (a * terminalStage7OrientationSign n (Finset.univ \ t.1)) *
          terminalStage7OrientationSign n (Finset.univ \ t.1) =
        a * (terminalStage7OrientationSign n (Finset.univ \ t.1) *
          terminalStage7OrientationSign n (Finset.univ \ t.1)) := by ring
      _ = a := by rw [hs]; ring
  have h := congrArg
    (fun f : terminalStage7DualCochains n d →ₗ[ℤ]
      terminalStage7DualCochains n d => f c) hlinear
  simpa using h

/-- Orientation normalization is an honest Z-linear equivalence. -/
noncomputable def terminalStage7DualOrientationEquiv
    (n : ℕ) (d : ℕ) :
    terminalStage7DualCochains n d ≃ₗ[ℤ]
      terminalStage7DualCochains n d :=
  LinearEquiv.ofBijective (terminalStage7DualOrientationGauge n d) (by
    constructor
    · intro a b hab
      have h := congrArg (terminalStage7DualOrientationGauge n d) hab
      simpa only [terminalStage7DualOrientationGauge_involutive] using h
    · intro a
      exact ⟨terminalStage7DualOrientationGauge n d a,
        terminalStage7DualOrientationGauge_involutive n d a⟩)

/-! ## D. The orientation-normalized existing differential -/

/-- Change basis on the ALREADY VERIFIED transported relative differential
    by the orientation involution in adjacent degrees. -/
noncomputable def terminalStage7OrientedDualBoundary
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7DualCochains n (d + 1) →ₗ[ℤ]
      terminalStage7DualCochains n d :=
  (terminalStage7DualOrientationGauge n d).comp
    ((terminalStage7DualTransportBoundary n hn d).comp
      (terminalStage7DualOrientationGauge n (d + 1)))

/-- The orientation-normalized differential squares to zero over Z.
    This does NOT require an unproved standard-coboundary equality. -/
theorem terminalStage7OrientedDualBoundary_comp_eq_zero
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7OrientedDualBoundary n hn d).comp
      (terminalStage7OrientedDualBoundary n hn (d + 1)) = 0 := by
  apply LinearMap.ext
  intro c
  change terminalStage7DualOrientationGauge n d
    (terminalStage7DualTransportBoundary n hn d
      (terminalStage7DualOrientationGauge n (d + 1)
        (terminalStage7DualOrientationGauge n (d + 1)
          (terminalStage7DualTransportBoundary n hn (d + 1)
            (terminalStage7DualOrientationGauge n (d + 2) c))))) = 0
  rw [terminalStage7DualOrientationGauge_involutive]
  have h := congrArg
    (fun f : terminalStage7DualCochains n (d + 2) →ₗ[ℤ]
        terminalStage7DualCochains n d =>
      f (terminalStage7DualOrientationGauge n (d + 2) c))
    (terminalStage7DualTransportBoundary_comp_eq_zero n hn d)
  have hz : terminalStage7DualTransportBoundary n hn d
      (terminalStage7DualTransportBoundary n hn (d + 1)
        (terminalStage7DualOrientationGauge n (d + 2) c)) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h
  rw [hz]
  simp

/-! ## E. What is needed for a GENUINE Alexander-duality proof -/

/-- The named, concrete remaining linear-algebra equality.  It compares
    independently defined coface incidence against the orientation-normalized
    transported boundary.  This is NOT assumed or asserted here. -/
def terminalStage7StandardComparisonGoal
    (n : ℕ) (hn : n ≥ 4) : Prop :=
  ∀ d : ℕ,
    terminalStage7StandardCoboundary n d =
      terminalStage7OrientedDualBoundary n hn d

/-- If the explicit comparison is proved, the standard simplicial
    coboundary automatically squares to zero. This is a logical reduction,
    not a proof of the comparison itself. -/
theorem terminalStage7StandardCoboundary_sq_zero_of_comparison
    (n : ℕ) (hn : n ≥ 4)
    (h : terminalStage7StandardComparisonGoal n hn)
    (d : ℕ) :
    (terminalStage7StandardCoboundary n d).comp
      (terminalStage7StandardCoboundary n (d + 1)) = 0 := by
  rw [h d, h (d + 1)]
  exact terminalStage7OrientedDualBoundary_comp_eq_zero n hn d

/-- A basis-wise form of the comparison goal, suitable for reducing
    the remaining statement to one signed finite sum over dual cofaces. -/
theorem terminalStage7StandardComparison_of_generators
    (n : ℕ) (hn : n ≥ 4)
    (h : ∀ d (t : terminalStage7DualIndex n (d + 1)),
      terminalStage7StandardCoboundary n d (Finsupp.single t (1 : ℤ)) =
        terminalStage7OrientedDualBoundary n hn d (Finsupp.single t (1 : ℤ))) :
    terminalStage7StandardComparisonGoal n hn := by
  intro d
  apply Finsupp.lhom_ext
  intro t a
  rw [← Finsupp.smul_single_one t a]
  rw [map_smul, map_smul]
  rw [h d t]

/-! ## F. Diagnostics -/

#check terminalStage7StandardCofaceGenerator
#check terminalStage7StandardCoboundary
#check terminalStage7StandardCofaceGenerator_coeff
#check terminalStage7_orientationSign_mul_self
#check terminalStage7_incidence_after_gauge
#check terminalStage7DualOrientationGauge_involutive
#check terminalStage7DualOrientationEquiv
#check terminalStage7OrientedDualBoundary_comp_eq_zero
#check terminalStage7StandardComparisonGoal

#print axioms terminalStage7StandardCofaceGenerator_coeff
#print axioms terminalStage7_orientationSign_mul_self
#print axioms terminalStage7DualOrientationGauge_involutive
#print axioms terminalStage7OrientedDualBoundary_comp_eq_zero

end MobiusTopology
