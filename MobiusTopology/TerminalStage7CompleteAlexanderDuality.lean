import MobiusTopology.TerminalStage7AlexanderChainBridge
import Mathlib.Tactic
import Mathlib.Data.Fintype.Powerset

/-!
# Stage 7B — canonical integral dual cofaces and orientation normalization

This module continues the ACTUAL chain bridge from
`TerminalStage7AlexanderChainBridge`. It does two things independently:

* It constructs the ordinary oriented simplicial **coface** operator on the
  finite face bases of the Alexander dual, using the vertex order of `Fin (2*n)`.
* It constructs an involutive integer orientation change of basis and
  conjugates the already verified relative differential by it.  This
  normalized differential is proven to square to zero unconditionally.

The finite-sum comparison of the two LINEAR operators is developed as
an explicit candidate Lean proof in Section M.  It must be built in the
user's Mathlib environment before B1 can be certified.  The relative
long exact sequence and the complete integral homology computation are
not yet proved.

No explicit `sorry`, `admit`, `axiom`, `opaque`, or `native_decide` is introduced; compilation and axiom checks are still required.
This is a candidate for compilation in the user's exact Lean/Mathlib project.
-/

/-!
# Stage 7B — Single-file integral Alexander-duality development

This file contains the full current Stage-7B development in one module:
independently defined integer standard coboundary on real dual simplices,
orientation normalization, signed linear equivalences, and the exact
operator-level comparison target. It imports ONLY the verified preceding
Alexander-chain bridge, not the separate B2 candidate.

STATUS: IN PROGRESS. The geometric coface/facet correspondence and
orientation signs are formalized. A proposed proof of the operator
equality is in Section M, pending Lean build. The relative long exact
sequence and integral homology formula still need proofs.
See the closing audit section.
This file never introduces sorry, admit, axioms, or circular definitions.
Lean compilation has NOT been run in this environment.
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
    have ht : t.1.card + (d + 1) = 2 * n := t.2.1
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


/-! ## G. The single normalized comparison map for all degrees

This block goes beyond a transported differential: the normalization combines
actual complementing of missing faces with the explicit integer orientation
sign.  Consequently its comparison square contains no *ad hoc* basis
identifications.  These statements are unconditional consequences of the
previously proved constructions.
-/

/-- Genuine signed degreewise correspondence between relative integral chains
and cochains on actual faces of the combinatorial Alexander dual. -/
noncomputable def terminalStage7SignedComplementEquiv
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7RelativeChains n hn d ≃ₗ[ℤ]
      terminalStage7DualCochains n d :=
  (terminalStage7DegreewiseComplement n hn d).trans
    (terminalStage7DualOrientationEquiv n d)

/-- Explicit formula for the signed comparison. -/
theorem terminalStage7SignedComplementEquiv_apply
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7RelativeChains n hn d) :
    terminalStage7SignedComplementEquiv n hn d c =
      terminalStage7DualOrientationGauge n d
        (terminalStage7DegreewiseComplement n hn d c) := by
  rfl

/-- On a unit generator the signed complement is just its dual generator
multiplied by the orientation sign, with no auxiliary face assumptions. -/
theorem terminalStage7SignedComplementEquiv_single
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn d) (a : ℤ) :
    terminalStage7SignedComplementEquiv n hn d (Finsupp.single s a) =
      Finsupp.single (terminalStage7MissingDualEquiv n hn d s)
        (a * terminalStage7OrientationSign n s.1) := by
  rw [terminalStage7SignedComplementEquiv_apply]
  rw [terminalStage7RelativeDualLinearEquiv_single]
  rw [terminalStage7DualOrientationGauge_single]
  congr 1
  change a * terminalStage7OrientationSign n
    (Finset.univ \ (Finset.univ \ s.1)) = _
  rw [terminalStage7_complement_complement]

/-- The signed correspondence genuinely intertwines the ACTUAL relative
boundary and the independently normalized transported boundary over Z. -/
theorem terminalStage7SignedComplementEquiv_boundary
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7RelativeChains n hn (d + 1)) :
    terminalStage7OrientedDualBoundary n hn d
      (terminalStage7SignedComplementEquiv n hn (d + 1) c) =
    terminalStage7SignedComplementEquiv n hn d
      (terminalStage7RelativeBoundary n hn d c) := by
  rw [terminalStage7SignedComplementEquiv_apply,
    terminalStage7SignedComplementEquiv_apply]
  change terminalStage7DualOrientationGauge n d
      (terminalStage7DualTransportBoundary n hn d
        (terminalStage7DualOrientationGauge n (d + 1)
          (terminalStage7DualOrientationGauge n (d + 1)
            (terminalStage7DegreewiseComplement n hn (d + 1) c)))) =
    terminalStage7DualOrientationGauge n d
      (terminalStage7DegreewiseComplement n hn d
        (terminalStage7RelativeBoundary n hn d c))
  rw [terminalStage7DualOrientationGauge_involutive]
  rw [terminalStage7_dualBoundary_intertwines]

/-- The conjugacy can also be stated as an equality of Z-linear maps,
not just a pointwise computation. -/
theorem terminalStage7SignedComplementEquiv_boundary_linear
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7OrientedDualBoundary n hn d).comp
      (terminalStage7SignedComplementEquiv n hn (d + 1)).toLinearMap =
    (terminalStage7SignedComplementEquiv n hn d).toLinearMap.comp
      (terminalStage7RelativeBoundary n hn d) := by
  apply LinearMap.ext
  intro c
  exact terminalStage7SignedComplementEquiv_boundary n hn d c

/-! ## H. Kernels and images: actual algebra, not just a basis count -/

/-- Relative cycles correspond exactly to normalized dual cycles. -/
theorem terminalStage7SignedComplement_cycle_iff
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7RelativeChains n hn (d + 1)) :
    terminalStage7RelativeBoundary n hn d c = 0 ↔
      terminalStage7OrientedDualBoundary n hn d
        (terminalStage7SignedComplementEquiv n hn (d + 1) c) = 0 := by
  rw [terminalStage7SignedComplementEquiv_boundary]
  constructor
  · intro hc
    rw [hc]
    simp
  · intro hc
    exact (terminalStage7SignedComplementEquiv n hn d).injective
      (by simpa using hc)

/-- Relative boundaries correspond exactly to normalized dual boundaries,
including the existential preimage required for the quotient. -/
theorem terminalStage7SignedComplement_boundary_iff
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7RelativeChains n hn d) :
    (∃ b : terminalStage7RelativeChains n hn (d + 1),
      terminalStage7RelativeBoundary n hn d b = c) ↔
    (∃ y : terminalStage7DualCochains n (d + 1),
      terminalStage7OrientedDualBoundary n hn d y =
        terminalStage7SignedComplementEquiv n hn d c) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨terminalStage7SignedComplementEquiv n hn (d + 1) b, ?_⟩
    rw [terminalStage7SignedComplementEquiv_boundary, hb]
  · rintro ⟨y, hy⟩
    refine ⟨(terminalStage7SignedComplementEquiv n hn (d + 1)).symm y, ?_⟩
    apply (terminalStage7SignedComplementEquiv n hn d).injective
    have h := terminalStage7SignedComplementEquiv_boundary n hn d
      ((terminalStage7SignedComplementEquiv n hn (d + 1)).symm y)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm.trans hy

/-- One theorem encapsulating both the cycle and boundary comparison for
all degrees simultaneously, over the integers. -/
theorem terminalStage7SignedComplement_cycles_and_boundaries
    (n : ℕ) (hn : n ≥ 4) :
    (∀ d (c : terminalStage7RelativeChains n hn (d + 1)),
      terminalStage7RelativeBoundary n hn d c = 0 ↔
        terminalStage7OrientedDualBoundary n hn d
          (terminalStage7SignedComplementEquiv n hn (d + 1) c) = 0) ∧
    (∀ d (c : terminalStage7RelativeChains n hn d),
      (∃ b : terminalStage7RelativeChains n hn (d + 1),
        terminalStage7RelativeBoundary n hn d b = c) ↔
      (∃ y : terminalStage7DualCochains n (d + 1),
        terminalStage7OrientedDualBoundary n hn d y =
          terminalStage7SignedComplementEquiv n hn d c)) := by
  constructor
  · intro d c
    exact terminalStage7SignedComplement_cycle_iff n hn d c
  · intro d c
    exact terminalStage7SignedComplement_boundary_iff n hn d c

/-! ## I. The exact (non-hidden) standard-cochain equality needed for B

This is the crucial mathematical interface.  It is intentionally NOT
claimed here: equality of transported and *standard* coboundaries is what
has to be proved by finite-sum reindexing.  We show two precise equivalent
ways to discharge it, rather than silently substituting the normalized
transported complex for standard simplicial cohomology.
-/

/-- An exact, finite-coordinate statement of the remaining comparison.
For each actual dual (d+1)-index and actual dual d-index, the signed
coface coefficient must match the normalized transported coefficient. -/
def terminalStage7StandardCoordinateGoal
    (n : ℕ) (hn : n ≥ 4) : Prop :=
  ∀ d (t : terminalStage7DualIndex n (d + 1))
      (u : terminalStage7DualIndex n d),
    (terminalStage7StandardCofaceGenerator n d t) u =
      (terminalStage7OrientedDualBoundary n hn d
        (Finsupp.single t (1 : ℤ))) u

/-- A proof of the concrete coordinate identities suffices to identify
all the standard coboundary operators with the existing verified ones. -/
theorem terminalStage7StandardComparison_of_coordinates
    (n : ℕ) (hn : n ≥ 4)
    (h : terminalStage7StandardCoordinateGoal n hn) :
    terminalStage7StandardComparisonGoal n hn := by
  apply terminalStage7StandardComparison_of_generators n hn
  intro d t
  apply Finsupp.ext
  intro u
  rw [terminalStage7StandardCoboundary_single_one]
  exact h d t u

/-- Conversely, an operator equality always implies the corresponding
coefficient identities. The conditions are genuinely equivalent. -/
theorem terminalStage7StandardComparison_iff_coordinates
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7StandardComparisonGoal n hn ↔
      terminalStage7StandardCoordinateGoal n hn := by
  constructor
  · intro h d t u
    have hh := congrArg
      (fun f : terminalStage7DualCochains n (d + 1) →ₗ[ℤ]
        terminalStage7DualCochains n d =>
          (f (Finsupp.single t (1 : ℤ))) u) (h d)
    rw [terminalStage7StandardCoboundary_single_one] at hh
    exact hh
  · exact terminalStage7StandardComparison_of_coordinates n hn

/-- The standard comparison is equivalent to the ordinary chain-map
square for the signed complementation equivalence. Therefore the final
finite-sum proof will directly give the desired Alexander chain map. -/
theorem terminalStage7StandardComparison_iff_signed_chain_map
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7StandardComparisonGoal n hn ↔
    (∀ d (c : terminalStage7RelativeChains n hn (d + 1)),
      terminalStage7StandardCoboundary n d
        (terminalStage7SignedComplementEquiv n hn (d + 1) c) =
      terminalStage7SignedComplementEquiv n hn d
        (terminalStage7RelativeBoundary n hn d c)) := by
  constructor
  · intro h d c
    rw [h d]
    exact terminalStage7SignedComplementEquiv_boundary n hn d c
  · intro h d
    apply LinearMap.ext
    intro x
    obtain ⟨c, rfl⟩ :=
      (terminalStage7SignedComplementEquiv n hn (d + 1)).surjective x
    exact (h d c).trans
      (terminalStage7SignedComplementEquiv_boundary n hn d c).symm

/-! ## J. Degree bookkeeping at the actual 3-cut-complex range -/

/-- The homological degree i of an original simplicial chain corresponds
to cardinality i+1.  The relative shift uses cardinality i+2 and yields
the exact dual cohomological dimension 2n-i-3 (subject to the nonempty
face range). -/
theorem terminalStage7CompleteB_degree_shift
    (n : ℕ) (hn : n ≥ 4) (i : ℕ)
    (hi : i + 3 ≤ 2 * n)
    (s : terminalStage7MissingCutIndex n hn (i + 2)) :
    (terminalStage7MissingDualEquiv n hn (i + 2) s).1.card - 1 =
      2 * n - i - 3 := by
  have hc := (terminalStage7MissingDualEquiv n hn (i + 2) s).property.1
  omega

/-- The lower-skeleton bound, already established for the REAL cut
complex, is available in the same final package. -/
theorem terminalStage7CompleteB_low_skeleton
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n))
    (hs : s.card ≤ 2 * n - 5) :
    (mobiusCutComplex n hn).IsFace (s : Set (Vertex n)) :=
  terminalStage7_cut_contains_large_skeleton n hn s hs

/-! ## K. Final technical audit and the two missing *mathematical* bridges

An integral Alexander-duality isomorphism in the classical sense requires:
  (A) `terminalStage7StandardCoordinateGoal`: standard dual cochain
      coboundary equals the normalized transported relative boundary;
  (B) the connecting isomorphism for the full simplex / cut complex
      obtained from an actual short exact sequence of integral chain
      complexes, with the augmentation at degree zero;
  (C) the isomorphism between this combinatorial cochain complex and
      the standard simplicial (co)homology of the geometric realization,
      and a computation of the dual bouquet's integral cohomology.

Section M below contains a candidate *unconditional proof* of (A);
it is not certified until checked against the project's Lean toolchain.
Requirements (B) and (C) are not asserted as proved or added as axioms.
The main research theorem MUST NOT be presented as complete until the
actual relative LES, topological comparison, and homology computation
are formalized and verified.
-/

#check terminalStage7SignedComplementEquiv
#check terminalStage7SignedComplementEquiv_boundary
#check terminalStage7SignedComplement_cycles_and_boundaries
#check terminalStage7StandardCoordinateGoal
#check terminalStage7StandardComparison_iff_coordinates
#check terminalStage7StandardComparison_iff_signed_chain_map
#check terminalStage7CompleteB_degree_shift
#check terminalStage7CompleteB_low_skeleton
#print axioms terminalStage7SignedComplementEquiv_boundary
#print axioms terminalStage7SignedComplement_cycles_and_boundaries
#print axioms terminalStage7StandardComparison_iff_coordinates
#print axioms terminalStage7StandardComparison_iff_signed_chain_map

/-! ## L. Genuine coface-to-missing-facet equivalence

The following statements do not assume the outstanding operator comparison.
They are the geometric predicate equalities needed when reindexing the two
finite signed sums in the comparison proof.
-/

/-- A coface of a complementary dual face exists exactly when deleting
    the corresponding original vertex leaves a missing cut face.
    The statement is valid for *every* finite vertex set, without any
    cardinality or incidence assumptions. -/
theorem terminalStage7B_dual_coface_iff_missing_facet
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) (v : Vertex n) :
    (mobiusDualComplex n).IsFace
        ((insert v (Finset.univ \ s) : Finset (Vertex n)) : Set (Vertex n)) ↔
      ¬ (mobiusCutComplex n hn).IsFace
        ((s.erase v : Finset (Vertex n)) : Set (Vertex n)) := by
  classical
  have hcomp :
      (((insert v (Finset.univ \ s) : Finset (Vertex n)) :
          Set (Vertex n)))ᶜ =
        ((s.erase v : Finset (Vertex n)) : Set (Vertex n)) := by
    ext w
    simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase]
    tauto
  change ¬ IsCutFace n _ ↔ ¬ IsCutFace n _
  rw [hcomp]

/-- Every missing facet of a missing cut simplex gives a genuine coface
    of its complementary dual simplex, with the *same indexed simplex*
    as the one provided by the original missing-facet construction. -/
theorem terminalStage7B_missing_facet_gives_dual_coface
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1))
    (v : Vertex n) (hv : v ∈ s.1)
    (hm : ¬ (mobiusCutComplex n hn).IsFace
      ((s.1.erase v : Finset (Vertex n)) : Set (Vertex n))) :
    ∃ t : terminalStage7DualIndex n d,
      t.1 = insert v (terminalStage7MissingDualEquiv n hn (d + 1) s).1 ∧
      t = terminalStage7MissingDualEquiv n hn d
        (terminalStage7MissingFacet n hn d s v hv hm) := by
  classical
  refine ⟨terminalStage7MissingDualEquiv n hn d
      (terminalStage7MissingFacet n hn d s v hv hm), ?_, rfl⟩
  change Finset.univ \ (s.1.erase v) = insert v (Finset.univ \ s.1)
  exact terminalStage7_complement_erase n s.1 v

/-- Exact integer coefficient relation for corresponding original
    facets and dual cofaces. This is the sign component of the
    Alexander chain/cochain map, with no extra assumptions. -/
theorem terminalStage7B_signed_dual_coface
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1))
    (v : Vertex n) (hv : v ∈ s.1) :
    terminalStage7OrientationSign n s.1 *
        terminalStage7IncidenceSign n
          (terminalStage7MissingDualEquiv n hn (d + 1) s).1 v =
      terminalStage7IncidenceSign n s.1 v *
        terminalStage7OrientationSign n (s.1.erase v) := by
  change terminalStage7OrientationSign n s.1 *
      terminalStage7IncidenceSign n (Finset.univ \ s.1) v = _
  rw [terminalStage7_signed_incidence n s.1 v hv]
  rw [mul_comm]

#check terminalStage7B_dual_coface_iff_missing_facet
#check terminalStage7B_missing_facet_gives_dual_coface
#check terminalStage7B_signed_dual_coface
#print axioms terminalStage7B_dual_coface_iff_missing_facet
#print axioms terminalStage7B_missing_facet_gives_dual_coface


/-! ## M0. Reindexing dependent attached sums -/

/-- Reindex a sum over `Finset.attach` without rewriting a dependent
    membership proof inside a summand.  Equality of the underlying sets
    and proof irrelevance justify this transport. -/
private theorem terminalStage7B_attach_sum_congr
    {α β : Type*} [AddCommMonoid β]
    {a b : Finset α} (hab : a = b)
    (f : (x : α) → x ∈ a → β)
    (g : (x : α) → x ∈ b → β)
    (hfg : ∀ x (ha : x ∈ a) (hb : x ∈ b), f x ha = g x hb) :
    a.attach.sum (fun x => f x.1 x.2) =
      b.attach.sum (fun x => g x.1 x.2) := by
  cases hab
  apply Finset.sum_congr rfl
  intro x hx
  exact hfg x.1 x.2 x.2

/-! ## M. B1: comparison with the INDEPENDENT standard coface operator

These proofs work with the actual existing-face predicates, signed finite sums,
and the genuine relative chain differential.  Crucially, the standard
coboundary is *not* redefined to be the transported differential.

`terminalStage7B_standard_comparison` is the unconditional Stage-B1 goal:
there is no hypothesis stating equality of operators or coefficients.
-/

/-- Expansion of the signed complement of one genuine relative boundary
as an oriented sum of complementary cofaces. -/
theorem terminalStage7B_signed_relative_generator_expansion
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1)) :
    terminalStage7SignedComplementEquiv n hn d
        (terminalStage7RelativeBoundaryGenerator n hn d s) =
      ∑ w ∈ s.1.attach,
        @dite _ (¬ (mobiusCutComplex n hn).IsFace
              ((s.1.erase w.1 : Finset (Vertex n)) : Set (Vertex n)))
          (Classical.propDecidable _)
          (fun hm => Finsupp.single
            (terminalStage7MissingDualEquiv n hn d
              (terminalStage7MissingFacet n hn d s w.1 w.2 hm))
            (terminalStage7IncidenceSign n s.1 w.1 *
              terminalStage7OrientationSign n (s.1.erase w.1)))
          (fun _ => 0) := by
  classical
  unfold terminalStage7RelativeBoundaryGenerator
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases hm : ¬ (mobiusCutComplex n hn).IsFace
      ((s.1.erase w.1 : Finset (Vertex n)) : Set (Vertex n))
  · simp only [dite_eq_left hm]
    rw [terminalStage7SignedComplementEquiv_single]
    rfl
  · have hp : (mobiusCutComplex n hn).IsFace
        ((s.1.erase w.1 : Finset (Vertex n)) : Set (Vertex n)) :=
      not_not.mp hm
    simp only [dite_eq_right hm, map_zero]

/-- A reindexing of the independently defined ordinary coface sum.
Its coefficients agree with the sign-twisted relative boundary coefficients
by the integer orientation identity and the actual face/coface equivalence. -/
theorem terminalStage7B_standard_generator_expansion
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1)) :
    terminalStage7OrientationSign n s.1 •
        terminalStage7StandardCofaceGenerator n d
          (terminalStage7MissingDualEquiv n hn (d + 1) s) =
      ∑ w ∈ s.1.attach,
        @dite _ (¬ (mobiusCutComplex n hn).IsFace
              ((s.1.erase w.1 : Finset (Vertex n)) : Set (Vertex n)))
          (Classical.propDecidable _)
          (fun hm => Finsupp.single
            (terminalStage7MissingDualEquiv n hn d
              (terminalStage7MissingFacet n hn d s w.1 w.2 hm))
            (terminalStage7IncidenceSign n s.1 w.1 *
              terminalStage7OrientationSign n (s.1.erase w.1)))
          (fun _ => 0) := by
  classical
  let t := terminalStage7MissingDualEquiv n hn (d + 1) s
  have hs : Finset.univ \ t.1 = s.1 := by
    change Finset.univ \ (Finset.univ \ s.1) = s.1
    exact terminalStage7_complement_complement n s.1
  change terminalStage7OrientationSign n s.1 •
      ((Finset.univ \ t.1).attach.sum (fun w =>
        if hf : (mobiusDualComplex n).IsFace
            ((insert w.1 t.1 : Finset (Vertex n)) : Set (Vertex n)) then
          Finsupp.single (terminalStage7DualInsert n d t w.1 w.2 hf)
            (terminalStage7IncidenceSign n t.1 w.1)
        else 0)) = _
  have hsum :
      (Finset.univ \ t.1).attach.sum (fun w =>
        if hf : (mobiusDualComplex n).IsFace
            ((insert w.1 t.1 : Finset (Vertex n)) : Set (Vertex n)) then
          Finsupp.single (terminalStage7DualInsert n d t w.1 w.2 hf)
            (terminalStage7IncidenceSign n t.1 w.1)
        else 0) =
      s.1.attach.sum (fun w =>
        if hf : (mobiusDualComplex n).IsFace
            ((insert w.1 t.1 : Finset (Vertex n)) : Set (Vertex n)) then
          Finsupp.single (terminalStage7DualInsert n d t w.1
            (by rw [hs]; exact w.2) hf)
            (terminalStage7IncidenceSign n t.1 w.1)
        else 0) := by
    refine terminalStage7B_attach_sum_congr hs
      (fun x hx =>
        if hf : (mobiusDualComplex n).IsFace
            ((insert x t.1 : Finset (Vertex n)) : Set (Vertex n)) then
          Finsupp.single (terminalStage7DualInsert n d t x hx hf)
            (terminalStage7IncidenceSign n t.1 x)
        else 0)
      (fun x hx =>
        if hf : (mobiusDualComplex n).IsFace
            ((insert x t.1 : Finset (Vertex n)) : Set (Vertex n)) then
          Finsupp.single (terminalStage7DualInsert n d t x
            (by rw [hs]; exact hx) hf)
            (terminalStage7IncidenceSign n t.1 x)
        else 0)
      (fun x hx hy => rfl)
  rw [hsum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have hface :
      (¬ (mobiusCutComplex n hn).IsFace
         ((s.1.erase w.1 : Finset (Vertex n)) : Set (Vertex n))) ↔
      (mobiusDualComplex n).IsFace
        ((insert w.1 t.1 : Finset (Vertex n)) : Set (Vertex n)) := by
    simpa only [t] using
      terminalStage7_missing_facet_iff_dual_coface n hn d s w.1 w.2
  by_cases hm : ¬ (mobiusCutComplex n hn).IsFace
      ((s.1.erase w.1 : Finset (Vertex n)) : Set (Vertex n))
  · have hf : (mobiusDualComplex n).IsFace
        ((insert w.1 t.1 : Finset (Vertex n)) : Set (Vertex n)) :=
      hface.mp hm
    have hvdual : w.1 ∈ Finset.univ \ t.1 := by
      rw [hs]
      exact w.2
    simp only [dite_eq_left hf]
    have hind :
        terminalStage7DualInsert n d t w.1 hvdual hf =
        terminalStage7MissingDualEquiv n hn d
          (terminalStage7MissingFacet n hn d s w.1 w.2 hm) := by
      apply Subtype.ext
      change insert w.1 (Finset.univ \ s.1) =
        Finset.univ \ (s.1.erase w.1)
      exact (terminalStage7_complement_erase n s.1 w.1).symm
    rw [hind]
    rw [dite_eq_left hm]
    simp only [Finsupp.smul_single, smul_eq_mul]
    congr 1
    exact terminalStage7B_signed_dual_coface n hn d s w.1 w.2
  · have hnf : ¬ (mobiusDualComplex n).IsFace
        ((insert w.1 t.1 : Finset (Vertex n)) : Set (Vertex n)) :=
      fun hf => hm (hface.mpr hf)
    have hcut : (mobiusCutComplex n hn).IsFace
        ((s.1.erase w.1 : Finset (Vertex n)) : Set (Vertex n)) :=
      not_not.mp hm
    -- On this branch neither the dual coface nor the missing facet exists.
    -- Their two contributions therefore vanish identically.
    simp only [dite_eq_right hnf, smul_zero]
    simp only [dite_eq_right hm]

/-- B1 on the genuine generators of the relative chain complex. -/
theorem terminalStage7B_standard_chain_map_single
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1)) :
    terminalStage7StandardCoboundary n d
        (terminalStage7SignedComplementEquiv n hn (d + 1)
          (Finsupp.single s (1 : ℤ))) =
      terminalStage7SignedComplementEquiv n hn d
        (terminalStage7RelativeBoundary n hn d
          (Finsupp.single s (1 : ℤ))) := by
  rw [terminalStage7SignedComplementEquiv_single]
  simp only [one_mul]
  rw [terminalStage7StandardCoboundary_single]
  rw [terminalStage7RelativeBoundary_single_one]
  rw [terminalStage7B_standard_generator_expansion,
    terminalStage7B_signed_relative_generator_expansion]

/-- B1: the ordinary integer simplicial coboundary on the Alexander dual
is exactly the independently constructed, orientation-normalized
complement of the relative boundary, in EVERY degree. -/
theorem terminalStage7B_standard_comparison
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7StandardComparisonGoal n hn := by
  apply (terminalStage7StandardComparison_iff_signed_chain_map n hn).2
  intro d c
  have hlin :
      (terminalStage7StandardCoboundary n d).comp
        (terminalStage7SignedComplementEquiv n hn (d + 1)).toLinearMap =
      (terminalStage7SignedComplementEquiv n hn d).toLinearMap.comp
        (terminalStage7RelativeBoundary n hn d) := by
    apply Finsupp.lhom_ext
    intro s a
    change terminalStage7StandardCoboundary n d
        (terminalStage7SignedComplementEquiv n hn (d + 1)
          (Finsupp.single s a)) =
      terminalStage7SignedComplementEquiv n hn d
        (terminalStage7RelativeBoundary n hn d
          (Finsupp.single s a))
    have hcoef : (Finsupp.single s a :
        terminalStage7RelativeChains n hn (d + 1)) =
          a • Finsupp.single s (1 : ℤ) := by
      rw [Finsupp.smul_single_one]
    simp only [hcoef, map_smul]
    exact congrArg (fun x : terminalStage7DualCochains n d => a • x)
      (terminalStage7B_standard_chain_map_single n hn d s)
  exact congrArg (fun f : terminalStage7RelativeChains n hn (d + 1) →ₗ[ℤ]
      terminalStage7DualCochains n d => f c) hlin

/-- With the B1 comparison established, the ordinary dual coboundary
is an authentic differential over the integers (and not only mod 2). -/
theorem terminalStage7B_standard_coboundary_comp_eq_zero
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7StandardCoboundary n d).comp
      (terminalStage7StandardCoboundary n (d + 1)) = 0 := by
  exact terminalStage7StandardCoboundary_sq_zero_of_comparison
    n hn (terminalStage7B_standard_comparison n hn) d

#check terminalStage7B_standard_comparison
#print axioms terminalStage7B_standard_comparison
#print axioms terminalStage7B_standard_coboundary_comp_eq_zero

/-! ## N. B2: degreewise integral chain splitting for the simplex pair

The first part of the relative long exact sequence is purely algebraic:
for every cardinality d, all simplex generators split *canonically* into
faces belonging to K and faces absent from K.  The following are
unconditional constructions on ACTUAL finite face sets.  This section
is the degreewise prerequisite for the short exact sequence of CHAIN
COMPLEXES, but by itself it does not assert exactness of that sequence
or compute any absolute homology group.
-/

/-- All d-element subsets of the actual vertex set.  These index the
ordinary ordered d-vertex simplex chain groups, before passing to K. -/
def terminalStage7BFullSimplexIndex (n d : ℕ) :=
  {s : Finset (Vertex n) // s.card = d}

/-- The d-vertex faces actually contained in K. -/
def terminalStage7BPresentIndex (n : ℕ) (hn : n ≥ 4) (d : ℕ) :=
  {s : Finset (Vertex n) //
    s.card = d ∧ (mobiusCutComplex n hn).IsFace (s : Set (Vertex n))}

/-- Every d-vertex subset either belongs to K or is missing from K.
The result is a genuine equivalence of the finite indexing types. -/
noncomputable def terminalStage7BAllFacesPartition
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    Sum (terminalStage7BPresentIndex n hn d)
        (terminalStage7MissingCutIndex n hn d) ≃
      terminalStage7BFullSimplexIndex n d where
  toFun := fun x => match x with
    | .inl s => ⟨s.1, s.property.1⟩
    | .inr s => ⟨s.1, s.property.1⟩
  invFun := by
    classical
    intro s
    exact if h : (mobiusCutComplex n hn).IsFace (s.1 : Set (Vertex n)) then
      .inl ⟨s.1, s.property, h⟩
    else
      .inr ⟨s.1, s.property, h⟩
  left_inv := by
    intro x
    cases x with
    | inl s =>
        dsimp
        split_ifs with h
        · exact congrArg Sum.inl (Subtype.ext rfl)
        · exact False.elim (h s.property.2)
    | inr s =>
        dsimp
        split_ifs with h
        · exact False.elim (s.property.2 h)
        · exact congrArg Sum.inr (Subtype.ext rfl)
  right_inv := by
    intro s
    dsimp
    split_ifs with h
    · exact Subtype.ext rfl
    · exact Subtype.ext rfl

/-- Free integer module on all d-vertex simplices. -/
abbrev terminalStage7BFullSimplexChains (n d : ℕ) :=
  terminalStage7BFullSimplexIndex n d →₀ ℤ

/-- Free integer module on d-vertex faces of the cut complex. -/
abbrev terminalStage7BPresentChains
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :=
  terminalStage7BPresentIndex n hn d →₀ ℤ

/-- The degreewise integral splitting of the full simplex's basis
into present cut faces and missing cut faces.  This linear equivalence
is independent of, and does not assume, any connecting homomorphism. -/
noncomputable def terminalStage7BAllFacesLinearEquiv
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (Sum (terminalStage7BPresentIndex n hn d)
      (terminalStage7MissingCutIndex n hn d) →₀ ℤ) ≃ₗ[ℤ]
        terminalStage7BFullSimplexChains n d :=
  Finsupp.domLCongr (terminalStage7BAllFacesPartition n hn d)

/-- Finite bases for the three actual families of simplices.
    These instances are required already when *stating* cardinality
    theorems, before Lean enters their proofs. -/
noncomputable instance terminalStage7BFullSimplexIndex_fintype
    (n d : ℕ) : Fintype (terminalStage7BFullSimplexIndex n d) := by
  classical
  exact Fintype.subtype
    (Finset.univ.filter (fun s : Finset (Vertex n) => s.card = d))
    (by intro s; simp)

noncomputable instance terminalStage7BPresentIndex_fintype
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    Fintype (terminalStage7BPresentIndex n hn d) := by
  classical
  exact Fintype.subtype
    (Finset.univ.filter (fun s : Finset (Vertex n) =>
      s.card = d ∧ (mobiusCutComplex n hn).IsFace (s : Set (Vertex n))))
    (by intro s; simp)

noncomputable instance terminalStage7BMissingIndex_fintype
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    Fintype (terminalStage7MissingCutIndex n hn d) := by
  classical
  exact Fintype.subtype
    (Finset.univ.filter (fun s : Finset (Vertex n) =>
      s.card = d ∧ ¬ (mobiusCutComplex n hn).IsFace (s : Set (Vertex n))))
    (by intro s; simp)

/-- This degreewise decomposition preserves the number of integral
basis generators, including the empty and top degrees. -/
theorem terminalStage7BAllFaces_card_decomposition
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    Fintype.card (Sum (terminalStage7BPresentIndex n hn d)
      (terminalStage7MissingCutIndex n hn d)) =
    Fintype.card (terminalStage7BFullSimplexIndex n d) := by
  classical
  exact Fintype.card_congr (terminalStage7BAllFacesPartition n hn d)

/-- Missing generators vanish below the established high skeleton.
In these degrees there is no relative chain group at all. -/
theorem terminalStage7BRelativeChains_vanish_low
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (hd : d ≤ 2 * n - 5) :
    ∀ c : terminalStage7RelativeChains n hn d, c = 0 := by
  intro c
  exact terminalStage7_relativeChains_eq_zero_low n hn d hd c

#check terminalStage7BAllFacesPartition
#check terminalStage7BAllFacesLinearEquiv
#check terminalStage7BAllFaces_card_decomposition
#print axioms terminalStage7BAllFacesLinearEquiv

end MobiusTopology
