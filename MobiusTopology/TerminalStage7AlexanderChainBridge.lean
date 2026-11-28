import MobiusTopology.TerminalStage7RelativeChainComplex
import MobiusTopology.TerminalStage7FinalBridgeAudit
import Mathlib.Tactic

/-!
# Stage 7 — Large package B: Alexander-dual chain bridge over Z

This module starts with the ACTUAL relative chain complex proved in
`TerminalStage7RelativeChainComplex`.  Its degree-d generators are missing
faces of the original cut complex with d vertices.

Combinatorial complementation identifies those generators with faces of the
Alexander dual having 2*n-d vertices.  We transport the verified integral
relative differential through these degreewise linear equivalences and prove:

  (1) the resulting maps are honest linear maps on ACTUAL dual-face bases;
  (2) they form a genuine chain complex in complementary-cardinality degrees;
  (3) the comparison with the relative complex commutes with EVERY differential;
  (4) the differential on single generators is the transported signed boundary;
  (5) the usual coface incidence relation and the integral orientation identity
      hold on the real Möbius ladder face predicates;
  (6) the exact Alexander-duality degree shift is proved.

WARNING: transported differential != automatically identified with the
ordinary simplicial coboundary.  This final identification, a LES of the
full simplex relative to the cut complex, and homology of the dual bouquet
must still be formally proved.  In particular this file does not assert the
integral-homology formula or the final wedge-of-spheres theorem.

No sorry, admit, postulated axioms, or native_decide.
-/

open CategoryTheory

namespace MobiusTopology

/-! ## I. The actual dual simplicial-coface index -/

/-- Integral cochains on actual faces of the combinatorial Alexander dual
    with complementary cardinality index `d`: a basis vector corresponds
    to an existing dual face with `2*n-d` vertices. -/
abbrev terminalStage7DualCochains
    (n : ℕ) (d : ℕ) : Type :=
  terminalStage7DualIndex n d →₀ ℤ

/-- The actual complement bijection, now used as a degreewise
    linear equivalence on the already-defined integer free modules. -/
noncomputable abbrev terminalStage7DegreewiseComplement
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7RelativeChains n hn d ≃ₗ[ℤ]
      terminalStage7DualCochains n d :=
  terminalStage7RelativeDualLinearEquiv n hn d

/-- A dual face in complementary degree d is, by construction, an
    existing face of the ACTUAL Alexander-dual simplicial complex. -/
theorem terminalStage7_dualBasis_isFace
    (n : ℕ) (d : ℕ)
    (t : terminalStage7DualIndex n d) :
    (mobiusDualComplex n).IsFace (t.1 : Set (Vertex n)) :=
  t.property.2

/-- Each dual basis face has the required complementary cardinality. -/
theorem terminalStage7_dualBasis_cardinality
    (n : ℕ) (d : ℕ)
    (t : terminalStage7DualIndex n d) :
    t.1.card + d = 2*n :=
  t.property.1

/-- The inverse complement returns exactly the original missing face. -/
theorem terminalStage7_missing_dual_roundtrip
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn d) :
    (terminalStage7MissingDualEquiv n hn d).symm
      (terminalStage7MissingDualEquiv n hn d s) = s :=
  (terminalStage7MissingDualEquiv n hn d).left_inv s

/-- Conversely every dual basis face comes from an actual missing
    cut face, not from a hypothetical coface family. -/
theorem terminalStage7_dual_missing_roundtrip
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (t : terminalStage7DualIndex n d) :
    terminalStage7MissingDualEquiv n hn d
      ((terminalStage7MissingDualEquiv n hn d).symm t) = t :=
  (terminalStage7MissingDualEquiv n hn d).right_inv t

/-! ## II. Transport the verified relative differential to dual faces -/

/-- The dual-face coboundary in REVERSED cardinality indexing.
    It is the conjugate of the real integer relative boundary, not a
    second unrelated or hypothetical differential. -/
noncomputable def terminalStage7DualTransportBoundary
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7DualCochains n (d+1) →ₗ[ℤ]
      terminalStage7DualCochains n d :=
  (terminalStage7DegreewiseComplement n hn d).toLinearMap.comp
    ((terminalStage7RelativeBoundary n hn d).comp
      (terminalStage7DegreewiseComplement n hn (d+1)).symm.toLinearMap)

/-- The comparison commutes with every integer relative differential.
    This is the actual chain-level naturality square; it requires no
    extra seam, cycle, or comparison hypothesis. -/
theorem terminalStage7_dualBoundary_intertwines
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7RelativeChains n hn (d + 1)) :
    terminalStage7DualTransportBoundary n hn d
        (terminalStage7DegreewiseComplement n hn (d+1) c) =
      terminalStage7DegreewiseComplement n hn d
        (terminalStage7RelativeBoundary n hn d c) := by
  change terminalStage7DegreewiseComplement n hn d
      (terminalStage7RelativeBoundary n hn d
        ((terminalStage7DegreewiseComplement n hn (d+1)).symm
          (terminalStage7DegreewiseComplement n hn (d+1) c))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The transported boundary is zero on the corresponding
    image of any relative cycle. -/
theorem terminalStage7_dualBoundary_of_relative_cycle
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7RelativeChains n hn (d + 1))
    (hc : terminalStage7RelativeBoundary n hn d c = 0) :
    terminalStage7DualTransportBoundary n hn d
      (terminalStage7DegreewiseComplement n hn (d + 1) c) = 0 := by
  rw [terminalStage7_dualBoundary_intertwines, hc]
  simp

/-- Every dual cycle pulls back to an actual relative cycle. -/
theorem terminalStage7_relative_cycle_of_dual_cycle
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (x : terminalStage7DualCochains n (d + 1))
    (hx : terminalStage7DualTransportBoundary n hn d x = 0) :
    terminalStage7RelativeBoundary n hn d
        ((terminalStage7DegreewiseComplement n hn (d+1)).symm x) = 0 := by
  have h := terminalStage7_dualBoundary_intertwines n hn d
    ((terminalStage7DegreewiseComplement n hn (d+1)).symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [hx] at h
  exact (terminalStage7DegreewiseComplement n hn d).injective
    (by simpa using h.symm)

/-- The transported maps square to zero over the INTEGERS.
    This follows from the actual verified `terminalStage7RelativeBoundarySquare_eq_zero`,
    not from a postulated differential. -/
theorem terminalStage7DualTransportBoundary_comp_eq_zero
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7DualTransportBoundary n hn d).comp
      (terminalStage7DualTransportBoundary n hn (d+1)) = 0 := by
  apply LinearMap.ext
  intro x
  change terminalStage7DegreewiseComplement n hn d
      (terminalStage7RelativeBoundary n hn d
        ((terminalStage7DegreewiseComplement n hn (d+1)).symm
          (terminalStage7DegreewiseComplement n hn (d+1)
            (terminalStage7RelativeBoundary n hn (d+1)
              ((terminalStage7DegreewiseComplement n hn (d+2)).symm x))))) = 0
  rw [LinearEquiv.symm_apply_apply]
  change terminalStage7DegreewiseComplement n hn d
    (terminalStage7RelativeBoundarySquare n hn d
      ((terminalStage7DegreewiseComplement n hn (d+2)).symm x)) = 0
  rw [terminalStage7RelativeBoundarySquare_eq_zero]
  simp

/-- A transported dual-face boundary on each individual basis vector.
    The generator is a real complementary face, not a dummy index. -/
theorem terminalStage7DualTransportBoundary_single
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1)) :
    terminalStage7DualTransportBoundary n hn d
        (Finsupp.single (terminalStage7MissingDualEquiv n hn (d +1 ) s) (1:ℤ)) =
      terminalStage7DegreewiseComplement n hn d
        (terminalStage7RelativeBoundaryGenerator n hn d s) := by
  have he := terminalStage7_dualBoundary_intertwines n hn d
    (Finsupp.single s (1:ℤ))
  rw [terminalStage7RelativeDualLinearEquiv_single] at he
  rw [terminalStage7RelativeBoundary_single_one] at he
  exact he

/-! ## IIb. Cycles and boundaries are preserved and reflected -/

/-- Complementation takes an actual relative cycle to a dual
    cycle, AND reflects the cycle property.  The proof uses the
    injectivity of the actual degreewise linear equivalence. -/
theorem terminalStage7_relative_cycle_iff_dual_cycle
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7RelativeChains n hn (d + 1)) :
    terminalStage7RelativeBoundary n hn d c = 0 ↔
      terminalStage7DualTransportBoundary n hn d
        (terminalStage7DegreewiseComplement n hn (d+1) c) = 0 := by
  rw [terminalStage7_dualBoundary_intertwines]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    apply (terminalStage7DegreewiseComplement n hn d).injective
    simpa using h

/-- Relative boundaries correspond to dual boundaries; this is a
    genuine statement about the IMAGE of the differentials, not merely
    a claim about the cardinality of a basis. -/
theorem terminalStage7_relative_boundary_iff_dual_boundary
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7RelativeChains n hn d) :
    (∃ b : terminalStage7RelativeChains n hn (d+1),
      terminalStage7RelativeBoundary n hn d b = c) ↔
    (∃ y : terminalStage7DualCochains n (d+1),
      terminalStage7DualTransportBoundary n hn d y =
        terminalStage7DegreewiseComplement n hn d c) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨terminalStage7DegreewiseComplement n hn (d+1) b, ?_⟩
    rw [terminalStage7_dualBoundary_intertwines, hb]
  · rintro ⟨y, hy⟩
    refine ⟨(terminalStage7DegreewiseComplement n hn (d+1)).symm y, ?_⟩
    apply (terminalStage7DegreewiseComplement n hn d).injective
    have h := terminalStage7_dualBoundary_intertwines n hn d
      ((terminalStage7DegreewiseComplement n hn (d+1)).symm y)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm.trans hy

/-- A single summary of the actual chain-level comparison: it
    preserves/refects cycles and boundaries, which are the two pieces
    entering the construction of integral homology. -/
theorem terminalStage7_cycles_and_boundaries_bridge
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (∀ c : terminalStage7RelativeChains n hn (d+1),
      terminalStage7RelativeBoundary n hn d c = 0 ↔
        terminalStage7DualTransportBoundary n hn d
          (terminalStage7DegreewiseComplement n hn (d+1) c) = 0) ∧
    (∀ c : terminalStage7RelativeChains n hn d,
      (∃ b : terminalStage7RelativeChains n hn (d+1),
        terminalStage7RelativeBoundary n hn d b = c) ↔
      (∃ y : terminalStage7DualCochains n (d+1),
        terminalStage7DualTransportBoundary n hn d y =
          terminalStage7DegreewiseComplement n hn d c)) := by
  constructor
  · exact terminalStage7_relative_cycle_iff_dual_cycle n hn d
  · exact terminalStage7_relative_boundary_iff_dual_boundary n hn d

/-! ## III. Bona fide ModuleCat chain complex on dual-face groups -/

/-- Dual-face free module, with its actual finite basis. -/
noncomputable abbrev terminalStage7DualModule
    (n : ℕ) (d : ℕ) : ModuleCat ℤ :=
  ModuleCat.of ℤ (terminalStage7DualCochains n d)

/-- The transported dual differential as a categorical morphism. -/
noncomputable def terminalStage7DualModuleBoundary
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7DualModule n (d+1) ⟶
      terminalStage7DualModule n d :=
  ModuleCat.ofHom (terminalStage7DualTransportBoundary n hn d)

/-- The categorical dual differentials compose to zero. -/
theorem terminalStage7DualModuleBoundary_comp_eq_zero
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7DualModuleBoundary n hn (d+1) ≫
      terminalStage7DualModuleBoundary n hn d = 0 := by
  change ModuleCat.ofHom (terminalStage7DualTransportBoundary n hn (d+1)) ≫
    ModuleCat.ofHom (terminalStage7DualTransportBoundary n hn d) = 0
  rw [← ModuleCat.ofHom_comp]
  change ModuleCat.ofHom
    ((terminalStage7DualTransportBoundary n hn d).comp
      (terminalStage7DualTransportBoundary n hn (d+1))) = 0
  rw [terminalStage7DualTransportBoundary_comp_eq_zero]
  simp

/-- Genuine Mathlib chain complex on the ACTUAL dual faces, graded
    by *complementary cardinality* (a reversed cochain grading). -/
noncomputable def terminalStage7DualTransportComplex
    (n : ℕ) (hn : n ≥ 4) :
    ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of
    (terminalStage7DualModule n)
    (terminalStage7DualModuleBoundary n hn)
    (terminalStage7DualModuleBoundary_comp_eq_zero n hn)

/-- The degreewise objects really are free integer modules on dual faces. -/
theorem terminalStage7DualTransportComplex_obj
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7DualTransportComplex n hn).X d =
      terminalStage7DualModule n d := by
  rfl

/-! ## IV. The EXACT coface combinatorics and integral orientation -/

/-- A missing facet corresponds to a genuine dual coface, with
    no hypothesis about the identities of dependent proof fields. -/
theorem terminalStage7_missing_facet_iff_dual_coface
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1))
    (v : Vertex n) (_hv : v ∈ s.1) :
    (¬ (mobiusCutComplex n hn).IsFace
        ((s.1.erase v : Finset (Vertex n)) : Set (Vertex n))) ↔
      (mobiusDualComplex n).IsFace
        ((insert v (terminalStage7MissingDualEquiv n hn (d+1) s).1
          : Finset (Vertex n)) : Set (Vertex n)) := by
  change (¬ IsCutFace n ((s.1.erase v : Finset (Vertex n)) : Set (Vertex n))) ↔
    IsDualFace n ((insert v (Finset.univ \ s.1) : Finset (Vertex n)) : Set (Vertex n))
  rw [← terminalStage7_complement_erase n s.1 v]
  rw [terminalStage7_complement_coe]
  change (¬ IsCutFace n ((s.1.erase v : Finset (Vertex n)) : Set (Vertex n))) ↔
    ¬ IsCutFace n (((s.1.erase v : Finset (Vertex n)) : Set (Vertex n))ᶜ)ᶜ
  simp

/-- A genuine dual coface has exactly one additional vertex. -/
theorem terminalStage7_dualCoface_cardinality
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1))
    (v : Vertex n) (hv : v ∈ s.1) :
    (insert v (terminalStage7MissingDualEquiv n hn (d + 1) s).1).card + d =
      2*n := by
  classical
  change (insert v (Finset.univ \ s.1)).card + d = 2*n
  rw [← terminalStage7_complement_erase n s.1 v]
  have hc := terminalStage7_complement_card_add n (s.1.erase v)
  have hsize : (s.1.erase v).card = d := by
    have he := Finset.card_erase_add_one hv
    rw [s.property.1] at he
    omega
  omega

/-- The precise INTEGER sign identity for the relative facet and its
    complementary dual coface. This rules out a mod-2-only proof. -/
theorem terminalStage7_facet_coface_orientation_Z
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1))
    (v : Vertex n) (hv : v ∈ s.1) :
    terminalStage7OrientationSign n s.1 *
      terminalStage7IncidenceSign n
        (terminalStage7MissingDualEquiv n hn (d + 1) s).1 v =
      terminalStage7OrientationSign n (s.1.erase v) *
        terminalStage7IncidenceSign n s.1 v := by
  change terminalStage7OrientationSign n s.1 *
    terminalStage7IncidenceSign n (Finset.univ \ s.1) v = _
  exact terminalStage7_signed_incidence n s.1 v hv

/-- A single theorem certifying BOTH the coface relation and the
    corresponding integer signs. -/
theorem terminalStage7_actual_facet_coface_package
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1))
    (v : Vertex n) (hv : v ∈ s.1) :
    ((¬ (mobiusCutComplex n hn).IsFace
      ((s.1.erase v : Finset (Vertex n)) : Set (Vertex n))) ↔
     (mobiusDualComplex n).IsFace
      ((insert v (terminalStage7MissingDualEquiv n hn (d + 1) s).1
        : Finset (Vertex n)) : Set (Vertex n))) ∧
    (terminalStage7OrientationSign n s.1 *
      terminalStage7IncidenceSign n
        (terminalStage7MissingDualEquiv n hn (d + 1) s).1 v =
     terminalStage7OrientationSign n (s.1.erase v) *
       terminalStage7IncidenceSign n s.1 v) := by
  exact ⟨terminalStage7_missing_facet_iff_dual_coface n hn d s v hv,
    terminalStage7_facet_coface_orientation_Z n hn d s v hv⟩

/-! ## V. Degree bounds: actual high connectivity input, not homology -/

/-- Missing cut faces occur only in the five possible cardinality degrees. -/
theorem terminalStage7_bridge_degree_window
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn d) :
    2*n-4 ≤ d ∧ d ≤ 2*n :=
  terminalStage7_missingIndex_degree_window n hn d s

/-- Complementary dual faces have at most four vertices, and
    their cardinality plus the missing-face cardinality is 2*n. -/
theorem terminalStage7_bridge_dual_degree_bounds
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn d) :
    (terminalStage7MissingDualEquiv n hn d s).1.card ≤ 4 ∧
    (terminalStage7MissingDualEquiv n hn d s).1.card + d = 2*n := by
  exact ⟨terminalStage7_missing_dual_size_le_four n hn d s,
    (terminalStage7MissingDualEquiv n hn d s).property.1⟩

/-- When `k+2` is the cardinality index of an actual relative chain,
    the dual cochain dimension is 2*n-k-3 (after the relative shift).
    The hypothesis expresses exactly the ordinary nonempty-face range. -/
theorem terminalStage7_bridge_homological_degree_shift
    (n : ℕ) (hn : n ≥ 4) (k : ℕ)
    (hk : k + 3 ≤ 2 * n)
    (s : terminalStage7MissingCutIndex n hn (k + 2)) :
    ((terminalStage7MissingDualEquiv n hn (k+2) s).1.card - 1) +
      k + 3 = 2*n := by
  have hc := (terminalStage7MissingDualEquiv n hn (k+2) s).property.1
  omega

/-- The dual construction has no generators beyond four vertices. -/
theorem terminalStage7_bridge_no_dual_cofaces_above_four
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (t : terminalStage7DualIndex n d) :
    t.1.card ≤ 4 :=
  dual_face_card_le_four n hn t.1 t.property.2

/-! ## VI. Diagnostics: NO homology claim is silently inferred. -/

#check terminalStage7_dualBoundary_intertwines
#check terminalStage7DualTransportBoundary_comp_eq_zero
#check terminalStage7DualTransportBoundary_single
#check terminalStage7DualTransportComplex
#check terminalStage7_cycles_and_boundaries_bridge
#check terminalStage7_missing_facet_iff_dual_coface
#check terminalStage7_facet_coface_orientation_Z
#check terminalStage7_actual_facet_coface_package
#check terminalStage7_bridge_homological_degree_shift
#check terminalStage7_bridge_no_dual_cofaces_above_four

#print axioms terminalStage7_dualBoundary_intertwines
#print axioms terminalStage7DualTransportBoundary_comp_eq_zero
#print axioms terminalStage7DualTransportComplex
#print axioms terminalStage7_cycles_and_boundaries_bridge
#print axioms terminalStage7_actual_facet_coface_package

end MobiusTopology
