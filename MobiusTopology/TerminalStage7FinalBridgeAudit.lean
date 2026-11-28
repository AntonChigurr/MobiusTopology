import MobiusTopology.TerminalStage7IntegralHomologyPrelude
import Mathlib.Tactic

/-!
# Stage 7C: exact facet-cofacet orientation bridge and audit certificate

This module packages the ACTUAL combinatorial and topological results
proved so far. It does NOT assert an unconstructed Alexander-duality
chain isomorphism, integral homology calculation, or Whitehead theorem.

The exact remaining mathematical obligations are:
  (1) define signed relative differential and dual coboundary as actual
      homological complexes, and prove d_squared = 0;
  (2) lift the signed basis identity below to a chain equivalence;
  (3) use the full simplex / relative long exact sequence and the
      dual graph's integral cohomology to compute the cut homology;
  (4) establish the requisite connectivity and apply an applicable
      Hurewicz / Whitehead or an explicit CW argument for spheres.

No sorry, admit, axioms, native_decide, or postulated structure instances.
-/

namespace MobiusTopology

/-! ## 1. A genuinely missing relative facet and its dual cofacet. -/

/-- If a missing (d+1)-vertex cut face has a missing d-vertex facet,
then the latter has an actual index and its dual is obtained by
inserting the erased vertex. The signed coefficients agree over ℤ. -/
theorem terminalStage7_signed_relative_facet_dual_cofacet
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1))
    (v : Vertex n) (hv : v ∈ s.1)
    (hfacet : ¬ (mobiusCutComplex n hn).IsFace
      ((s.1.erase v : Finset (Vertex n)) : Set (Vertex n))) :
    ∃ r : terminalStage7MissingCutIndex n hn d,
      r.1 = s.1.erase v ∧
      (terminalStage7MissingDualEquiv n hn d r).1 =
        insert v (terminalStage7MissingDualEquiv n hn (d + 1) s).1 ∧
      terminalStage7OrientationSign n s.1 *
        terminalStage7IncidenceSign n
          (terminalStage7MissingDualEquiv n hn (d + 1) s).1 v =
      terminalStage7OrientationSign n r.1 *
        terminalStage7IncidenceSign n s.1 v := by
  classical
  have hcard : (s.1.erase v).card = d := by
    have h := Finset.card_erase_add_one hv
    rw [s.property.1] at h
    omega
  let r : terminalStage7MissingCutIndex n hn d :=
    ⟨s.1.erase v, hcard, hfacet⟩
  refine ⟨r, rfl, ?_, ?_⟩
  · change Finset.univ \ (s.1.erase v) =
      insert v (Finset.univ \ s.1)
    exact terminalStage7_complement_erase n s.1 v
  · change terminalStage7OrientationSign n s.1 *
      terminalStage7IncidenceSign n (Finset.univ \ s.1) v =
      terminalStage7OrientationSign n (s.1.erase v) *
        terminalStage7IncidenceSign n s.1 v
    exact terminalStage7_signed_incidence n s.1 v hv

/-! ## 2. The verified mathematical inputs, kept in one theorem. -/

/-- Exact current Stage 7 milestone. It asserts only four facts
supported by existing constructions:
  * the dual geometric realization is a bouquet of circles;
  * the cut complex contains the full (2n-6)-skeleton;
  * relative chain modules vanish below 2n-4;
  * the signed facet/cofacet identity holds for any missing facet.

This theorem is NOT the proposed wedge-of-higher-spheres theorem. -/
theorem terminalStage7_verified_inputs
    (n : ℕ) (hn : n ≥ 4) :
    Nonempty
      (ContinuousMap.HomotopyEquiv
        (RealizedComplex n (mobiusDualComplex n))
        (terminalBouquetSpace n hn)) ∧
    (∀ s : Finset (Vertex n), s.card ≤ 2 * n - 5 →
      (mobiusCutComplex n hn).IsFace (s : Set (Vertex n))) ∧
    (∀ d : ℕ, d ≤ 2 * n - 5 →
      ∀ c : terminalStage7RelativeChains n hn d, c = 0) ∧
    (∀ s : Finset (Vertex n), ∀ v : Vertex n, v ∈ s →
      terminalStage7OrientationSign n s *
        terminalStage7IncidenceSign n (Finset.univ \ s) v =
      terminalStage7OrientationSign n (s.erase v) *
        terminalStage7IncidenceSign n s v) := by
  refine ⟨terminalStage7_dual_bouquet_equivalent n hn,
    terminalStage7_cut_lower_skeleton_universal n hn,
    ?_, ?_⟩
  · intro d hd c
    exact terminalStage7_relativeChains_eq_zero_low n hn d hd c
  · intro s v hv
    exact terminalStage7_signed_incidence n s v hv

/-! ## 3. Audit. Nothing stronger is silently concluded. -/

#check terminalStage7_signed_relative_facet_dual_cofacet
#check terminalStage7_verified_inputs
#check terminalStage7_dual_bouquet_homotopyEquiv
#check terminalStage7RelativeDualLinearEquiv
#check terminalStage7_signed_incidence
#check terminalStage7_relativeChains_eq_zero_outside

#print axioms terminalStage7_signed_relative_facet_dual_cofacet
#print axioms terminalStage7_verified_inputs

end MobiusTopology
