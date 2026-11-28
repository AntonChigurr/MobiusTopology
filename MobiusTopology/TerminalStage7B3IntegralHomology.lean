import MobiusTopology.TerminalStage7B2FinalAcyclicity
import MobiusTopology.SpanningTreeCycleRank
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Tactic

/-!
# Stage 7 B3 — integral Alexander-dual homology bridge

This file is a SINGLE SOURCE MODULE extending the already-built B1 and B2.

Mathematical content:
* the genuine standard simplicial dual coboundary is packaged as a chain complex
  in complementary-cardinality degree;
* the signed complement is a chain isomorphism, not just a bijection of faces;
* combining it with the unconditional B2 connecting isomorphism gives
  integral reduced Alexander duality for the ACTUAL cut complex;
* complementary-degree arithmetic and the exact non-tree edge count are proved;
* the precise REMAINING cohomology computation is isolated in an explicit
  data structure, with conditional final integral-homology consequences.

IMPORTANT: This file does NOT prove the cohomology of the actual Alexander
 dual complex. The existence of `terminalStage7B3_DualCohomologyComputation`
 remains a mathematical obligation. It cannot be replaced by the count of
 non-tree edges; one must prove that the integral coboundary complex of the
 real dual simplicial complex has the stated homology, e.g. using actual
 collapse-induced chain equivalences and the tree/graph calculation.

No sorry/admit/axiom/opaque/constant/native_decide is introduced here.
This candidate must be compiled in the user's pinned Lean/Mathlib version.
-/

open CategoryTheory

namespace MobiusTopology

/-! ## A. Standard dual coboundary, with all integer signs -/

/-- The already established B1 operator comparison, now expressed directly
as a commutative square of genuine integral linear maps. -/
theorem terminalStage7B3_standard_signed_chain_map
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7StandardCoboundary n d).comp
        (terminalStage7SignedComplementEquiv n hn (d + 1)).toLinearMap =
      (terminalStage7SignedComplementEquiv n hn d).toLinearMap.comp
        (terminalStage7RelativeBoundary n hn d) := by
  calc
    (terminalStage7StandardCoboundary n d).comp
        (terminalStage7SignedComplementEquiv n hn (d + 1)).toLinearMap =
      (terminalStage7OrientedDualBoundary n hn d).comp
        (terminalStage7SignedComplementEquiv n hn (d + 1)).toLinearMap := by
          rw [(terminalStage7B_standard_comparison n hn) d]
    _ = (terminalStage7SignedComplementEquiv n hn d).toLinearMap.comp
        (terminalStage7RelativeBoundary n hn d) :=
          terminalStage7SignedComplementEquiv_boundary_linear n hn d

/-- B1 identifies genuine relative cycles with genuine STANDARD dual cocycles. -/
theorem terminalStage7B3_relative_cycle_iff_dual_cocycle
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7RelativeChains n hn (d + 1)) :
    terminalStage7RelativeBoundary n hn d c = 0 ↔
      terminalStage7StandardCoboundary n d
        (terminalStage7SignedComplementEquiv n hn (d + 1) c) = 0 := by
  rw [(terminalStage7B_standard_comparison n hn) d]
  exact terminalStage7SignedComplement_cycle_iff n hn d c

/-- The same statement for ACTUAL images: quotienting by boundaries
is compatible with the standard dual coboundary. -/
theorem terminalStage7B3_relative_boundary_iff_dual_coboundary
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7RelativeChains n hn d) :
    (∃ b : terminalStage7RelativeChains n hn (d + 1),
      terminalStage7RelativeBoundary n hn d b = c) ↔
    (∃ y : terminalStage7DualCochains n (d + 1),
      terminalStage7StandardCoboundary n d y =
        terminalStage7SignedComplementEquiv n hn d c) := by
  rw [(terminalStage7B_standard_comparison n hn) d]
  exact terminalStage7SignedComplement_boundary_iff n hn d c

/-! ## B. Honest chain complex on the standard cochain groups -/

noncomputable abbrev terminalStage7B3_dualModule
    (n d : ℕ) : ModuleCat ℤ :=
  ModuleCat.of ℤ (terminalStage7DualCochains n d)

noncomputable def terminalStage7B3_dualModuleBoundary
    (n d : ℕ) :
    terminalStage7B3_dualModule n (d + 1) ⟶
      terminalStage7B3_dualModule n d :=
  ModuleCat.ofHom (terminalStage7StandardCoboundary n d)

/-- Square-zero follows from the independently checked B1 comparison,
not from a manufactured or transported replacement differential. -/
theorem terminalStage7B3_dualModuleBoundary_sq_zero
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7B3_dualModuleBoundary n (d + 1) ≫
      terminalStage7B3_dualModuleBoundary n d = 0 := by
  change ModuleCat.ofHom (terminalStage7StandardCoboundary n (d + 1)) ≫
    ModuleCat.ofHom (terminalStage7StandardCoboundary n d) = 0
  rw [← ModuleCat.ofHom_comp]
  change ModuleCat.ofHom
    ((terminalStage7StandardCoboundary n d).comp
      (terminalStage7StandardCoboundary n (d + 1))) = 0
  rw [terminalStage7B_standard_coboundary_comp_eq_zero n hn d]
  simp

/-- This is the STANDARD signed cochain complex on the ACTUAL Alexander
 dual, indexed by complementary face cardinality, as a CHAIN complex. -/
noncomputable def terminalStage7B3_dualChainComplex
    (n : ℕ) (hn : n ≥ 4) : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of
    (terminalStage7B3_dualModule n)
    (terminalStage7B3_dualModuleBoundary n)
    (terminalStage7B3_dualModuleBoundary_sq_zero n hn)

/-! ## C. Upgrade degreewise signed complementation to a chain isomorphism -/

/-- A genuine chain morphism on all integer chains and all degrees. -/
noncomputable def terminalStage7B3_signedChainMap
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7RelativeChainComplex n hn ⟶
      terminalStage7B3_dualChainComplex n hn :=
  ChainComplex.ofHom
    (fun d => ModuleCat.ofHom
      (terminalStage7SignedComplementEquiv n hn d).toLinearMap)
    (by
      intro d
      simp only [terminalStage7RelativeChainComplex,
        terminalStage7B3_dualChainComplex, ChainComplex.of_d]
      change ModuleCat.ofHom
          (terminalStage7SignedComplementEquiv n hn (d + 1)).toLinearMap ≫
            ModuleCat.ofHom (terminalStage7StandardCoboundary n d) =
        ModuleCat.ofHom (terminalStage7RelativeBoundary n hn d) ≫
          ModuleCat.ofHom
            (terminalStage7SignedComplementEquiv n hn d).toLinearMap
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
      exact congrArg ModuleCat.ofHom
        (terminalStage7B3_standard_signed_chain_map n hn d))

/-- Every component is an isomorphism because its underlying integral
linear map is exactly the signed-complement linear equivalence. -/
theorem terminalStage7B3_signedChainMap_component_isIso
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    IsIso ((terminalStage7B3_signedChainMap n hn).f d) := by
  change IsIso
    ((terminalStage7SignedComplementEquiv n hn d).toModuleIso.hom)
  infer_instance

/-- The corresponding isomorphism of the ENTIRE complexes. -/
noncomputable def terminalStage7B3_signedChainIso
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7RelativeChainComplex n hn ≅
      terminalStage7B3_dualChainComplex n hn := by
  let f := terminalStage7B3_signedChainMap n hn
  have hcomponents : ∀ d : ℕ, IsIso (f.f d) := by
    intro d
    exact terminalStage7B3_signedChainMap_component_isIso n hn d
  letI : ∀ d : ℕ, IsIso (f.f d) := hcomponents
  letI : IsIso f := HomologicalComplex.Hom.isIso_of_components f
  exact asIso f

/-- ACTUAL integral homology, not merely cycles and boundaries, is
isomorphic in each cardinality degree. -/
noncomputable def terminalStage7B3_relativeDualHomologyIso
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7RelativeChainComplex n hn).homology d ≅
      (terminalStage7B3_dualChainComplex n hn).homology d :=
  HomologicalComplex.homologyMapIso
    (terminalStage7B3_signedChainIso n hn) d

/-! ## D. The unconditional integral Alexander-duality homology shift -/

/-- The key unconditional B3 bridge. Because B2 uses augmented chain
complexes, the source is REDUCED simplicial homology. A simplex with d
vertices is in simplicial dimension d-1. The dual chain complex uses
complementary cardinality, so this is the correct 2*n-i-3 shift. -/
noncomputable def terminalStage7B3_cutHomologyDualIso
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7B2C_presentChainComplex n hn).homology d ≅
      (terminalStage7B3_dualChainComplex n hn).homology (d + 1) :=
  (terminalStage7B2D_unconditional_homology_shift n hn d).symm ≪≫
    (terminalStage7B3_relativeDualHomologyIso n hn (d + 1))

/-- The source simplicial degree i corresponds to the ordinary dual
cohomological degree 2*n-i-3, for any relevant nonempty dual face. -/
theorem terminalStage7B3_cardinality_degree_arithmetic
    (n i : ℕ) (hi : i + 3 ≤ 2 * n) :
    (2 * n - (i + 2)) - 1 = 2 * n - i - 3 := by
  omega

/-- The top homology degree of K (in cardinality indexing) is exactly
one lower than the dual degree indexing the cocycles on graph edges. -/
theorem terminalStage7B3_top_degree
    (n : ℕ) (hn : n ≥ 4) :
    (2 * n - 3) + 1 = 2 * n - 2 := by
  omega

/-- A useful normal form for testing all non-top degrees. -/
theorem terminalStage7B3_top_degree_iff
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    d + 1 = 2 * n - 2 ↔ d = 2 * n - 3 := by
  omega

/-! ## E. Support bounds and vanishing chain GROUPS (not homology guesses) -/

/-- There cannot be a dual basis face with more than four vertices. -/
theorem terminalStage7B3_no_dual_index_below
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (hd : d + 4 < 2 * n)
    (s : terminalStage7DualIndex n d) : False := by
  have hc := terminalStage7_dualBasis_cardinality n d s
  have hb := terminalStage7_bridge_no_dual_cofaces_above_four n hn d s
  omega

/-- In these complementary degrees the full dual COCHAIN GROUP is zero. -/
theorem terminalStage7B3_dualCochains_zero_below
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (hd : d + 4 < 2 * n)
    (c : terminalStage7DualCochains n d) : c = 0 := by
  classical
  apply Finsupp.ext
  intro s
  exact False.elim (terminalStage7B3_no_dual_index_below n hn d hd s)

/-- Missing faces below the large verified skeleton give ZERO relative
chains, a stronger statement than a mere homological vanishing claim. -/
theorem terminalStage7B3_relativeChains_zero_below
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (hd : d ≤ 2 * n - 5)
    (c : terminalStage7RelativeChains n hn d) : c = 0 :=
  terminalStage7BRelativeChains_vanish_low n hn d hd c

/-! ## F. Exact finite graph cycle rank, over integers and naturals -/

/-- The basis of non-tree edges, not just a numerical expression.
It is the correct free-module carrier in a graph cohomology theorem. -/
abbrev terminalStage7B3_nonTreeEdgeIndex
    (n : ℕ) (hn : n ≥ 4) : Type :=
  {e : Sym2 (Vertex n) // e ∈ fifthStageNonTreeEdges n hn}

noncomputable abbrev terminalStage7B3_predictedTopModule
    (n : ℕ) (hn : n ≥ 4) : ModuleCat ℤ :=
  ModuleCat.of ℤ (terminalStage7B3_nonTreeEdgeIndex n hn →₀ ℤ)

/-- A subtraction-free exact rank identity, safe even in Nat arithmetic. -/
theorem terminalStage7B3_cycle_rank_add
    (n : ℕ) (hn : n ≥ 4) :
    (fifthStageNonTreeEdges n hn).card + 8 * n =
      2 * n * n + 1 :=
  fifthStageNonTreeEdges_card_add n hn

/-- The expected multiplicity of the spheres as an INTEGER identity. -/
theorem terminalStage7B3_cycle_rank_int
    (n : ℕ) (hn : n ≥ 4) :
    ((fifthStageNonTreeEdges n hn).card : ℤ) =
      2 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 1 :=
  fifthStageNonTreeEdges_card_int n hn

/-! ## G. Precisely isolated OPEN graph/dual-cohomology computation -/

/-- DATA NEEDED TO FINISH B3. This is an explicit hypothesis carrier,
NOT an axiom and NOT a proof of the required calculation. Proving this
structure inhabited without any hypotheses is the remaining B3 task.

The top degree 2*n-2 corresponds to 1-cochains of the dual simplicial
complex; its reduced H^0 is zero, since the dual graph is connected.
All other degrees must have zero homology, including the tetrahedra and
triangles that are eliminated only by actual elementary collapses. -/
structure terminalStage7B3_DualCohomologyComputation
    (n : ℕ) (hn : n ≥ 4) where
  vanishing : ∀ d : ℕ, d ≠ 2 * n - 2 →
    Limits.IsZero ((terminalStage7B3_dualChainComplex n hn).homology d)
  topIso :
    (terminalStage7B3_dualChainComplex n hn).homology (2 * n - 2) ≅
      terminalStage7B3_predictedTopModule n hn

/-- CONDITIONAL exact top homology group of the ACTUAL original cut
complex, with no artificial redefinition of the source complex. -/
noncomputable def terminalStage7B3_topCutHomologyIso_of_graphCohomology
    (n : ℕ) (hn : n ≥ 4)
    (h : terminalStage7B3_DualCohomologyComputation n hn) :
    (terminalStage7B2C_presentChainComplex n hn).homology (2 * n - 3) ≅
      terminalStage7B3_predictedTopModule n hn :=
  (terminalStage7B3_cutHomologyDualIso n hn (2 * n - 3)) ≪≫
    eqToIso (congrArg
      (fun k : ℕ => (terminalStage7B3_dualChainComplex n hn).homology k)
      (terminalStage7B3_top_degree n hn)) ≪≫
    h.topIso

/-- CONDITIONAL vanishing in all other degrees; the exact place where
the actual graph cohomology computation is needed remains visible. -/
theorem terminalStage7B3_cutHomology_isZero_of_graphCohomology
    (n : ℕ) (hn : n ≥ 4)
    (h : terminalStage7B3_DualCohomologyComputation n hn)
    (d : ℕ) (hd : d ≠ 2 * n - 3) :
    Limits.IsZero
      ((terminalStage7B2C_presentChainComplex n hn).homology d) := by
  have hnot : d + 1 ≠ 2 * n - 2 := by
    intro heq
    exact hd ((terminalStage7B3_top_degree_iff n hn d).mp heq)
  exact Limits.IsZero.of_iso
    (h.vanishing (d + 1) hnot)
    (terminalStage7B3_cutHomologyDualIso n hn d)

/-! ## H. Explicit audit of what was proved vs. what remains -/

#check terminalStage7B3_standard_signed_chain_map
#check terminalStage7B3_relative_cycle_iff_dual_cocycle
#check terminalStage7B3_relative_boundary_iff_dual_coboundary
#check terminalStage7B3_dualChainComplex
#check terminalStage7B3_signedChainIso
#check terminalStage7B3_relativeDualHomologyIso
#check terminalStage7B3_cutHomologyDualIso
#check terminalStage7B3_cycle_rank_int
#check terminalStage7B3_DualCohomologyComputation
#check terminalStage7B3_topCutHomologyIso_of_graphCohomology
#check terminalStage7B3_cutHomology_isZero_of_graphCohomology

#print axioms terminalStage7B3_standard_signed_chain_map
#print axioms terminalStage7B3_signedChainIso
#print axioms terminalStage7B3_cutHomologyDualIso
#print axioms terminalStage7B3_cycle_rank_int

end MobiusTopology
