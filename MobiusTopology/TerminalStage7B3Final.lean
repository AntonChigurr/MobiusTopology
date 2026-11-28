import MobiusTopology.TerminalStage7B2FinalAcyclicity
import MobiusTopology.SpanningTreeCycleRank
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Stage 7 B3 — single-file proof development and exact remaining obligation

This file is a SINGLE SOURCE MODULE extending the already-built B1 and B2.

STATUS: STATIC REPAIR CANDIDATE, NOT KERNEL-VERIFIED.
A proposed unconditional B3 theorem and its prerequisite comparisons
are included in sections BL–BT. Compilation and axiom audit are still
required in the user's pinned Lean/mathlib environment.

The later proof repairs in this file have NOT been checked by Lean.


Mathematical content:
* the genuine standard simplicial dual coboundary is packaged as a chain complex
  in complementary-cardinality degree;
* the signed complement is a chain isomorphism, not just a bijection of faces;
* combining it with the unconditional B2 connecting isomorphism gives
  integral reduced Alexander duality for the ACTUAL cut complex;
* complementary-degree arithmetic and the exact non-tree edge count are proved;
* the precise REMAINING cohomology computation is isolated in an explicit
  data structure, with conditional final integral-homology consequences.

IMPORTANT: Section BT supplies a FULL-COMPUTATION CANDIDATE, but all
 newly added sections BL–BT are still UNCOMPILED here.  The existence
 of a theorem declaration in an unverified text file does not certify
 the requested mathematical result.  A successful Lean build and
 #print axioms audit without sorryAx are mandatory.

No unproved declarations are introduced here.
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

/-- Normal form for a real consecutive differential in the dual chain complex. -/
@[simp] theorem terminalStage7B3_dualComplex_d_succ
    (n : ℕ) (hn : n ≥ 4) (k : ℕ) :
    ModuleCat.Hom.hom
        ((terminalStage7B3_dualChainComplex n hn).d (k + 1) k) =
      terminalStage7StandardCoboundary n k := by
  simp [terminalStage7B3_dualChainComplex,
    terminalStage7B3_dualModuleBoundary, ChainComplex.of_d]
  rfl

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


/-!
## I. Additional unconditional degree-window lemmas

These results use the actual dual-face predicate.  They are independent of
any unproved assertion about homology or elementary-collapse invariance.
-/

/-- Every dual cochain basis vector belongs to the five relevant
complementary-cardinality degrees.  In particular no vertex subset with
more than four elements can appear in the Alexander dual. -/
theorem terminalStage7B3_dual_index_degree_window
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7DualIndex n d) :
    d ≤ 2 * n ∧ 2 * n ≤ d + 4 := by
  have hcard := terminalStage7_dualBasis_cardinality n d s
  have hbound := terminalStage7_bridge_no_dual_cofaces_above_four n hn d s
  omega

/-- No dual basis exists in a degree greater than the size of the
entire vertex set. -/
theorem terminalStage7B3_no_dual_index_above
    (n d : ℕ) (hd : 2 * n < d)
    (s : terminalStage7DualIndex n d) : False := by
  have hc := terminalStage7_dualBasis_cardinality n d s
  omega

/-- Every standard dual cochain group beyond its last possible
complementary degree is trivial, in the literal sense that all elements
of the free module are zero. -/
theorem terminalStage7B3_dualCochains_zero_above
    (n d : ℕ) (hd : 2 * n < d)
    (c : terminalStage7DualCochains n d) : c = 0 := by
  classical
  apply Finsupp.ext
  intro s
  exact False.elim (terminalStage7B3_no_dual_index_above n d hd s)

/-- No dual basis index exists outside the five-degree window. -/
theorem terminalStage7B3_no_dual_index_outside_window
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (h : d + 4 < 2 * n ∨ 2 * n < d)
    (s : terminalStage7DualIndex n d) : False := by
  rcases h with hl | hr
  · exact terminalStage7B3_no_dual_index_below n hn d hl s
  · exact terminalStage7B3_no_dual_index_above n d hr s

/-- The corresponding integral cochain groups are zero outside the
five-degree window.  This is a statement about CHAIN GROUPS, and is not
confused with cohomology vanishing inside the window. -/
theorem terminalStage7B3_dualCochains_zero_outside_window
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (h : d + 4 < 2 * n ∨ 2 * n < d)
    (c : terminalStage7DualCochains n d) : c = 0 := by
  classical
  apply Finsupp.ext
  intro s
  exact False.elim
    (terminalStage7B3_no_dual_index_outside_window n hn d h s)

/-- Degree labels in B3 are complementary *cardinalities*. -/
theorem terminalStage7B3_top_cut_cardinality_is_top_dim_plus_one
    (n : ℕ) (hn : n ≥ 4) :
    (2 * n - 4) + 1 = 2 * n - 3 := by
  omega

/-- An elementary check against the claimed Alexander-duality shift:
the original simplicial degree 2*n-4 corresponds to complementary
dual cohomological degree one. -/
theorem terminalStage7B3_Alexander_top_shift
    (n : ℕ) (hn : n ≥ 4) :
    2 * n - (2 * n - 4) - 3 = 1 := by
  omega

/-!
## J. The exact integral cycle rank and the Euler-characteristic check

The rank is already supported by the certified spanning-tree count.
These lemmas normalize its arithmetic but do NOT infer cohomology merely
from its value.
-/

/-- Formula in `Nat`, without integer coercions. -/
theorem terminalStage7B3_nonTreeEdge_count_nat
    (n : ℕ) (hn : n ≥ 4) :
    (fifthStageNonTreeEdges n hn).card =
      2 * n * n + 1 - 8 * n := by
  have h := terminalStage7B3_cycle_rank_add n hn
  omega

/-- The true finite graph cycle rank is strictly positive. -/
theorem terminalStage7B3_nonTreeEdge_count_positive
    (n : ℕ) (hn : n ≥ 4) :
    0 < (fifthStageNonTreeEdges n hn).card := by
  have hpos := dualEuler_cycle_rank_positive n hn
  have hcount := terminalStage7B3_cycle_rank_int n hn
  have hh : (0 : ℤ) < ((fifthStageNonTreeEdges n hn).card : ℤ) := by
    rw [hcount]
    exact hpos
  exact_mod_cast hh

/-- The rank of the surviving graph agrees exactly with one minus
the Euler characteristic of the original Alexander dual. -/
theorem terminalStage7B3_nonTreeEdge_count_euler
    (n : ℕ) (hn : n ≥ 4) :
    ((fifthStageNonTreeEdges n hn).card : ℤ) =
      1 - dualEulerCharacteristic n hn := by
  rw [terminalStage7B3_cycle_rank_int n hn,
      dualEuler_cycle_rank_formula n hn]

/-- An abstract linear description of the free module which is expected
to be the top cohomology.  It does not claim the top cohomology is this
module: that is exactly the remaining graph calculation. -/
noncomputable def terminalStage7B3_nonTreeFreeModuleEquivFin
    (n : ℕ) (hn : n ≥ 4) :
    (terminalStage7B3_nonTreeEdgeIndex n hn →₀ ℤ) ≃ₗ[ℤ]
      (Fin (Fintype.card (terminalStage7B3_nonTreeEdgeIndex n hn)) →₀ ℤ) := by
  classical
  exact Finsupp.domLCongr (Fintype.equivFin _)

/-!
## K. Formal target for closing the remaining integral cohomology

The unconditional theorem below is the exact place where the final proof
must eventually go.  It cannot be obtained from topology alone without a
verified comparison between simplicial integral cochains and topological
cohomology (or without an algebraic chain homotopy for each collapse).

We do not assert this target as an `axiom`, an unproved `theorem`, a
`constant`, or a `noncomputable def` pretending to contain proof data.

  Intended future declaration:

  theorem terminalStage7B3_graphCohomology_proved
      (n : ℕ) (hn : n ≥ 4) :
      terminalStage7B3_DualCohomologyComputation n hn := by
    -- Supply an ACTUAL chain-level collapse invariance construction
    -- plus the integral spanning-tree graph cohomology computation.

After that theorem is verified, the existing fully explicit consequences
`terminalStage7B3_topCutHomologyIso_of_graphCohomology` and
`terminalStage7B3_cutHomology_isZero_of_graphCohomology` become
unconditional by substituting `terminalStage7B3_graphCohomology_proved`.
-/

/-! ## L. Complete checks of all unconditional declarations -/

#check terminalStage7B3_cutHomologyDualIso
#check terminalStage7B3_dual_index_degree_window
#check terminalStage7B3_no_dual_index_outside_window
#check terminalStage7B3_dualCochains_zero_outside_window
#check terminalStage7B3_nonTreeEdge_count_nat
#check terminalStage7B3_nonTreeEdge_count_positive
#check terminalStage7B3_nonTreeEdge_count_euler
#check terminalStage7B3_nonTreeFreeModuleEquivFin
#check fifthStage_dual_graph_realization_homotopyEquiv
#check terminalStage7B3_DualCohomologyComputation

#print axioms terminalStage7B3_dualCochains_zero_outside_window
#print axioms terminalStage7B3_nonTreeEdge_count_nat
#print axioms terminalStage7B3_nonTreeEdge_count_euler

/-!
## M. Algebraic cancellation at a unit pivot

This section establishes two general Z-linear cancellation facts that are
needed for an honest proof of invariance under an elementary collapse.  In a
cochain complex, the free face supplies a matrix column with a single unit
entry.  Changing a cocycle by a coboundary removes that entry without
altering its cohomology class.  This is a genuine statement about arbitrary
integer-linear maps; no external quasi-isomorphism is assumed.

The remaining work is NOT equivalent to this pivot computation alone.  It
requires constructing the comparison between cochain complexes *at every*
step of `fifthStage_dual_to_graph_chain`, and proving the integral graph
cohomology calculation with its actual incidence differential.
-/

/-- A nonzero incidence sign is an integral unit: the square is one. -/
theorem terminalStage7B3_incidence_sign_square
    (n : ℕ) (s : Finset (Vertex n)) (v : Vertex n) :
    terminalStage7IncidenceSign n s v *
      terminalStage7IncidenceSign n s v = (1 : ℤ) := by
  unfold terminalStage7IncidenceSign
  rw [← pow_add]
  have hh : terminalStage7Below n s v + terminalStage7Below n s v =
      2 * terminalStage7Below n s v := by omega
  rw [hh, pow_mul]
  norm_num

/-- For any linear map between finitely supported free integer modules,
its value on a single basis generator with coefficient `z` is `z`
times its value on the unit basis generator (in every coordinate). -/
theorem terminalStage7B3_linear_single_coordinate
    {ι κ : Type*}
    (D : (ι →₀ ℤ) →ₗ[ℤ] (κ →₀ ℤ))
    (i : ι) (k : κ) (z : ℤ) :
    (D (Finsupp.single i z)) k =
      z * (D (Finsupp.single i (1 : ℤ))) k := by
  classical
  rw [← Finsupp.smul_single_one i z, map_smul]
  simp only [Finsupp.smul_apply, smul_eq_mul]

/-- Eliminate one coordinate of a target chain by adding a genuine
integer boundary when the incidence coefficient is a unit.  The result
is an equality, not a claim about rational vector spaces or ranks. -/
theorem terminalStage7B3_unit_pivot_elimination
  {ι κ : Type*}
    (D : (ι →₀ ℤ) →ₗ[ℤ] (κ →₀ ℤ))
    (i : ι) (k : κ) (x : κ →₀ ℤ) (ε : ℤ)
    (hpivot : (D (Finsupp.single i (1 : ℤ))) k = ε)
    (hunit : ε * ε = 1) :
    (x - D (Finsupp.single i (ε * x k))) k = 0 := by
  rw [Finsupp.sub_apply, terminalStage7B3_linear_single_coordinate,
    hpivot]
  calc
    x k - (ε * x k) * ε = x k - (ε * ε) * x k := by ring
    _ = 0 := by rw [hunit]; ring

/-- The cancellation preserves cocycles whenever the two adjacent
integer differentials compose to zero.  The correcting term is an actual
coboundary, so the cohomology class is unchanged. -/
theorem terminalStage7B3_unit_pivot_cocycle_normal_form
    (ι κ μ : Type*)
    (D : (ι →₀ ℤ) →ₗ[ℤ] (κ →₀ ℤ))
    (E : (κ →₀ ℤ) →ₗ[ℤ] (μ →₀ ℤ))
    (hsq : E.comp D = 0)
    (i : ι) (k : κ) (x : κ →₀ ℤ)
    (hcycle : E x = 0) (ε : ℤ)
    (hpivot : (D (Finsupp.single i (1 : ℤ))) k = ε)
    (hunit : ε * ε = 1) :
    ∃ t : ι →₀ ℤ,
      E (x - D t) = 0 ∧ (x - D t) k = 0 := by
  classical
  refine ⟨Finsupp.single i (ε * x k), ?_, ?_⟩
  · have hzero : E (D (Finsupp.single i (ε * x k))) = 0 := by
      have hh : (E.comp D) (Finsupp.single i (ε * x k)) = 0 := by
        rw [hsq]
        simp
      simpa only [LinearMap.comp_apply] using hh
    rw [map_sub, hcycle, hzero, sub_self]
  · exact terminalStage7B3_unit_pivot_elimination
      D i k x ε hpivot hunit

/-!
## N. The combinatorial free-face fact that supplies the pivot

An elementary collapse pair in this project has a *unique* coface of
cardinality exactly one larger than the free face.  This uniqueness is
strictly stronger than the numerical Euler-characteristic identity.
-/

/-- In a genuine elementary collapse pair, the only face one dimension
above the free face and containing it is the designated paired coface. -/
theorem terminalStage7B3_collapse_unique_codim_one_coface
    (n : ℕ) (K : CutComplex n)
    (σ τ ρ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (hρ : K.IsFace (ρ : Set (Vertex n)))
    (hsub : σ ⊆ ρ)
    (hcard : ρ.card = σ.card + 1) :
    ρ = τ := by
  rcases hp with ⟨_, _, _, _, _, hunique⟩
  have hs : (σ : Set (Vertex n)) ⊆ (ρ : Set (Vertex n)) := by
    intro x hx
    exact hsub hx
  rcases hunique (ρ : Set (Vertex n)) hρ hs with h | h
  · have heq : ρ = σ := Finset.coe_inj.mp h
    have hfalse : False := by
      rw [heq] at hcard
      omega
    exact hfalse.elim
  · exact Finset.coe_inj.mp h

/-- The collapse relation removes precisely the chosen two faces,
not every face that contains one of their vertices. -/
theorem terminalStage7B3_collapsed_face_iff
    (n : ℕ) (K : CutComplex n)
    (σ τ ρ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) :
    (collapsedComplex n K σ τ hp).IsFace (ρ : Set (Vertex n)) ↔
      K.IsFace (ρ : Set (Vertex n)) ∧ ρ ≠ σ ∧ ρ ≠ τ := by
  change K.IsFace (ρ : Set (Vertex n)) ∧
      (ρ : Set (Vertex n)) ≠ (σ : Set (Vertex n)) ∧
      (ρ : Set (Vertex n)) ≠ (τ : Set (Vertex n)) ↔ _
  simp only [ne_eq, Finset.coe_inj]

/-!
## O. Exact mathematical conclusion and the remaining formal bridge

Let N = 2n, K the cut complex, D its combinatorial Alexander dual, and
G = `fourthSpokeAfter n hn Finset.univ`.

1. `fifthStage_dual_to_graph_chain` proves a finite sequence of genuine
   elementary collapses D => G (not merely an Euler-characteristic count).
2. Each collapse (sigma,tau) must be promoted to an equivalence of the
   actual *integral simplicial cochain complexes*.  The unit-pivot lemmas
   above supply its basic algebraic cancellation but do NOT yet build the
   required cochain maps and their homotopies.
3. For the actual connected graph G, the tree incidence matrix is
   unimodular after removing one root vertex.  Its integral cohomology
   is reduced H^0 = 0 and H^1 = Z^(non-tree edges).  An isomorphism
   must be constructed, not inferred from the edge count alone.
4. Composition of (2) and (3) would inhabit
   `terminalStage7B3_DualCohomologyComputation n hn` without assumptions.
   B2 and sections A-D above would then yield the desired B3 conclusion.

IMPORTANT: Until (2) and (3) are formally established, the structure
`terminalStage7B3_DualCohomologyComputation` has NOT been inhabited.  The
complete B3 theorem is NOT proved in Lean by this file.  We deliberately
do not put a fake theorem, an axiom, `sorry`, or a hypothesis masquerading
as an unconditional result in its place.
-/

#check terminalStage7B3_incidence_sign_square
#check terminalStage7B3_unit_pivot_elimination
#check terminalStage7B3_unit_pivot_cocycle_normal_form
#check terminalStage7B3_collapse_unique_codim_one_coface
#check terminalStage7B3_collapsed_face_iff

#print axioms terminalStage7B3_unit_pivot_cocycle_normal_form
#print axioms terminalStage7B3_collapse_unique_codim_one_coface


/-!
## P. The degree-zero part of the graph calculation

A connected graph has no nonconstant integer-valued zero-cocycles.
This is the essential vertex-potential ingredient for the graph's
reduced H^0 calculation, proved for the *actual* terminal graph.
-/

/-- An integer-valued function that is constant along the edges of a
connected simple graph is constant globally.  This follows by actual
path induction, not by a cardinality argument. -/
theorem terminalStage7B3_connected_potential_constant
    (n : ℕ) (G : SimpleGraph (Vertex n))
    (hc : G.Connected) (f : Vertex n → ℤ)
    (he : ∀ a b : Vertex n, G.Adj a b → f a = f b) :
    ∀ a b : Vertex n, f a = f b := by
  obtain ⟨root, hreach⟩ :=
    (SimpleGraph.connected_iff_exists_forall_reachable G).mp hc
  have hr : ∀ v : Vertex n, f root = f v := by
    intro v
    have hp : Relation.ReflTransGen G.Adj root v :=
      (SimpleGraph.reachable_iff_reflTransGen (G := G) root v).mp (hreach v)
    induction hp with
    | refl => rfl
    | tail _ hedge ih =>
        exact ih.trans (he _ _ hedge)
  intro a b
  exact (hr a).symm.trans (hr b)

/-- The terminal graph in the Möbius project is connected, hence its
integer vertex potentials have only constant zero-cocycles. -/
theorem terminalStage7B3_terminal_graph_potential_constant
    (n : ℕ) (hn : n ≥ 4) (f : Vertex n → ℤ)
    (he : ∀ a b : Vertex n,
      (fifthStageGraph n hn).Adj a b → f a = f b) :
    ∀ a b : Vertex n, f a = f b := by
  exact terminalStage7B3_connected_potential_constant n
    (fifthStageGraph n hn) (fifthStage_final_graph_connected n hn) f he

#check terminalStage7B3_connected_potential_constant
#check terminalStage7B3_terminal_graph_potential_constant
#print axioms terminalStage7B3_terminal_graph_potential_constant

/-!
## Q. Homological cancellation of a genuine integral unit pivot

This section proves the core algebra of an elementary collapse in any
integer-linear chain/cochain complex.  Unlike a mere coefficient elimination,
it constructs the two compatible idempotent projections on the adjacent
chain groups, proves that they commute with the differential, and proves
that cocycles and coboundaries have canonical reduced representatives.

These are unconditional lemmas.  Applying them to every *actual* collapse
of `fifthStage_dual_to_graph_chain` still requires verified integral incidence
identities and an iteration theorem.  This section does not assert those
missing comparisons.
-/

/-- The projection onto the source after cancelling the pivot. -/
noncomputable def terminalStage7B3_pivotSourceProjection
    {A B : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    (D : A →ₗ[ℤ] B) (H : B →ₗ[ℤ] A) : A →ₗ[ℤ] A :=
  LinearMap.id - H.comp D

/-- The projection onto the target after cancelling the pivot. -/
noncomputable def terminalStage7B3_pivotTargetProjection
    {A B : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    (D : A →ₗ[ℤ] B) (H : B →ₗ[ℤ] A) : B →ₗ[ℤ] B :=
  LinearMap.id - D.comp H

/-- The two projections are compatible with the actual differential. -/
theorem terminalStage7B3_pivot_projection_commutes
    {A B : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    (D : A →ₗ[ℤ] B) (H : B →ₗ[ℤ] A) (a : A) :
    D (terminalStage7B3_pivotSourceProjection D H a) =
      terminalStage7B3_pivotTargetProjection D H (D a) := by
  change D (a - H (D a)) = D a - D (H (D a))
  exact map_sub D _ _

/-- Source projection is idempotent, provided the pivot contracts. -/
theorem terminalStage7B3_pivot_source_idempotent
    {A B : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    (D : A →ₗ[ℤ] B) (H : B →ₗ[ℤ] A)
    (hcontract : ∀ b : B, H (D (H b)) = H b)
    (a : A) :
    terminalStage7B3_pivotSourceProjection D H
      (terminalStage7B3_pivotSourceProjection D H a) =
    terminalStage7B3_pivotSourceProjection D H a := by
  change (a - H (D a)) - H (D (a - H (D a))) = a - H (D a)
  rw [map_sub, map_sub, hcontract (D a)]
  abel

/-- Target projection is idempotent under the same hypothesis. -/
theorem terminalStage7B3_pivot_target_idempotent
    {A B : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    (D : A →ₗ[ℤ] B) (H : B →ₗ[ℤ] A)
    (hcontract : ∀ b : B, H (D (H b)) = H b)
    (b : B) :
    terminalStage7B3_pivotTargetProjection D H
      (terminalStage7B3_pivotTargetProjection D H b) =
    terminalStage7B3_pivotTargetProjection D H b := by
  change (b - D (H b)) - D (H (b - D (H b))) = b - D (H b)
  rw [map_sub, map_sub, hcontract b]
  abel

/-- Projection changes a target chain by a genuine boundary. -/
theorem terminalStage7B3_pivot_target_difference_is_boundary
    {A B : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    (D : A →ₗ[ℤ] B) (H : B →ₗ[ℤ] A) (b : B) :
    b - terminalStage7B3_pivotTargetProjection D H b = D (H b) := by
  change b - (b - D (H b)) = D (H b)
  abel

/-- A cocycle has a reduced representative in the same cohomology class.
This statement explicitly uses `E ∘ D = 0`; no artificial differential
or change of coefficient ring is introduced. -/
theorem terminalStage7B3_pivot_cocycle_reduction
    {A B C : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    [AddCommGroup C] [Module ℤ C]
    (D : A →ₗ[ℤ] B) (E : B →ₗ[ℤ] C)
    (H : B →ₗ[ℤ] A)
    (hcontract : ∀ b : B, H (D (H b)) = H b)
    (hsquare : E.comp D = 0)
    (b : B) (hb : E b = 0) :
    ∃ b' : B,
      E b' = 0 ∧
      terminalStage7B3_pivotTargetProjection D H b' = b' ∧
      ∃ a : A, b - b' = D a := by
  let b' := terminalStage7B3_pivotTargetProjection D H b
  have hD : E (D (H b)) = 0 := by
    have h := congrArg (fun f : A →ₗ[ℤ] C => f (H b)) hsquare
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h
  refine ⟨b', ?_, ?_, H b, ?_⟩
  · change E (b - D (H b)) = 0
    rw [map_sub, hb, hD, sub_self]
  · exact terminalStage7B3_pivot_target_idempotent D H hcontract b
  · exact terminalStage7B3_pivot_target_difference_is_boundary D H b

/-- A reduced coboundary has a reduced primitive.  Together with the
previous theorem, this is the algebraic essence of the homology
invariance of a *single* unit cancellation. -/
theorem terminalStage7B3_pivot_reduced_coboundary
    {A B : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    (D : A →ₗ[ℤ] B) (H : B →ₗ[ℤ] A)
    (hcontract : ∀ b : B, H (D (H b)) = H b)
    (b : B)
    (hfixed : terminalStage7B3_pivotTargetProjection D H b = b) :
    (∃ a : A, D a = b) ↔
    (∃ a : A, terminalStage7B3_pivotSourceProjection D H a = a ∧
      D a = b) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨terminalStage7B3_pivotSourceProjection D H a,
      terminalStage7B3_pivot_source_idempotent D H hcontract a, ?_⟩
    rw [terminalStage7B3_pivot_projection_commutes, ha, hfixed]
  · rintro ⟨a, _, ha⟩
    exact ⟨a, ha⟩

/-- An integral rank-one homotopy selecting exactly one target
coordinate.  It is a linear map, not an informal coefficient operation. -/
noncomputable def terminalStage7B3_rankOneHomotopy
    {I J : Type*} [DecidableEq I] [DecidableEq J]
    (i : I) (j : J) (ε : ℤ) :
    (J →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ) where
  toFun := fun b => Finsupp.single i (ε * b j)
  map_add' := by
    intro a b
    ext k
    by_cases h : k = i
    · subst k
      simp [mul_add]
    · simp [h]
  map_smul' := by
    intro r b
    ext k
    by_cases h : k = i
    · subst k
      simp [mul_left_comm]
    · simp [h]

/-- A unit entry in the actual boundary matrix implies the exact
homotopy idempotence needed for integral elimination. -/
theorem terminalStage7B3_rankOneHomotopy_contract
    {I J : Type*} [DecidableEq I] [DecidableEq J]
    (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ))
    (i : I) (j : J) (ε : ℤ)
    (hentry : (D (Finsupp.single i (1 : ℤ))) j = ε)
    (hunit : ε * ε = 1)
    (b : J →₀ ℤ) :
    terminalStage7B3_rankOneHomotopy i j ε
      (D (terminalStage7B3_rankOneHomotopy i j ε b)) =
    terminalStage7B3_rankOneHomotopy i j ε b := by
  change Finsupp.single i
      (ε * (D (Finsupp.single i (ε * b j))) j) =
    Finsupp.single i (ε * b j)
  rw [terminalStage7B3_linear_single_coordinate D i j (ε * b j), hentry]
  congr 1
  calc
    ε * ((ε * b j) * ε) = (ε * ε) * (ε * b j) := by ring
    _ = ε * b j := by rw [hunit]; ring

/-- The one-pivot reduction gives a cohomologically equivalent
representative of EVERY cocycle, with no divisibility hypotheses. -/
theorem terminalStage7B3_rankOne_cocycle_normalization
    {I J L : Type*}
  [DecidableEq I] [DecidableEq J]
    (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ))
    (E : (J →₀ ℤ) →ₗ[ℤ] (L →₀ ℤ))
    (i : I) (j : J) (ε : ℤ)
    (hentry : (D (Finsupp.single i (1 : ℤ))) j = ε)
    (hunit : ε * ε = 1)
    (hsquare : E.comp D = 0)
    (b : J →₀ ℤ) (hb : E b = 0) :
    ∃ b' : J →₀ ℤ,
      E b' = 0 ∧
      terminalStage7B3_pivotTargetProjection D
        (terminalStage7B3_rankOneHomotopy i j ε) b' = b' ∧
      ∃ a : I →₀ ℤ, b - b' = D a := by
  classical
  exact terminalStage7B3_pivot_cocycle_reduction D E
    (terminalStage7B3_rankOneHomotopy i j ε)
    (terminalStage7B3_rankOneHomotopy_contract D i j ε hentry hunit)
    hsquare b hb

/-- The same unit pivot reflects exactness among reduced cocycles. -/
theorem terminalStage7B3_rankOne_reflects_exactness
    {I J : Type*} [DecidableEq I] [DecidableEq J]
    (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ))
    (i : I) (j : J) (ε : ℤ)
    (hentry : (D (Finsupp.single i (1 : ℤ))) j = ε)
    (hunit : ε * ε = 1)
    (b : J →₀ ℤ)
    (hfixed : terminalStage7B3_pivotTargetProjection D
      (terminalStage7B3_rankOneHomotopy i j ε) b = b) :
    (∃ a : I →₀ ℤ, D a = b) ↔
    (∃ a : I →₀ ℤ,
      terminalStage7B3_pivotSourceProjection D
        (terminalStage7B3_rankOneHomotopy i j ε) a = a ∧
      D a = b) := by
  exact terminalStage7B3_pivot_reduced_coboundary D
    (terminalStage7B3_rankOneHomotopy i j ε)
    (terminalStage7B3_rankOneHomotopy_contract D i j ε hentry hunit)
    b hfixed

#print axioms terminalStage7B3_rankOne_cocycle_normalization
#print axioms terminalStage7B3_rankOne_reflects_exactness

/-!
## R. The induced bijection on homology classes of a cancelled pair

The following results are the exact algebraic input needed to turn a
finite sequence of verified elementary collapses into cohomology
isomorphisms.  They treat cocycles as actual kernel elements and
coboundaries as actual image elements, and do not infer invariance
from Euler characteristic or homotopy heuristics.
-/

/-- Two fixed-point representatives are cohomologous in the original
complex if and only if their difference is the boundary of a
fixed-point primitive. -/
theorem terminalStage7B3_pivot_reduced_cohomologous_iff
    {A B : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    (D : A →ₗ[ℤ] B) (H : B →ₗ[ℤ] A)
    (hcontract : ∀ b : B, H (D (H b)) = H b)
    (x y : B)
    (hx : terminalStage7B3_pivotTargetProjection D H x = x)
    (hy : terminalStage7B3_pivotTargetProjection D H y = y) :
    (∃ a : A, D a = x - y) ↔
    (∃ a : A,
      terminalStage7B3_pivotSourceProjection D H a = a ∧
      D a = x - y) := by
  have hfixed : terminalStage7B3_pivotTargetProjection D H (x - y) =
      x - y := by
    rw [map_sub, hx, hy]
  exact terminalStage7B3_pivot_reduced_coboundary
    D H hcontract (x - y) hfixed

/-- A rank-one cancellation actually removes the target coordinate.
The sign is an integral unit, so no rational division occurs. -/
theorem terminalStage7B3_rankOne_target_coordinate_vanishes
    {I J : Type*} [DecidableEq I] [DecidableEq J]
    (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ))
    (i : I) (j : J) (ε : ℤ)
    (hentry : (D (Finsupp.single i (1 : ℤ))) j = ε)
    (hunit : ε * ε = 1)
    (b : J →₀ ℤ) :
    (terminalStage7B3_pivotTargetProjection D
      (terminalStage7B3_rankOneHomotopy i j ε) b) j = 0 := by
  change (b - D (Finsupp.single i (ε * b j))) j = 0
  exact terminalStage7B3_unit_pivot_elimination
    D i j b ε hentry hunit

/-- Every integral cocycle is cohomologous to a cocycle whose pivot
coefficient is exactly zero.  The chain-group representative is
explicitly produced by a bona fide integer coboundary. -/
theorem terminalStage7B3_rankOne_normalized_cocycle_exists
  {I J L : Type*}
    (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ))
    (E : (J →₀ ℤ) →ₗ[ℤ] (L →₀ ℤ))
    (i : I) (j : J) (ε : ℤ)
    (hentry : (D (Finsupp.single i (1 : ℤ))) j = ε)
    (hunit : ε * ε = 1)
    (hsquare : E.comp D = 0)
    (b : J →₀ ℤ) (hb : E b = 0) :
    ∃ b' : J →₀ ℤ,
      E b' = 0 ∧ b' j = 0 ∧
      ∃ a : I →₀ ℤ, b - b' = D a := by
  classical
  obtain ⟨b', hE, hfixed, a, ha⟩ :=
    terminalStage7B3_rankOne_cocycle_normalization
      D E i j ε hentry hunit hsquare b hb
  refine ⟨b', hE, ?_, a, ha⟩
  rw [← hfixed]
  exact terminalStage7B3_rankOne_target_coordinate_vanishes
    D i j ε hentry hunit b'

/-- For two normalized cocycles, equivalence in the full complex is
exactly equivalence with a reduced primitive.  This is the injectivity
half of the homology comparison, complementary to the preceding
surjectivity theorem. -/
theorem terminalStage7B3_rankOne_normalized_classes_injective
    {I J : Type*} [DecidableEq I] [DecidableEq J]
    (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ))
    (i : I) (j : J) (ε : ℤ)
    (hentry : (D (Finsupp.single i (1 : ℤ))) j = ε)
    (hunit : ε * ε = 1)
    (x y : J →₀ ℤ)
    (hx : terminalStage7B3_pivotTargetProjection D
      (terminalStage7B3_rankOneHomotopy i j ε) x = x)
    (hy : terminalStage7B3_pivotTargetProjection D
      (terminalStage7B3_rankOneHomotopy i j ε) y = y) :
    (∃ a : I →₀ ℤ, D a = x - y) ↔
    (∃ a : I →₀ ℤ,
      terminalStage7B3_pivotSourceProjection D
        (terminalStage7B3_rankOneHomotopy i j ε) a = a ∧
      D a = x - y) := by
  exact terminalStage7B3_pivot_reduced_cohomologous_iff
    D (terminalStage7B3_rankOneHomotopy i j ε)
    (terminalStage7B3_rankOneHomotopy_contract
      D i j ε hentry hunit) x y hx hy

#print axioms terminalStage7B3_rankOne_normalized_cocycle_exists
#print axioms terminalStage7B3_rankOne_normalized_classes_injective


/-!
## S. Finite sequences of genuine integral coboundary reductions

These lemmas permit a whole finite sequence of *linear* unit-pivot
reductions to be composed without pretending that a single pivot is the
entire collapse chain.  The difference between the original chain and its
final reduction is explicitly a boundary, in the original integer complex.
-/

/-- A list of integral linear homotopies acts by successive projections
`b ↦ b - D (H b)`. This definition is independent of any choice of
basis and preserves the original boundary operator. -/
noncomputable def terminalStage7B3_iteratedReduction
    {A B : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    (D : A →ₗ[ℤ] B) (hs : List (B →ₗ[ℤ] A))
    (b : B) : B :=
  hs.foldl (fun z H => terminalStage7B3_pivotTargetProjection D H z) b

/-- Every finite sequence of elementary algebraic reductions changes
its input by a genuine coboundary. This holds without independent pivots
or acyclicity assumptions; these are needed only to identify the final
reduced *subcomplex*. -/
theorem terminalStage7B3_iteratedReduction_is_cohomologous
    {A B : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    (D : A →ₗ[ℤ] B) (hs : List (B →ₗ[ℤ] A))
    (b : B) :
    ∃ a : A, b - terminalStage7B3_iteratedReduction D hs b = D a := by
  induction hs generalizing b with
  | nil =>
      refine ⟨0, ?_⟩
      simp [terminalStage7B3_iteratedReduction]
  | cons H tail ih =>
      let b' := terminalStage7B3_pivotTargetProjection D H b
      obtain ⟨a, ha⟩ := ih b'
      refine ⟨H b + a, ?_⟩
      have hb : b - b' = D (H b) :=
        terminalStage7B3_pivot_target_difference_is_boundary D H b
      have hfold : terminalStage7B3_iteratedReduction D (H :: tail) b =
          terminalStage7B3_iteratedReduction D tail b' := rfl
      rw [hfold, map_add]
      calc
        b - terminalStage7B3_iteratedReduction D tail b' =
            (b - b') + (b' - terminalStage7B3_iteratedReduction D tail b') := by
              abel
        _ = D (H b) + D a := by rw [hb, ha]

/-- The next differential does not distinguish a chain from any of
its finitely many coboundary-normalized representatives. -/
theorem terminalStage7B3_iteratedReduction_preserves_next_boundary
    {A B C : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    [AddCommGroup C] [Module ℤ C]
    (D : A →ₗ[ℤ] B) (E : B →ₗ[ℤ] C)
    (hsq : E.comp D = 0)
    (hs : List (B →ₗ[ℤ] A)) (b : B) :
    E (terminalStage7B3_iteratedReduction D hs b) = E b := by
  obtain ⟨a, ha⟩ :=
    terminalStage7B3_iteratedReduction_is_cohomologous D hs b
  have hED : E (D a) = 0 := by
    have h := congrArg (fun f : A →ₗ[ℤ] C => f a) hsq
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h
  have h := congrArg E ha
  rw [map_sub, hED, sub_eq_zero] at h
  exact h.symm

/-- In particular, finite normalization sends actual cocycles to
actual cocycles and leaves their integral cohomology classes unchanged. -/
theorem terminalStage7B3_iteratedReduction_cocycle
    {A B C : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    [AddCommGroup C] [Module ℤ C]
    (D : A →ₗ[ℤ] B) (E : B →ₗ[ℤ] C)
    (hsq : E.comp D = 0)
    (hs : List (B →ₗ[ℤ] A)) (b : B)
    (hb : E b = 0) :
    E (terminalStage7B3_iteratedReduction D hs b) = 0 := by
  rw [terminalStage7B3_iteratedReduction_preserves_next_boundary
    D E hsq hs b, hb]

/-!
## T. The genuine integral graph incidence operator

The terminals of our complex are *unordered* graph edges. To avoid any
implicit choice of sign, a 1-cochain uses a strict increasing orientation
of each edge. The vertices are the actual `Vertex n`, and the graph is
any actual `SimpleGraph (Vertex n)`.
-/

/-- An actual edge with its canonical increasing orientation. -/
def terminalStage7B3_OrientedEdge
    (n : ℕ) (G : SimpleGraph (Vertex n)) : Type :=
  {p : Vertex n × Vertex n // p.1 < p.2 ∧ G.Adj p.1 p.2}

/-- The integral graph coboundary `δ f (a,b) = f(b)-f(a)`. -/
def terminalStage7B3_graphDelta
    (n : ℕ) (G : SimpleGraph (Vertex n)) :
    (Vertex n → ℤ) →ₗ[ℤ]
      (terminalStage7B3_OrientedEdge n G → ℤ) where
  toFun := fun f e => f e.1.2 - f e.1.1
  map_add' := by
    intro f g
    funext e
    change (f e.1.2 + g e.1.2) - (f e.1.1 + g e.1.1) =
      (f e.1.2 - f e.1.1) + (g e.1.2 - g e.1.1)
    abel
  map_smul' := by
    intro z f
    funext e
    change (z * f e.1.2) - (z * f e.1.1) =
      z * (f e.1.2 - f e.1.1)
    ring

/-- A graph cochain is in the kernel exactly when its values on the
endpoints of every actual edge agree. -/
theorem terminalStage7B3_graphDelta_eq_zero_iff
    (n : ℕ) (G : SimpleGraph (Vertex n))
    (f : Vertex n → ℤ) :
    terminalStage7B3_graphDelta n G f = 0 ↔
      ∀ a b : Vertex n, G.Adj a b → f a = f b := by
  constructor
  · intro hz a b hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · let e : terminalStage7B3_OrientedEdge n G :=
        ⟨(a, b), hlt, hab⟩
      have he := congrArg
        (fun g : terminalStage7B3_OrientedEdge n G → ℤ => g e) hz
      change f b - f a = 0 at he
      exact (sub_eq_zero.mp he).symm
    · rw [heq]
    · let e : terminalStage7B3_OrientedEdge n G :=
        ⟨(b, a), hgt, hab.symm⟩
      have he := congrArg
        (fun g : terminalStage7B3_OrientedEdge n G → ℤ => g e) hz
      change f a - f b = 0 at he
      exact sub_eq_zero.mp he
  · intro h
    funext e
    change f e.1.2 - f e.1.1 = 0
    rw [h e.1.1 e.1.2 e.2.2]
    simp

/-- The kernel of the integral incidence operator on a connected graph
consists precisely of the constant potentials. This is a theorem about
the actual integer-linear differential, not a dimension count. -/
theorem terminalStage7B3_graphDelta_connected_kernel
    (n : ℕ) (G : SimpleGraph (Vertex n)) (hc : G.Connected)
    (f : Vertex n → ℤ) :
    terminalStage7B3_graphDelta n G f = 0 ↔
      ∀ a b : Vertex n, f a = f b := by
  constructor
  · intro hz
    exact terminalStage7B3_connected_potential_constant n G hc f
      ((terminalStage7B3_graphDelta_eq_zero_iff n G f).mp hz)
  · intro hf
    apply (terminalStage7B3_graphDelta_eq_zero_iff n G f).mpr
    intro a b _
    exact hf a b

/-- Any two vertex potentials with the same integral graph differential
differ only by a globally constant potential, for a connected graph. -/
theorem terminalStage7B3_graphDelta_equal_iff_constant_difference
    (n : ℕ) (G : SimpleGraph (Vertex n)) (hc : G.Connected)
    (f g : Vertex n → ℤ) :
    terminalStage7B3_graphDelta n G f =
      terminalStage7B3_graphDelta n G g ↔
    ∀ a b : Vertex n, f a - g a = f b - g b := by
  constructor
  · intro h
    have hz : terminalStage7B3_graphDelta n G (f - g) = 0 := by
      rw [map_sub, h, sub_self]
    have hc' :=
      (terminalStage7B3_graphDelta_connected_kernel n G hc (f - g)).mp hz
    simpa only [Pi.sub_apply] using hc'
  · intro hf
    have hz : terminalStage7B3_graphDelta n G (f - g) = 0 :=
      (terminalStage7B3_graphDelta_connected_kernel n G hc (f - g)).mpr
        (by simpa only [Pi.sub_apply] using hf)
    rw [map_sub, sub_eq_zero] at hz
    exact hz

/-- The actual spanning tree and the actual final graph have exactly
the same kernel for the integral vertex-to-edge coboundary. -/
theorem terminalStage7B3_terminal_tree_kernel_eq_graph_kernel
    (n : ℕ) (hn : n ≥ 4) (f : Vertex n → ℤ) :
    terminalStage7B3_graphDelta n (fifthStageSpanningTree n hn) f = 0 ↔
      terminalStage7B3_graphDelta n (fifthStageGraph n hn) f = 0 := by
  have hc : (fifthStageSpanningTree n hn).Connected :=
    (fifthStageSpanningTree_isTree n hn).connected
  constructor
  · intro hz
    have hconstant :=
      (terminalStage7B3_graphDelta_connected_kernel n
        (fifthStageSpanningTree n hn) hc f).mp hz
    exact (terminalStage7B3_graphDelta_connected_kernel n
      (fifthStageGraph n hn) (fifthStage_final_graph_connected n hn) f).mpr
        hconstant
  · intro hz
    apply (terminalStage7B3_graphDelta_eq_zero_iff n
      (fifthStageSpanningTree n hn) f).mpr
    intro a b hab
    exact (terminalStage7B3_graphDelta_eq_zero_iff n
      (fifthStageGraph n hn) f).mp hz a b
        (fifthStageSpanningTree_le n hn hab)

/-!
## U. Explicit tree-edge restriction and the graph H¹ normal form

In a connected graph, a potential is uniquely determined up to a
constant by its differences along the spanning tree (proved above).
Surjectivity of the tree incidence map over Z is the separate *integral*
existence statement. The following two statements pin down exactly the
needed remaining implication, without silently asserting surjectivity.
-/

/-- Embed an oriented spanning-tree edge into the actual terminal graph. -/
def terminalStage7B3_treeEdgeInGraph
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B3_OrientedEdge n (fifthStageSpanningTree n hn) →
      terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) :=
  fun e => ⟨e.1, e.2.1, fifthStageSpanningTree_le n hn e.2.2⟩

/-- Restriction of any graph 1-cochain to the chosen spanning tree. -/
def terminalStage7B3_restrictToTree
    (n : ℕ) (hn : n ≥ 4) :
    (terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) → ℤ) →ₗ[ℤ]
      (terminalStage7B3_OrientedEdge n (fifthStageSpanningTree n hn) → ℤ) where
  toFun := fun f e => f (terminalStage7B3_treeEdgeInGraph n hn e)
  map_add' := by
    intro f g
    rfl
  map_smul' := by
    intro z f
    rfl

/-- The graph coboundary restricted to the tree is exactly the tree
coboundary, including its signs. -/
theorem terminalStage7B3_tree_restriction_delta
    (n : ℕ) (hn : n ≥ 4) (f : Vertex n → ℤ) :
    terminalStage7B3_restrictToTree n hn
        (terminalStage7B3_graphDelta n (fifthStageGraph n hn) f) =
      terminalStage7B3_graphDelta n (fifthStageSpanningTree n hn) f := by
  rfl

/-- If every integral assignment of tree-edge differences has a
potential, then every graph cochain can be gauged to vanish on the
spanning tree, by an actual integral coboundary. -/
theorem terminalStage7B3_tree_normalization_of_surjective
    (n : ℕ) (hn : n ≥ 4)
    (hsurj : Function.Surjective
      (terminalStage7B3_graphDelta n (fifthStageSpanningTree n hn)))
    (w : terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) → ℤ) :
    ∃ f : Vertex n → ℤ,
      ∀ e : terminalStage7B3_OrientedEdge n (fifthStageSpanningTree n hn),
        (w - terminalStage7B3_graphDelta n (fifthStageGraph n hn) f)
          (terminalStage7B3_treeEdgeInGraph n hn e) = 0 := by
  obtain ⟨f, hf⟩ := hsurj (terminalStage7B3_restrictToTree n hn w)
  refine ⟨f, ?_⟩
  intro e
  have hrestr := congrArg
    (fun z : terminalStage7B3_OrientedEdge n (fifthStageSpanningTree n hn) → ℤ => z e)
    hf
  have hdelta := congrArg
    (fun z : terminalStage7B3_OrientedEdge n (fifthStageSpanningTree n hn) → ℤ => z e)
    (terminalStage7B3_tree_restriction_delta n hn f)
  change (w (terminalStage7B3_treeEdgeInGraph n hn e) -
    terminalStage7B3_graphDelta n (fifthStageGraph n hn) f
      (terminalStage7B3_treeEdgeInGraph n hn e)) = 0
  change (terminalStage7B3_graphDelta n (fifthStageSpanningTree n hn) f) e =
    w (terminalStage7B3_treeEdgeInGraph n hn e) at hrestr
  change terminalStage7B3_graphDelta n (fifthStageGraph n hn) f
    (terminalStage7B3_treeEdgeInGraph n hn e) =
    (terminalStage7B3_graphDelta n (fifthStageSpanningTree n hn) f) e at hdelta
  rw [hdelta, hrestr]
  simp

/-- Two 1-cochains which both vanish on tree edges cannot differ by a
nonzero graph coboundary. This gives the INJECTIVITY half of the
integral graph-cohomology normal form. -/
theorem terminalStage7B3_tree_normalized_unique_mod_coboundary
    (n : ℕ) (hn : n ≥ 4)
    (w₁ w₂ : terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) → ℤ)
    (hw₁ : ∀ e : terminalStage7B3_OrientedEdge n (fifthStageSpanningTree n hn),
      w₁ (terminalStage7B3_treeEdgeInGraph n hn e) = 0)
    (hw₂ : ∀ e : terminalStage7B3_OrientedEdge n (fifthStageSpanningTree n hn),
      w₂ (terminalStage7B3_treeEdgeInGraph n hn e) = 0)
    (f : Vertex n → ℤ)
    (hcob : w₁ - w₂ = terminalStage7B3_graphDelta n
        (fifthStageGraph n hn) f) :
    w₁ = w₂ := by
  have htree : terminalStage7B3_graphDelta n
      (fifthStageSpanningTree n hn) f = 0 := by
    funext e
    have he := congrArg
      (fun z : terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) → ℤ =>
        z (terminalStage7B3_treeEdgeInGraph n hn e)) hcob
    change w₁ (terminalStage7B3_treeEdgeInGraph n hn e) -
      w₂ (terminalStage7B3_treeEdgeInGraph n hn e) = _ at he
    rw [hw₁ e, hw₂ e] at he
    have hd : terminalStage7B3_graphDelta n (fifthStageGraph n hn) f
      (terminalStage7B3_treeEdgeInGraph n hn e) =
      (terminalStage7B3_graphDelta n (fifthStageSpanningTree n hn) f) e := by
        rfl
    rw [hd] at he
    simpa using he.symm
  have hfull :=
    (terminalStage7B3_terminal_tree_kernel_eq_graph_kernel n hn f).mp htree
  have hzero : w₁ - w₂ = 0 := by rw [hcob, hfull]
  exact sub_eq_zero.mp hzero


/-!
## V. The actual certified collapse chain: backwards propagation

A single unit-pivot calculation does NOT automatically compare
cohomology across the whole sequence, because the face sets and cochain
spaces change after each step. The lemma below is the required induction
principle over the *already proved actual* collapse chain. It will accept
an invariant only after a genuine one-step integral-cohomology proof is
provided for arbitrary intermediate complexes.
-/

/-- Backwards induction along any finite sequence of genuine elementary
simplicial collapses. The induction carries no hidden assumptions about
the intermediate complexes. -/
theorem terminalStage7B3_property_backward_along_collapses
    (n : ℕ) (P : CutComplex n → Prop)
    (hstep : ∀ (K L : CutComplex n), OneStepCollapse n K L → P L → P K)
    (K L : CutComplex n)
    (hchain : Relation.ReflTransGen (OneStepCollapse n) K L)
    (hL : P L) : P K := by
  revert hL
  induction hchain with
  | refl =>
      intro hp
      exact hp
  | tail hprev hlast ih =>
      intro hp
      exact ih (hstep _ _ hlast hp)

/-- Specialized to the existing **actual** dual-to-terminal-graph collapse
chain of the Möbius complex, rather than an invented collapse sequence. -/
theorem terminalStage7B3_property_from_terminal_graph
    (n : ℕ) (hn : n ≥ 4) (P : CutComplex n → Prop)
    (hstep : ∀ (K L : CutComplex n), OneStepCollapse n K L → P L → P K)
    (hterminal : P (fourthSpokeAfter n hn Finset.univ)) :
    P (mobiusDualComplex n) := by
  exact terminalStage7B3_property_backward_along_collapses
    n P hstep _ _ (fifthStage_dual_to_graph_chain n hn) hterminal

/-- The same propagation mechanism for a degree-indexed property.
Every cohomological degree must be accounted for explicitly. -/
theorem terminalStage7B3_degreewise_property_from_terminal
    (n : ℕ) (hn : n ≥ 4)
    (P : CutComplex n → ℕ → Prop)
    (hstep : ∀ (K L : CutComplex n), OneStepCollapse n K L →
      ∀ d, P L d → P K d)
    (hterminal : ∀ d, P (fourthSpokeAfter n hn Finset.univ) d) :
    ∀ d, P (mobiusDualComplex n) d := by
  intro d
  apply terminalStage7B3_property_from_terminal_graph n hn (fun K => P K d)
  · intro K L hs hL
    exact hstep K L hs d hL
  · exact hterminal d

/-!
## W. Remaining nontrivial mathematical obligations (not assumed)

There are now explicit, proved lemmas for:
* integral pivot normalization and reflection of exactness;
* finite compositions of actual coboundary corrections;
* an oriented integer vertex-to-edge coboundary for the REAL graph;
* connected-graph and spanning-tree kernels;
* existence and uniqueness of normal forms, *conditional solely on*
  the actual tree-delta surjectivity statement;
* induction over the ACTUAL certified dual collapse chain.

To inhabit `terminalStage7B3_DualCohomologyComputation` unconditionally,
two genuine bridge theorems must still be constructed:
  (1) the actual simplicial cochain functor on arbitrary `CutComplex n`,
      with one-step cochain equivalences attached to every `OneStepCollapse`;
  (2) surjectivity of the actual integral spanning-tree coboundary and
      an identification of the normalized cochain module with
      `terminalStage7B3_nonTreeEdgeIndex n hn →₀ ℤ`.

The present module does not claim (1) or (2), and therefore does not
claim the unconditional B3 computation.  No assumptions are silently
introduced in the main theorem's signature.
-/

#check terminalStage7B3_iteratedReduction_is_cohomologous
#check terminalStage7B3_iteratedReduction_cocycle
#check terminalStage7B3_graphDelta_connected_kernel
#check terminalStage7B3_terminal_tree_kernel_eq_graph_kernel
#check terminalStage7B3_tree_normalization_of_surjective
#check terminalStage7B3_tree_normalized_unique_mod_coboundary
#print axioms terminalStage7B3_tree_normalized_unique_mod_coboundary


/-!
## X. Non-tree coefficients: explicit linear extension and restriction

The kernel theorem in section T says that two tree-normalized cochains
represent the same integral coboundary class only when they agree. Here
we prove that a tree-normalized cochain is determined *exactly* by its
coefficients on the actual non-tree edges, and conversely.
-/

/-- Canonically oriented actual graph edges not belonging to the
chosen spanning tree. -/
def terminalStage7B3_NonTreeOrientedEdge
    (n : ℕ) (hn : n ≥ 4) : Type :=
  {e : terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) //
    ¬ (fifthStageSpanningTree n hn).Adj e.1.1 e.1.2}

/-- Restrict all graph cochains to the edges outside the tree. -/
def terminalStage7B3_nonTreeRestriction
    (n : ℕ) (hn : n ≥ 4) :
    (terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) → ℤ) →ₗ[ℤ]
      (terminalStage7B3_NonTreeOrientedEdge n hn → ℤ) where
  toFun := fun w e => w e.1
  map_add' := by
    intro w z
    rfl
  map_smul' := by
    intro a w
    rfl

/-- Extend coefficients on non-tree edges by zero on tree edges. -/
noncomputable def terminalStage7B3_nonTreeExtension
    (n : ℕ) (hn : n ≥ 4) :
    (terminalStage7B3_NonTreeOrientedEdge n hn → ℤ) →ₗ[ℤ]
      (terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) → ℤ) where
  toFun := by
    classical
    exact fun w e =>
      if h : (fifthStageSpanningTree n hn).Adj e.1.1 e.1.2 then
        0
      else
        w ⟨e, h⟩
  map_add' := by
    classical
    intro w z
    funext e
    change
      (if h : (fifthStageSpanningTree n hn).Adj e.1.1 e.1.2
        then (0 : ℤ) else (w + z) ⟨e, h⟩) =
      (if h : (fifthStageSpanningTree n hn).Adj e.1.1 e.1.2
        then (0 : ℤ) else w ⟨e, h⟩) +
      (if h : (fifthStageSpanningTree n hn).Adj e.1.1 e.1.2
        then (0 : ℤ) else z ⟨e, h⟩)
    by_cases h : (fifthStageSpanningTree n hn).Adj e.1.1 e.1.2
    · simp only [dite_eq_left h, add_zero]
    · simp only [dite_eq_right h]
      rfl
  map_smul' := by
    classical
    intro a w
    funext e
    change
      (if h : (fifthStageSpanningTree n hn).Adj e.1.1 e.1.2
        then (0 : ℤ) else (a • w) ⟨e, h⟩) =
      a • (if h : (fifthStageSpanningTree n hn).Adj e.1.1 e.1.2
        then (0 : ℤ) else w ⟨e, h⟩)
    by_cases h : (fifthStageSpanningTree n hn).Adj e.1.1 e.1.2
    · simp only [dite_eq_left h, smul_zero]
    · simp only [dite_eq_right h]
      rfl

/-- Restricting the zero extension recovers the original non-tree
coefficients exactly; no rational coefficients or rank assumptions. -/
theorem terminalStage7B3_nonTree_restrict_extend
    (n : ℕ) (hn : n ≥ 4)
    (w : terminalStage7B3_NonTreeOrientedEdge n hn → ℤ) :
    terminalStage7B3_nonTreeRestriction n hn
      (terminalStage7B3_nonTreeExtension n hn w) = w := by
  classical
  funext e
  -- This point is provably a non-tree edge, so its zero-extension
  -- takes the non-zero branch of the dependent if.
  change (if h : (fifthStageSpanningTree n hn).Adj e.1.1.1 e.1.1.2
    then (0 : ℤ) else w ⟨e.1, h⟩) = w e
  rw [dite_eq_right e.2]
  rfl

/-- Every zero extension vanishes on actual spanning-tree edges. -/
theorem terminalStage7B3_nonTree_extend_vanishes_on_tree
    (n : ℕ) (hn : n ≥ 4)
    (w : terminalStage7B3_NonTreeOrientedEdge n hn → ℤ)
    (e : terminalStage7B3_OrientedEdge n (fifthStageSpanningTree n hn)) :
    terminalStage7B3_nonTreeExtension n hn w
      (terminalStage7B3_treeEdgeInGraph n hn e) = 0 := by
  classical
  change (if h : (fifthStageSpanningTree n hn).Adj e.1.1 e.1.2
    then (0 : ℤ) else
      w ⟨terminalStage7B3_treeEdgeInGraph n hn e, h⟩) = 0
  exact dite_eq_left e.2.2

/-- Conversely, extending the restriction of any cochain which already
vanishes on the spanning tree changes nothing. This proves the second
half of the linear splitting of the graph's cochain group. -/
theorem terminalStage7B3_nonTree_extend_restrict_of_tree_zero
    (n : ℕ) (hn : n ≥ 4)
    (w : terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) → ℤ)
    (hw : ∀ e : terminalStage7B3_OrientedEdge n (fifthStageSpanningTree n hn),
      w (terminalStage7B3_treeEdgeInGraph n hn e) = 0) :
    terminalStage7B3_nonTreeExtension n hn
      (terminalStage7B3_nonTreeRestriction n hn w) = w := by
  classical
  funext e
  by_cases h : (fifthStageSpanningTree n hn).Adj e.1.1 e.1.2
  · let t : terminalStage7B3_OrientedEdge n (fifthStageSpanningTree n hn) :=
      ⟨e.1, ⟨e.2.1, h⟩⟩
    have hte : terminalStage7B3_treeEdgeInGraph n hn t = e := by
      apply Subtype.ext
      rfl
    have h0 : w e = 0 := by
      rw [← hte]
      exact hw t
    change (if h' : (fifthStageSpanningTree n hn).Adj e.1.1 e.1.2
      then (0 : ℤ) else
        (terminalStage7B3_nonTreeRestriction n hn w) ⟨e, h'⟩) = w e
    rw [dite_eq_left h, h0]
  · change (if h' : (fifthStageSpanningTree n hn).Adj e.1.1 e.1.2
      then (0 : ℤ) else
        (terminalStage7B3_nonTreeRestriction n hn w) ⟨e, h'⟩) = w e
    rw [dite_eq_right h]
    rfl

/-- The map from non-tree coefficients into actual graph cochains is
injective over the integers, even before taking a quotient. -/
theorem terminalStage7B3_nonTreeExtension_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective (terminalStage7B3_nonTreeExtension n hn) := by
  intro w z h
  have h' := congrArg (terminalStage7B3_nonTreeRestriction n hn) h
  simpa only [terminalStage7B3_nonTree_restrict_extend] using h'

#check terminalStage7B3_nonTreeExtension
#check terminalStage7B3_nonTree_restrict_extend
#check terminalStage7B3_nonTree_extend_restrict_of_tree_zero
#check terminalStage7B3_nonTreeExtension_injective
#print axioms terminalStage7B3_nonTreeExtension_injective


/-!
## Y. Uniqueness of the graph H¹ normal form

This section closes the *algebraic uniqueness* part of the graph calculation.
The existence part still requires surjectivity of the integral tree
incidence map; a connected graph alone does not give that theorem.
-/

/-- If a graph coboundary is supported entirely away from the spanning
    tree, both that coboundary and the purported non-tree coefficients
    must vanish. This is the integral torsion-free argument, rather
    than a mere comparison of ranks. -/
theorem terminalStage7B3_coboundary_eq_nonTreeExtension_zero
    (n : ℕ) (hn : n ≥ 4)
    (f : Vertex n → ℤ)
    (z : terminalStage7B3_NonTreeOrientedEdge n hn → ℤ)
    (h : terminalStage7B3_graphDelta n (fifthStageGraph n hn) f =
      terminalStage7B3_nonTreeExtension n hn z) :
    terminalStage7B3_graphDelta n (fifthStageGraph n hn) f = 0 ∧
      z = 0 := by
  have htree : terminalStage7B3_graphDelta n
      (fifthStageSpanningTree n hn) f = 0 := by
    funext e
    have he := congrArg
      (fun q : terminalStage7B3_OrientedEdge n
        (fifthStageGraph n hn) → ℤ =>
          q (terminalStage7B3_treeEdgeInGraph n hn e)) h
    rw [terminalStage7B3_nonTree_extend_vanishes_on_tree] at he
    exact he
  have hgraph :=
    (terminalStage7B3_terminal_tree_kernel_eq_graph_kernel n hn f).mp htree
  refine ⟨hgraph, ?_⟩
  apply terminalStage7B3_nonTreeExtension_injective n hn
  rw [← h, hgraph]
  exact (terminalStage7B3_nonTreeExtension n hn).map_zero.symm

/-- Every integral graph cochain admits a decomposition into a
    coboundary and a coefficient function on the non-tree edges,
    once the remaining genuine tree-incidence surjectivity is proved.
    The decomposition is on the *actual* final graph. -/
theorem terminalStage7B3_graph_decomposition_of_tree_surjective
    (n : ℕ) (hn : n ≥ 4)
    (hsurj : Function.Surjective
      (terminalStage7B3_graphDelta n (fifthStageSpanningTree n hn)))
    (w : terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) → ℤ) :
    ∃ (f : Vertex n → ℤ)
      (z : terminalStage7B3_NonTreeOrientedEdge n hn → ℤ),
        w = terminalStage7B3_graphDelta n (fifthStageGraph n hn) f +
          terminalStage7B3_nonTreeExtension n hn z := by
  obtain ⟨f, hf⟩ :=
    terminalStage7B3_tree_normalization_of_surjective n hn hsurj w
  let u := w - terminalStage7B3_graphDelta n (fifthStageGraph n hn) f
  have hu : ∀ e : terminalStage7B3_OrientedEdge n
      (fifthStageSpanningTree n hn),
      u (terminalStage7B3_treeEdgeInGraph n hn e) = 0 := hf
  have hreconstruct :=
    terminalStage7B3_nonTree_extend_restrict_of_tree_zero n hn u hu
  refine ⟨f, terminalStage7B3_nonTreeRestriction n hn u, ?_⟩
  calc
    w = terminalStage7B3_graphDelta n (fifthStageGraph n hn) f + u := by
      dsimp [u]
      abel
    _ = terminalStage7B3_graphDelta n (fifthStageGraph n hn) f +
          terminalStage7B3_nonTreeExtension n hn
            (terminalStage7B3_nonTreeRestriction n hn u) := by
              rw [hreconstruct]

/-- The non-tree coefficients in such a decomposition are unique.
    Vertex potentials may still differ by an additive constant, which
    is exactly the kernel calculated in section T. -/
theorem terminalStage7B3_graph_decomposition_nonTree_unique
    (n : ℕ) (hn : n ≥ 4)
    (w : terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) → ℤ)
    (f g : Vertex n → ℤ)
    (z t : terminalStage7B3_NonTreeOrientedEdge n hn → ℤ)
    (hf : w = terminalStage7B3_graphDelta n (fifthStageGraph n hn) f +
      terminalStage7B3_nonTreeExtension n hn z)
    (hg : w = terminalStage7B3_graphDelta n (fifthStageGraph n hn) g +
      terminalStage7B3_nonTreeExtension n hn t) :
    z = t := by
  have heq : terminalStage7B3_graphDelta n (fifthStageGraph n hn) (f - g) =
      terminalStage7B3_nonTreeExtension n hn (t - z) := by
    rw [map_sub, map_sub]
    funext e
    have hfg := congrArg
      (fun q : terminalStage7B3_OrientedEdge n
        (fifthStageGraph n hn) → ℤ => q e) (hf.symm.trans hg)
    change
      (terminalStage7B3_graphDelta n (fifthStageGraph n hn) f) e +
        (terminalStage7B3_nonTreeExtension n hn z) e =
      (terminalStage7B3_graphDelta n (fifthStageGraph n hn) g) e +
        (terminalStage7B3_nonTreeExtension n hn t) e at hfg
    change
      (terminalStage7B3_graphDelta n (fifthStageGraph n hn) f) e -
        (terminalStage7B3_graphDelta n (fifthStageGraph n hn) g) e =
      (terminalStage7B3_nonTreeExtension n hn t) e -
        (terminalStage7B3_nonTreeExtension n hn z) e
    omega
  have hz :=
    (terminalStage7B3_coboundary_eq_nonTreeExtension_zero
      n hn (f - g) (t - z) heq).2
  exact (sub_eq_zero.mp hz).symm

/-- The cohomological normal-form statement: every graph 1-cochain
    has a unique non-tree coefficient vector, modulo coboundaries,
    assuming the one still-open integral tree-surjectivity lemma. -/
theorem terminalStage7B3_graph_unique_normal_form_of_tree_surjective
    (n : ℕ) (hn : n ≥ 4)
    (hsurj : Function.Surjective
      (terminalStage7B3_graphDelta n (fifthStageSpanningTree n hn)))
    (w : terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) → ℤ) :
    ∃ z : terminalStage7B3_NonTreeOrientedEdge n hn → ℤ,
      (∃ f : Vertex n → ℤ,
        w = terminalStage7B3_graphDelta n (fifthStageGraph n hn) f +
          terminalStage7B3_nonTreeExtension n hn z) ∧
      (∀ t : terminalStage7B3_NonTreeOrientedEdge n hn → ℤ,
        (∃ g : Vertex n → ℤ,
          w = terminalStage7B3_graphDelta n (fifthStageGraph n hn) g +
            terminalStage7B3_nonTreeExtension n hn t) → t = z) := by
  obtain ⟨f, z, hf⟩ :=
    terminalStage7B3_graph_decomposition_of_tree_surjective n hn hsurj w
  refine ⟨z, ⟨f, hf⟩, ?_⟩
  intro t ht
  obtain ⟨g, hg⟩ := ht
  exact (terminalStage7B3_graph_decomposition_nonTree_unique
    n hn w f g z t hf hg).symm

#check terminalStage7B3_coboundary_eq_nonTreeExtension_zero
#check terminalStage7B3_graph_decomposition_of_tree_surjective
#check terminalStage7B3_graph_decomposition_nonTree_unique
#check terminalStage7B3_graph_unique_normal_form_of_tree_surjective
#print axioms terminalStage7B3_graph_decomposition_nonTree_unique

/-!
## Z. Integral primitives on the actual spanning tree

This is the integral (not rational) construction missing from section Y.
For an oriented edge, its weight reverses sign when traversed backwards.
Summing these weights along the unique root-to-vertex path gives an
integer potential. The path concatenation results for acyclic graphs
show its coboundary agrees with the prescribed edge assignment.

All data refer to the original `fifthStageSpanningTree`; no auxiliary graph
with altered edges is substituted.
-/

/-- The weight of a directed traversal of an undirected edge. This
implements the same increasing-endpoint sign convention used in
`terminalStage7B3_graphDelta`. -/
noncomputable def terminalStage7B3_integralEdgeWeight
    (n : ℕ) (G : SimpleGraph (Vertex n))
    (w : terminalStage7B3_OrientedEdge n G → ℤ)
    (a b : Vertex n) (hab : G.Adj a b) : ℤ := by
  classical
  by_cases h : a < b
  · exact w ⟨(a,b), h, hab⟩
  · have hba : b < a :=
      lt_of_le_of_ne (le_of_not_gt h) hab.ne.symm
    exact -w ⟨(b,a), hba, hab.symm⟩

/-- On a canonically oriented edge the integral is its coefficient. -/
theorem terminalStage7B3_integralEdgeWeight_of_lt
    (n : ℕ) (G : SimpleGraph (Vertex n))
    (w : terminalStage7B3_OrientedEdge n G → ℤ)
    (a b : Vertex n) (hab : G.Adj a b) (h : a < b) :
    terminalStage7B3_integralEdgeWeight n G w a b hab =
      w ⟨(a,b), h, hab⟩ := by
  classical
  simp [terminalStage7B3_integralEdgeWeight, h]

/-- Reversing the same edge negates its integral, also over integers. -/
theorem terminalStage7B3_integralEdgeWeight_reverse
    (n : ℕ) (G : SimpleGraph (Vertex n))
    (w : terminalStage7B3_OrientedEdge n G → ℤ)
    (a b : Vertex n) (hab : G.Adj a b) :
    terminalStage7B3_integralEdgeWeight n G w b a hab.symm =
      -terminalStage7B3_integralEdgeWeight n G w a b hab := by
  classical
  by_cases h : a < b
  · have h' : ¬ b < a := not_lt_of_ge (le_of_lt h)
    simp [terminalStage7B3_integralEdgeWeight, h, h']
  · have h' : b < a :=
      lt_of_le_of_ne (le_of_not_gt h) hab.ne.symm
    simp [terminalStage7B3_integralEdgeWeight, h, h']

/-- Signed sum along a finite walk in the tree. It is a recursively
specified integer, so no topology or field coefficients are involved. -/
noncomputable def terminalStage7B3_integralWalk
    (n : ℕ) (G : SimpleGraph (Vertex n))
    (w : terminalStage7B3_OrientedEdge n G → ℤ) :
    {a b : Vertex n} → G.Walk a b → ℤ
  | _, _, .nil => 0
  | _, _, .cons hab p =>
      terminalStage7B3_integralEdgeWeight n G w _ _ hab +
        terminalStage7B3_integralWalk n G w p

/-- Appending one edge adds exactly its signed integral. -/
theorem terminalStage7B3_integralWalk_concat
    (n : ℕ) (G : SimpleGraph (Vertex n))
    (w : terminalStage7B3_OrientedEdge n G → ℤ)
    {a b c : Vertex n} (p : G.Walk a b) (hab : G.Adj b c) :
    terminalStage7B3_integralWalk n G w (p.concat hab) =
      terminalStage7B3_integralWalk n G w p +
        terminalStage7B3_integralEdgeWeight n G w b c hab := by
  induction p with
  | nil =>
      simp [SimpleGraph.Walk.concat_nil, terminalStage7B3_integralWalk]
  | cons h p ih =>
      simp only [SimpleGraph.Walk.concat_cons,
        terminalStage7B3_integralWalk]
      rw [ih]
      abel

/-- Choose the unique simple walk from root to a vertex in a tree. -/
noncomputable def terminalStage7B3_uniqueTreeWalk
    (n : ℕ) (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    (root v : Vertex n) : T.Walk root v :=
  Classical.choose (hT.existsUnique_path root v)

/-- The chosen tree walk has no repeated vertices. -/
theorem terminalStage7B3_uniqueTreeWalk_isPath
    (n : ℕ) (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    (root v : Vertex n) :
    (terminalStage7B3_uniqueTreeWalk n T hT root v).IsPath :=
  (Classical.choose_spec (hT.existsUnique_path root v)).1

/-- Every simple root-to-vertex walk is the selected tree walk. -/
theorem terminalStage7B3_uniqueTreeWalk_eq
    (n : ℕ) (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    (root v : Vertex n) (p : T.Walk root v) (hp : p.IsPath) :
    terminalStage7B3_uniqueTreeWalk n T hT root v = p := by
  exact ((Classical.choose_spec (hT.existsUnique_path root v)).2 p hp).symm

/-- The actual integral potential obtained by summing along the
unique root-to-vertex walk. -/
noncomputable def terminalStage7B3_treePrimitive
    (n : ℕ) (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    (root : Vertex n)
    (w : terminalStage7B3_OrientedEdge n T → ℤ) : Vertex n → ℤ :=
  fun v => terminalStage7B3_integralWalk n T w
    (terminalStage7B3_uniqueTreeWalk n T hT root v)

/-- Along any tree edge, the primitive changes by the prescribed signed
edge weight. This is the key integral-existence statement.
The proof uses acyclicity to show that one root path extends the other
by the given edge; no choice of field or division is needed. -/
theorem terminalStage7B3_treePrimitive_edge
    (n : ℕ) (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    (root : Vertex n)
    (w : terminalStage7B3_OrientedEdge n T → ℤ)
    (a b : Vertex n) (hab : T.Adj a b) :
    terminalStage7B3_treePrimitive n T hT root w b -
      terminalStage7B3_treePrimitive n T hT root w a =
        terminalStage7B3_integralEdgeWeight n T w a b hab := by
  let p := terminalStage7B3_uniqueTreeWalk n T hT root a
  let q := terminalStage7B3_uniqueTreeWalk n T hT root b
  have hp : p.IsPath := terminalStage7B3_uniqueTreeWalk_isPath n T hT root a
  have hq : q.IsPath := terminalStage7B3_uniqueTreeWalk_isPath n T hT root b
  change terminalStage7B3_integralWalk n T w q -
    terminalStage7B3_integralWalk n T w p = _
  by_cases ha : a ∈ q.support
  · have hqeq : q = p.concat hab :=
      hT.isAcyclic.path_concat hp hq hab ha
    rw [hqeq, terminalStage7B3_integralWalk_concat]
    abel
  · have hb : b ∈ p.support :=
      hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        hp hq hab ha
    have hpeq : p = q.concat hab.symm :=
      hT.isAcyclic.path_concat hq hp hab.symm hb
    rw [hpeq, terminalStage7B3_integralWalk_concat]
    rw [terminalStage7B3_integralEdgeWeight_reverse n T w a b hab]
    abel

/-- The signed incidence operator on ANY tree is surjective over ℤ.
This is an explicit construction: the preimage is the root-path primitive. -/
theorem terminalStage7B3_graphDelta_surjective_of_isTree
    (n : ℕ) (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    (root : Vertex n) :
    Function.Surjective (terminalStage7B3_graphDelta n T) := by
  intro w
  refine ⟨terminalStage7B3_treePrimitive n T hT root w, ?_⟩
  funext e
  change terminalStage7B3_treePrimitive n T hT root w e.1.2 -
    terminalStage7B3_treePrimitive n T hT root w e.1.1 = w e
  rw [terminalStage7B3_treePrimitive_edge n T hT root w
    e.1.1 e.1.2 e.2.2]
  exact terminalStage7B3_integralEdgeWeight_of_lt n T w
    e.1.1 e.1.2 e.2.2 e.2.1

/-- This is the precise surjectivity that section Y had left open. -/
theorem terminalStage7B3_terminalTreeDelta_surjective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Surjective
      (terminalStage7B3_graphDelta n (fifthStageSpanningTree n hn)) := by
  exact terminalStage7B3_graphDelta_surjective_of_isTree n
    (fifthStageSpanningTree n hn)
    (fifthStageSpanningTree_isTree n hn)
    (terminalStage7B2C_coneVertex n hn)

/-- Every graph cochain has a decomposition, without any additional
surjectivity hypothesis, into an integral coboundary and an extension
of its unique non-tree coefficient vector. -/
theorem terminalStage7B3_graph_decomposition_unconditional
    (n : ℕ) (hn : n ≥ 4)
    (w : terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) → ℤ) :
    ∃ (f : Vertex n → ℤ)
      (z : terminalStage7B3_NonTreeOrientedEdge n hn → ℤ),
      w = terminalStage7B3_graphDelta n (fifthStageGraph n hn) f +
        terminalStage7B3_nonTreeExtension n hn z := by
  exact terminalStage7B3_graph_decomposition_of_tree_surjective n hn
    (terminalStage7B3_terminalTreeDelta_surjective n hn) w

/-- The complete graph-cochain normal form over ℤ, with existence
and uniqueness and no additional hypotheses. -/
theorem terminalStage7B3_graph_normal_form_unconditional
    (n : ℕ) (hn : n ≥ 4)
    (w : terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) → ℤ) :
    ∃ z : terminalStage7B3_NonTreeOrientedEdge n hn → ℤ,
      (∃ f : Vertex n → ℤ,
        w = terminalStage7B3_graphDelta n (fifthStageGraph n hn) f +
          terminalStage7B3_nonTreeExtension n hn z) ∧
      (∀ t : terminalStage7B3_NonTreeOrientedEdge n hn → ℤ,
        (∃ g : Vertex n → ℤ,
          w = terminalStage7B3_graphDelta n (fifthStageGraph n hn) g +
            terminalStage7B3_nonTreeExtension n hn t) → t = z) := by
  exact terminalStage7B3_graph_unique_normal_form_of_tree_surjective n hn
    (terminalStage7B3_terminalTreeDelta_surjective n hn) w

#check terminalStage7B3_integralEdgeWeight_reverse
#check terminalStage7B3_integralWalk_concat
#check terminalStage7B3_treePrimitive_edge
#check terminalStage7B3_terminalTreeDelta_surjective
#check terminalStage7B3_graph_normal_form_unconditional
#print axioms terminalStage7B3_graph_normal_form_unconditional

/-!
## AA. The actual integral graph H¹ quotient

The previous section proves an unconditional, unique decomposition
`C¹(G;ℤ) = im(δ) ⊕ C¹(non-tree edges;ℤ)` in the sense of coefficients.
Here we turn that statement into a genuine linear equivalence of
modules. No dimension-count argument or passage to a field is used.
-/

/-- Cohomology in degree one of the actual terminal graph, defined as
the literal quotient of integral oriented edge assignments by integral
vertex coboundaries. -/
abbrev terminalStage7B3_terminalGraphHOne
    (n : ℕ) (hn : n ≥ 4) : Type :=
  (terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) → ℤ) ⧸
    (terminalStage7B3_graphDelta n (fifthStageGraph n hn)).range

/-- Send a function supported on non-tree edges to its cohomology class. -/
noncomputable def terminalStage7B3_nonTreeClassMap
    (n : ℕ) (hn : n ≥ 4) :
    (terminalStage7B3_NonTreeOrientedEdge n hn → ℤ) →ₗ[ℤ]
      terminalStage7B3_terminalGraphHOne n hn :=
  ((terminalStage7B3_graphDelta n (fifthStageGraph n hn)).range.mkQ).comp
    (terminalStage7B3_nonTreeExtension n hn)

/-- A non-tree vector with zero graph-cohomology class has all
coefficients zero, by the previously proved uniqueness theorem. -/
theorem terminalStage7B3_nonTreeClassMap_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective (terminalStage7B3_nonTreeClassMap n hn) := by
  intro z t hzt
  let δ := terminalStage7B3_graphDelta n (fifthStageGraph n hn)
  let E := terminalStage7B3_nonTreeExtension n hn
  have hzero : terminalStage7B3_nonTreeClassMap n hn (z - t) = 0 := by
    rw [map_sub, hzt, sub_self]
  have hk : (δ.range.mkQ) (E (z - t)) = 0 := hzero
  have hmem : E (z - t) ∈ δ.range := by
    have hker : E (z - t) ∈ (δ.range.mkQ).ker := hk
    simpa only [Submodule.ker_mkQ] using hker
  obtain ⟨f, hf⟩ := hmem
  have hnorm : z - t = 0 :=
    (terminalStage7B3_coboundary_eq_nonTreeExtension_zero
      n hn f (z - t) hf).2
  exact sub_eq_zero.mp hnorm

/-- Every integral cohomology class has a representative supported
away from the tree. The proof uses the actual integral tree primitive. -/
theorem terminalStage7B3_nonTreeClassMap_surjective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Surjective (terminalStage7B3_nonTreeClassMap n hn) := by
  let δ := terminalStage7B3_graphDelta n (fifthStageGraph n hn)
  let Q := δ.range.mkQ
  intro q
  obtain ⟨w, rfl⟩ := δ.range.mkQ_surjective q
  obtain ⟨f, z, hw⟩ := terminalStage7B3_graph_decomposition_unconditional n hn w
  refine ⟨z, ?_⟩
  have hzero : Q (δ f) = 0 := by
    have hmem : δ f ∈ δ.range := ⟨f, rfl⟩
    have hker : δ f ∈ (δ.range.mkQ).ker := by
      simpa only [Submodule.ker_mkQ] using hmem
    exact hker
  change Q (terminalStage7B3_nonTreeExtension n hn z) = Q w
  rw [hw, map_add, hzero, zero_add]

/-- The first integral cohomology module of the terminal graph is
literally the free coefficient module on non-tree edges. -/
noncomputable def terminalStage7B3_graphHOne_nonTreeLinearEquiv
    (n : ℕ) (hn : n ≥ 4) :
    (terminalStage7B3_NonTreeOrientedEdge n hn → ℤ) ≃ₗ[ℤ]
      terminalStage7B3_terminalGraphHOne n hn :=
  LinearEquiv.ofBijective (terminalStage7B3_nonTreeClassMap n hn)
    ⟨terminalStage7B3_nonTreeClassMap_injective n hn,
     terminalStage7B3_nonTreeClassMap_surjective n hn⟩

#check terminalStage7B3_nonTreeClassMap
#check terminalStage7B3_nonTreeClassMap_injective
#check terminalStage7B3_nonTreeClassMap_surjective
#check terminalStage7B3_graphHOne_nonTreeLinearEquiv
#print axioms terminalStage7B3_graphHOne_nonTreeLinearEquiv

/-- Because the graph is finite, functions on its non-tree edges are
linearly equivalent to the corresponding finitely supported free module. -/
noncomputable def terminalStage7B3_graphHOne_freeOriented
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B3_terminalGraphHOne n hn ≃ₗ[ℤ]
      (terminalStage7B3_NonTreeOrientedEdge n hn →₀ ℤ) := by
  classical
  letI : Finite (terminalStage7B3_NonTreeOrientedEdge n hn) :=
    Finite.of_injective
      (fun e : terminalStage7B3_NonTreeOrientedEdge n hn => e.1.1)
      (by
        intro a b h
        apply Subtype.ext
        apply Subtype.ext
        exact h)
  exact (terminalStage7B3_graphHOne_nonTreeLinearEquiv n hn).symm.trans
    (Finsupp.linearEquivFunOnFinite ℤ ℤ
      (terminalStage7B3_NonTreeOrientedEdge n hn)).symm

#check terminalStage7B3_graphHOne_freeOriented
#print axioms terminalStage7B3_graphHOne_freeOriented

/-!
## AB. The reduced degree-zero graph calculation

The augmentation image consists of integral constant potentials.  Since
the terminal graph is connected, this image is precisely the kernel of
its 0-to-1 coboundary. This establishes the reduced-degree-zero part
of the actual terminal graph's cochain computation.
-/

/-- The genuine integral augmentation in graph cohomological degree zero. -/
def terminalStage7B3_graphConstant
    (n : ℕ) : ℤ →ₗ[ℤ] (Vertex n → ℤ) where
  toFun := fun z _ => z
  map_add' := by
    intro x y
    rfl
  map_smul' := by
    intro x y
    rfl

/-- Reduced exactness at the vertices of the *actual* terminal graph. -/
theorem terminalStage7B3_graphReducedHZero_exact
    (n : ℕ) (hn : n ≥ 4) :
    (terminalStage7B3_graphConstant n).range =
      (terminalStage7B3_graphDelta n (fifthStageGraph n hn)).ker := by
  ext f
  constructor
  · rintro ⟨z, rfl⟩
    apply (terminalStage7B3_graphDelta_connected_kernel n
      (fifthStageGraph n hn)
      (fifthStage_final_graph_connected n hn) _).mpr
    intro a b
    rfl
  · intro hf
    have hconstant :=
      (terminalStage7B3_graphDelta_connected_kernel n
        (fifthStageGraph n hn)
        (fifthStage_final_graph_connected n hn) f).mp hf
    let root := terminalStage7B2C_coneVertex n hn
    refine ⟨f root, ?_⟩
    funext v
    exact hconstant root v

#check terminalStage7B3_graphReducedHZero_exact
#print axioms terminalStage7B3_graphReducedHZero_exact

/-!
## AC. Exact remaining mathematical obligation

The graph problem is now reduced constructively to a free integral module:
`terminalStage7B3_graphHOne_freeOriented` is an explicit linear equivalence.

To finish the ORIGINAL B3 theorem (rather than just the graph theorem), one
must still prove that every `OneStepCollapse` induces a cochain homotopy
equivalence for the actual signed simplicial cochain complexes indexed by
the faces of its source and target. Applying this through
`fifthStage_dual_to_graph_chain`, identifying the resulting terminal cochain
complex with `terminalStage7B3_graphDelta`, and matching the two finite
non-tree-edge index types will then fill the previously stated
`terminalStage7B3_DualCohomologyComputation` structure. None of those
comparisons follows from the presently proved graph quotient alone.

In particular, there is deliberately NO declaration named
`terminalStage7B3_graphCohomology_proved` in this file: claiming it now
would incorrectly turn the remaining cochain comparison into an axiom.
-/


/-!
## AD. Exact identification of non-tree edge bases

The graph cochain quotient has been expressed using canonically oriented
edges. The target module in section F uses the ORIGINAL unordered Sym2
non-tree edges. We now identify the two finite index types, rather than
silently asserting that their cardinalities are equal.
-/

/-- Forget the canonical orientation of a non-tree edge. -/
noncomputable def terminalStage7B3_orientedNonTreeToSym2
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B3_NonTreeOrientedEdge n hn →
      terminalStage7B3_nonTreeEdgeIndex n hn := by
  classical
  intro e
  refine ⟨s(e.1.1.1, e.1.1.2), ?_⟩
  apply Finset.mem_sdiff.mpr
  constructor
  · apply (mem_fifthStageFiniteEdges_iff n _ _).mpr
    exact (SimpleGraph.mem_edgeSet _).mpr e.1.2.2
  · intro he
    apply e.2
    exact (SimpleGraph.mem_edgeSet _).mp
      ((mem_fifthStageFiniteEdges_iff n _ _).mp he)

/-- Two strictly ordered representatives of one unoriented edge
have the same endpoints in the same order. -/
theorem terminalStage7B3_orientedNonTreeToSym2_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective (terminalStage7B3_orientedNonTreeToSym2 n hn) := by
  intro e f hef
  have hsym : s(e.1.1.1, e.1.1.2) = s(f.1.1.1, f.1.1.2) :=
    congrArg Subtype.val hef
  rcases (Sym2.eq_iff.mp hsym) with h | h
  · apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext h.1 h.2
  · have he : e.1.1.1 < e.1.1.2 := e.1.2.1
    have hf : f.1.1.1 < f.1.1.2 := f.1.2.1
    rw [h.1, h.2] at he
    exact (Nat.lt_asymm hf he).elim

/-- Each original non-tree Sym2 edge has a unique increasing-endpoint
orientation, hence is represented in the new integral graph cochain type. -/
theorem terminalStage7B3_orientedNonTreeToSym2_surjective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Surjective (terminalStage7B3_orientedNonTreeToSym2 n hn) := by
  classical
  intro e
  rcases e with ⟨e, he⟩
  revert he
  refine Sym2.inductionOn e ?_
  intro a b he
  have hgraph : (fifthStageGraph n hn).Adj a b :=
    (SimpleGraph.mem_edgeSet _).mp
      ((mem_fifthStageFiniteEdges_iff n _ _).mp
        (Finset.mem_sdiff.mp he).1)
  have htree : ¬ (fifthStageSpanningTree n hn).Adj a b := by
    intro hab
    exact (Finset.mem_sdiff.mp he).2
      ((mem_fifthStageFiniteEdges_iff n _ _).mpr
        ((SimpleGraph.mem_edgeSet _).mpr hab))
  rcases lt_trichotomy a b with hlt | heq | hgt
  · refine ⟨⟨⟨(a, b), hlt, hgraph⟩, htree⟩, ?_⟩
    apply Subtype.ext
    rfl
  · exact False.elim (hgraph.ne heq)
  · refine ⟨⟨⟨(b, a), hgt, hgraph.symm⟩, ?_⟩, ?_⟩
    · intro h
      exact htree h.symm
    · apply Subtype.ext
      exact Sym2.eq_swap

/-- Exact equivalence of the original and canonically oriented bases. -/
noncomputable def terminalStage7B3_nonTreeOrientedEquiv
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B3_NonTreeOrientedEdge n hn ≃
      terminalStage7B3_nonTreeEdgeIndex n hn :=
  Equiv.ofBijective
    (terminalStage7B3_orientedNonTreeToSym2 n hn)
    ⟨terminalStage7B3_orientedNonTreeToSym2_injective n hn,
     terminalStage7B3_orientedNonTreeToSym2_surjective n hn⟩

/-- This is the final graph-level integral cohomology isomorphism:
the quotient of actual integral graph cochains by actual integer
coboundaries is the original predicted free module on non-tree edges. -/
noncomputable def terminalStage7B3_terminalGraphHOne_predictedFreeModule
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B3_terminalGraphHOne n hn ≃ₗ[ℤ]
      (terminalStage7B3_nonTreeEdgeIndex n hn →₀ ℤ) :=
  (terminalStage7B3_graphHOne_freeOriented n hn).trans
    (Finsupp.domLCongr (terminalStage7B3_nonTreeOrientedEquiv n hn))

/-- The oriented non-tree edge count equals the original Sym2 count. -/
theorem terminalStage7B3_nonTreeOriented_rank
    (n : ℕ) (hn : n ≥ 4) :
    (letI : Finite (terminalStage7B3_NonTreeOrientedEdge n hn) :=
      Finite.of_injective
        (fun e : terminalStage7B3_NonTreeOrientedEdge n hn => e.1.1)
        (by
          intro a b h
          apply Subtype.ext
          apply Subtype.ext
          exact h)
     letI : Fintype (terminalStage7B3_NonTreeOrientedEdge n hn) :=
       Fintype.ofFinite _
     Fintype.card (terminalStage7B3_NonTreeOrientedEdge n hn)) =
      (fifthStageNonTreeEdges n hn).card := by
  classical
  let : Finite (terminalStage7B3_NonTreeOrientedEdge n hn) :=
    Finite.of_injective
      (fun e : terminalStage7B3_NonTreeOrientedEdge n hn => e.1.1)
      (by
        intro a b h
        apply Subtype.ext
        apply Subtype.ext
        exact h)
  let : Fintype (terminalStage7B3_NonTreeOrientedEdge n hn) :=
    Fintype.ofFinite _
  rw [Fintype.card_congr (terminalStage7B3_nonTreeOrientedEquiv n hn)]
  simp only [terminalStage7B3_nonTreeEdgeIndex]
  exact Fintype.card_coe _

#check terminalStage7B3_nonTreeOrientedEquiv
#check terminalStage7B3_terminalGraphHOne_predictedFreeModule
#check terminalStage7B3_nonTreeOriented_rank
#print axioms terminalStage7B3_terminalGraphHOne_predictedFreeModule


/-!
## AD. Cohomology transfer across an explicit integral cochain deformation retract

This is the algebraic step needed by the actual dual collapse chain.  The
next lemmas are *unconditional implications* between concrete linear maps,
not homology computations obtained by assuming the desired conclusion.

We use three consecutive degrees, since homology in a fixed degree only
uses the incoming and outgoing differentials.  A one-step simplicial
collapse must eventually instantiate the restrictions, sections and the
homotopy below for the actual signed coboundaries on two `CutComplex`es.
-/

/-- A cocycle in the larger complex is exact whenever the corresponding
cocycle in the retract is exact.  All maps are integral linear maps and
the homotopy identity is stated explicitly. -/
theorem terminalStage7B3_SDR_exactness_backward
    {A B C A' B' C' : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    [AddCommGroup C] [Module ℤ C]
    [AddCommGroup A'] [Module ℤ A']
    [AddCommGroup B'] [Module ℤ B']
    [AddCommGroup C'] [Module ℤ C']
    (D : A →ₗ[ℤ] B) (E : B →ₗ[ℤ] C)
    (D' : A' →ₗ[ℤ] B') (E' : B' →ₗ[ℤ] C')
    (rB : B →ₗ[ℤ] B') (rC : C →ₗ[ℤ] C')
    (iA : A' →ₗ[ℤ] A) (iB : B' →ₗ[ℤ] B)
    (H : B →ₗ[ℤ] A) (J : C →ₗ[ℤ] B)
    (hrE : ∀ b, E' (rB b) = rC (E b))
    (hiD : ∀ a, D (iA a) = iB (D' a))
    (hhom : ∀ b, b - iB (rB b) = D (H b) + J (E b))
    (hExact : ∀ b : B', E' b = 0 → ∃ a : A', D' a = b)
    (b : B) (hb : E b = 0) :
    ∃ a : A, D a = b := by
  have hcycle : E' (rB b) = 0 := by
    rw [hrE, hb, map_zero]
  obtain ⟨a', ha'⟩ := hExact (rB b) hcycle
  have hh := hhom b
  rw [hb, map_zero, add_zero] at hh
  refine ⟨iA a' + H b, ?_⟩
  calc
    D (iA a' + H b) = D (iA a') + D (H b) := map_add D _ _
    _ = iB (D' a') + D (H b) := by rw [hiD]
    _ = iB (rB b) + D (H b) := by rw [ha']
    _ = b := by rw [← hh]; abel

/-- Exactness in the larger complex descends to the retract when the
retraction is a chain map, the section sends cocycles to cocycles, and
the retraction has a genuine right inverse. -/
theorem terminalStage7B3_SDR_exactness_forward
    {A B C A' B' C' : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    [AddCommGroup C] [Module ℤ C]
    [AddCommGroup A'] [Module ℤ A']
    [AddCommGroup B'] [Module ℤ B']
    [AddCommGroup C'] [Module ℤ C']
    (D : A →ₗ[ℤ] B) (E : B →ₗ[ℤ] C)
    (D' : A' →ₗ[ℤ] B') (E' : B' →ₗ[ℤ] C')
    (rA : A →ₗ[ℤ] A') (rB : B →ₗ[ℤ] B')
    (iB : B' →ₗ[ℤ] B) (iC : C' →ₗ[ℤ] C)
    (hrD : ∀ a, rB (D a) = D' (rA a))
    (hiE : ∀ b, E (iB b) = iC (E' b))
    (hsection : ∀ b, rB (iB b) = b)
    (hExact : ∀ b : B, E b = 0 → ∃ a : A, D a = b)
    (b : B') (hb : E' b = 0) :
    ∃ a : A', D' a = b := by
  have hcycle : E (iB b) = 0 := by
    rw [hiE, hb, map_zero]
  obtain ⟨a, ha⟩ := hExact (iB b) hcycle
  refine ⟨rA a, ?_⟩
  rw [← hrD, ha, hsection]

/-- A degreewise cochain deformation retract detects when two cocycles
represent the same integral cohomology class.  This theorem does not
assume freeness, finite-dimensionality or rational coefficients. -/
theorem terminalStage7B3_SDR_cohomologous_iff
    {A B C A' B' : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    [AddCommGroup C] [Module ℤ C]
    [AddCommGroup A'] [Module ℤ A']
    [AddCommGroup B'] [Module ℤ B']
    (D : A →ₗ[ℤ] B) (E : B →ₗ[ℤ] C)
    (D' : A' →ₗ[ℤ] B')
    (rA : A →ₗ[ℤ] A') (rB : B →ₗ[ℤ] B')
    (iA : A' →ₗ[ℤ] A) (iB : B' →ₗ[ℤ] B)
    (H : B →ₗ[ℤ] A) (J : C →ₗ[ℤ] B)
    (hrD : ∀ a, rB (D a) = D' (rA a))
    (hiD : ∀ a, D (iA a) = iB (D' a))
    (hhom : ∀ b, b - iB (rB b) = D (H b) + J (E b))
    (x y : B) (hx : E x = 0) (hy : E y = 0) :
    (∃ a : A, D a = x - y) ↔
      (∃ a : A', D' a = rB x - rB y) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨rA a, ?_⟩
    rw [← hrD, ha, map_sub]
  · rintro ⟨a', ha'⟩
    have hxx := hhom x
    have hyy := hhom y
    rw [hx, map_zero, add_zero] at hxx
    rw [hy, map_zero, add_zero] at hyy
    refine ⟨iA a' + H x - H y, ?_⟩
    calc
      D (iA a' + H x - H y) =
          iB (D' a') + D (H x) - D (H y) := by
            rw [map_sub, map_add, hiD]
      _ = iB (rB x - rB y) +
          (x - iB (rB x)) - (y - iB (rB y)) := by
            rw [ha', ← hxx, ← hyy]
      _ = x - y := by
        rw [map_sub]
        abel

/-- Every cocycle downstairs has a cocycle lift when the cochain
section is compatible with the next differential. -/
theorem terminalStage7B3_SDR_cocycle_class_surjective
    {B C B' C' : Type*}
    [AddCommGroup B] [Module ℤ B]
    [AddCommGroup C] [Module ℤ C]
    [AddCommGroup B'] [Module ℤ B']
    [AddCommGroup C'] [Module ℤ C']
    (E : B →ₗ[ℤ] C) (E' : B' →ₗ[ℤ] C')
    (rB : B →ₗ[ℤ] B')
    (iB : B' →ₗ[ℤ] B) (iC : C' →ₗ[ℤ] C)
    (hiE : ∀ b, E (iB b) = iC (E' b))
    (hsection : ∀ b, rB (iB b) = b)
    (b : B') (hb : E' b = 0) :
    ∃ x : B, E x = 0 ∧ rB x = b := by
  refine ⟨iB b, ?_, hsection b⟩
  rw [hiE, hb, map_zero]

/-!
## AE. The exact combinatorial content of a one-step collapse

A collapse does not remove an arbitrary collection of basis vectors:
its only missing simplices are precisely the free face and its unique
coface.  The next facts are for *any* `CutComplex`, not just the
initial Möbius dual, and permit construction of degreewise restriction
maps without accidentally removing other faces.
-/

/-- No simplex other than the specified free face and its coface is
removed by a genuine elementary collapse. -/
theorem terminalStage7B3_collapse_face_partition
    (n : ℕ) (K : CutComplex n)
    (σ τ s : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) :
    K.IsFace (s : Set (Vertex n)) ↔
      (collapsedComplex n K σ τ hp).IsFace (s : Set (Vertex n)) ∨
        s = σ ∨ s = τ := by
  rw [terminalStage7B3_collapsed_face_iff]
  constructor
  · intro hs
    by_cases hσ : s = σ
    · exact Or.inr (Or.inl hσ)
    by_cases hτ : s = τ
    · exact Or.inr (Or.inr hτ)
    exact Or.inl ⟨hs, hσ, hτ⟩
  · rintro (⟨hs, _, _⟩ | hσ | hτ)
    · exact hs
    · subst s
      exact hp.1
    · subst s
      exact hp.2.1

/-- The free simplex has *no* other cofaces, in any dimension.  This
is stronger than the uniqueness of the codimension-one coface used
to establish the unit pivot. -/
theorem terminalStage7B3_freeFace_cofaces_exact
    (n : ℕ) (K : CutComplex n)
    (σ τ s : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (hs : K.IsFace (s : Set (Vertex n)))
    (hsub : σ ⊆ s) :
    s = σ ∨ s = τ := by
  rcases hp with ⟨_, _, _, _, _, hunique⟩
  have hset : (σ : Set (Vertex n)) ⊆ (s : Set (Vertex n)) := by
    intro v hv
    exact hsub hv
  rcases hunique (s : Set (Vertex n)) hs hset with h | h
  · exact Or.inl (Finset.coe_inj.mp h)
  · exact Or.inr (Finset.coe_inj.mp h)


/-- The two faces in a genuine elementary collapse differ by exactly one
vertex.  This gives the unique nonzero (hence unimodular) diagonal entry
of the associated simplicial coboundary cancellation. -/
theorem terminalStage7B3_collapse_pair_has_integral_unit
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) :
    ∃ v : Vertex n,
      v ∈ τ ∧ v ∉ σ ∧ τ = insert v σ ∧
      terminalStage7IncidenceSign n σ v *
        terminalStage7IncidenceSign n σ v = (1 : ℤ) := by
  classical
  have hproper : σ ⊂ τ := hp.2.2.2.1
  have hcard : τ.card = σ.card + 1 := hp.2.2.2.2.1
  obtain ⟨v, hvτ, hvσ⟩ := Finset.exists_of_ssubset hproper
  have hsub : insert v σ ⊆ τ :=
    Finset.insert_subset hvτ hproper.subset
  have hcount : (insert v σ).card = τ.card := by
    rw [Finset.card_insert_of_notMem hvσ]
    omega
  have hinsertion : insert v σ = τ :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨v, hvτ, hvσ, hinsertion.symm, ?_⟩
  exact terminalStage7B3_incidence_sign_square n σ v

/-- All remaining faces of the same cardinality survive the collapse.
The two exceptional cardinalities are exactly those of σ and τ. -/
theorem terminalStage7B3_otherCardinality_survives
    (n : ℕ) (K : CutComplex n)
    (σ τ s : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (hs : K.IsFace (s : Set (Vertex n)))
    (hcardσ : s.card ≠ σ.card)
    (hcardτ : s.card ≠ τ.card) :
    (collapsedComplex n K σ τ hp).IsFace
      (s : Set (Vertex n)) := by
  apply (terminalStage7B3_collapsed_face_iff n K σ τ s hp).2
  refine ⟨hs, ?_, ?_⟩
  · intro heq
    apply hcardσ
    rw [heq]
  · intro heq
    apply hcardτ
    rw [heq]


/-- Every actual one-step collapse in the certified Möbius collapse chain
possesses a definite integral unit pivot.  The claim is about the
original face predicate and the actual relative cardinalities; it is
not the still-unproved cohomology comparison map. -/
theorem terminalStage7B3_oneStep_actual_unit_pivot
    (n : ℕ) (K L : CutComplex n)
    (hstep : OneStepCollapse n K L) :
    ∃ (σ τ : Finset (Vertex n))
      (hp : IsElementaryCollapsePair n K σ τ),
      collapsedComplex n K σ τ hp = L ∧
      (∃ v : Vertex n, v ∈ τ ∧ v ∉ σ ∧
        τ = insert v σ ∧
        terminalStage7IncidenceSign n σ v *
          terminalStage7IncidenceSign n σ v = (1 : ℤ)) := by
  rcases hstep with ⟨σ, τ, hp, hKL⟩
  exact ⟨σ, τ, hp, hKL,
    terminalStage7B3_collapse_pair_has_integral_unit n K σ τ hp⟩

/-- Every chain of actual combinatorial elementary collapses transports
any degreewise property stable under the explicit one-step rules above.
This is the induction principle already proved in B3, with no new
hypotheses about the particular stages of the Möbius graph. -/
theorem terminalStage7B3_collapseChain_backward_exactProperty
    (n : ℕ) (hn : n ≥ 4)
    (P : CutComplex n → ℕ → Prop)
    (hstep : ∀ K L, OneStepCollapse n K L →
      ∀ d, P L d → P K d)
    (hterminal : ∀ d, P (fourthSpokeAfter n hn Finset.univ) d) :
    ∀ d, P (mobiusDualComplex n) d := by
  exact terminalStage7B3_degreewise_property_from_terminal
    n hn P hstep hterminal


/-!
## AG. Face-indexed integral cochains for an arbitrary intermediate complex

The earlier dual cochain type was specialized to `mobiusDualComplex`.  A
one-step collapse changes the underlying finite face predicate, so to
perform the promised comparison we first need cochain modules that are
indexed by **every intermediate** `CutComplex n`.  All of these definitions
use the genuine original simplicial faces and integral coefficients.
-/

/-- A simplex of a specified cardinality in an arbitrary complex. -/
def terminalStage7B3_intermediateFaceIndex
    (n : ℕ) (K : CutComplex n) (k : ℕ) : Type :=
  {s : Finset (Vertex n) //
    s.card = k ∧ K.IsFace (s : Set (Vertex n))}

noncomputable instance terminalStage7B3_intermediateFaceIndex_fintype
    (n : ℕ) (K : CutComplex n) (k : ℕ) :
    Fintype (terminalStage7B3_intermediateFaceIndex n K k) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

/-- The free integral simplicial cochain module in cardinality `k`. -/
abbrev terminalStage7B3_intermediateCochains
    (n : ℕ) (K : CutComplex n) (k : ℕ) :=
  terminalStage7B3_intermediateFaceIndex n K k →₀ ℤ

/-- A genuine retained face supplies an index in the original complex. -/
noncomputable def terminalStage7B3_retainedFaceInOriginal
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n
      (collapsedComplex n K σ τ hp) k) :
    terminalStage7B3_intermediateFaceIndex n K k := by
  refine ⟨s.1, s.property.1, ?_⟩
  exact ((terminalStage7B3_collapsed_face_iff
    n K σ τ s.1 hp).mp s.property.2).1

/-- The retained-face injection is faithful: different simplices never
acquire the same basis index under a collapse. -/
theorem terminalStage7B3_retainedFaceInOriginal_injective
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (k : ℕ) :
    Function.Injective
      (terminalStage7B3_retainedFaceInOriginal n K σ τ hp k) := by
  intro s t h
  apply Subtype.ext
  exact congrArg (fun u => u.1) h

/-- An old basis simplex either survives with an identical underlying
face or is exactly one of the two faces removed by the collapse. -/
theorem terminalStage7B3_intermediate_face_index_cases
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k) :
    (∃ t : terminalStage7B3_intermediateFaceIndex n
        (collapsedComplex n K σ τ hp) k,
        terminalStage7B3_retainedFaceInOriginal n K σ τ hp k t = s) ∨
    (k = σ.card ∧ s.1 = σ) ∨
    (k = τ.card ∧ s.1 = τ) := by
  rcases (terminalStage7B3_collapse_face_partition
    n K σ τ s.1 hp).mp s.property.2 with hkeep | hσ | hτ
  · left
    refine ⟨⟨s.1, s.property.1, hkeep⟩, ?_⟩
    apply Subtype.ext
    rfl
  · right
    left
    refine ⟨?_, hσ⟩
    have hcard := s.property.1
    rw [hσ] at hcard
    exact hcard.symm
  · right
    right
    refine ⟨?_, hτ⟩
    have hcard := s.property.1
    rw [hτ] at hcard
    exact hcard.symm

/-- In every degree other than the two consecutive deleted degrees,
all face bases survive, not just the total number of generators. -/
theorem terminalStage7B3_intermediate_all_faces_retained
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (k : ℕ) (hkσ : k ≠ σ.card) (hkτ : k ≠ τ.card)
    (s : terminalStage7B3_intermediateFaceIndex n K k) :
    ∃ t : terminalStage7B3_intermediateFaceIndex n
        (collapsedComplex n K σ τ hp) k,
      terminalStage7B3_retainedFaceInOriginal n K σ τ hp k t = s := by
  rcases terminalStage7B3_intermediate_face_index_cases
      n K σ τ hp k s with h | h | h
  · exact h
  · exact False.elim (hkσ h.1)
  · exact False.elim (hkτ h.1)


/-!
## AH. Actual degreewise cochain restriction and zero extension

These maps are defined on the intermediate simplicial cochains above.
They are *not yet* promoted to chain maps: proving compatibility with
the signed coboundary is the remaining structural calculation.
-/

/-- Forget the two deleted face coordinates of the old cochain group.
The value of the map on each basis element is completely explicit. -/
noncomputable def terminalStage7B3_collapseRestriction
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ) :
    terminalStage7B3_intermediateCochains n K k →ₗ[ℤ]
      terminalStage7B3_intermediateCochains n
        (collapsedComplex n K σ τ hp) k := by
  classical
  exact Finsupp.linearCombination ℤ (fun s =>
    if hkeep : (collapsedComplex n K σ τ hp).IsFace
        (s.1 : Set (Vertex n)) then
      Finsupp.single
        (⟨s.1, s.property.1, hkeep⟩ :
          terminalStage7B3_intermediateFaceIndex n
            (collapsedComplex n K σ τ hp) k) (1 : ℤ)
    else 0)

/-- Extend a retained cochain by zero on the two deleted basis simplices. -/
noncomputable def terminalStage7B3_collapseZeroExtension
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ) :
    terminalStage7B3_intermediateCochains n
      (collapsedComplex n K σ τ hp) k →ₗ[ℤ]
      terminalStage7B3_intermediateCochains n K k := by
  classical
  exact Finsupp.linearCombination ℤ (fun s =>
    Finsupp.single
      (terminalStage7B3_retainedFaceInOriginal n K σ τ hp k s)
      (1 : ℤ))

/-- A deleted free face or deleted coface is sent to zero by restriction. -/
theorem terminalStage7B3_collapseRestriction_erases_pair
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (a : ℤ) (hremoved : s.1 = σ ∨ s.1 = τ) :
    terminalStage7B3_collapseRestriction n K σ τ hp k
      (Finsupp.single s a) = 0 := by
  classical
  have hnot : ¬ (collapsedComplex n K σ τ hp).IsFace
      (s.1 : Set (Vertex n)) := by
    intro h
    have hf := (terminalStage7B3_collapsed_face_iff n K σ τ s.1 hp).mp h
    rcases hremoved with hs | ht
    · exact hf.2.1 hs
    · exact hf.2.2 ht
  simp [terminalStage7B3_collapseRestriction, hnot]

/-- Restriction after zero-extension is the identity in each cardinality
degree.  This is a statement about actual integral cochains, not an
assumption about derived cohomology. -/
theorem terminalStage7B3_collapseRestriction_extension
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (w : terminalStage7B3_intermediateCochains n
      (collapsedComplex n K σ τ hp) k) :
    terminalStage7B3_collapseRestriction n K σ τ hp k
      (terminalStage7B3_collapseZeroExtension n K σ τ hp k w) = w := by
  classical
  -- Establish the left inverse as an identity of linear maps.
  have hmaps :
      (terminalStage7B3_collapseRestriction n K σ τ hp k).comp
        (terminalStage7B3_collapseZeroExtension n K σ τ hp k) =
          LinearMap.id := by
    apply Finsupp.lhom_ext
    intro s a
    let t := terminalStage7B3_retainedFaceInOriginal n K σ τ hp k s
    have hkeep :
        (collapsedComplex n K σ τ hp).IsFace (t.1 : Set (Vertex n)) := by
      change (collapsedComplex n K σ τ hp).IsFace (s.1 : Set (Vertex n))
      exact s.property.2
    have hidx :
        (⟨t.1, t.property.1, hkeep⟩ :
          terminalStage7B3_intermediateFaceIndex n
            (collapsedComplex n K σ τ hp) k) = s := by
      apply Subtype.ext
      rfl
    have hext :
        terminalStage7B3_collapseZeroExtension n K σ τ hp k
          (Finsupp.single s a) = Finsupp.single t a := by
      simp [terminalStage7B3_collapseZeroExtension, t,
        Finsupp.linearCombination_single]
    have hrest :
        terminalStage7B3_collapseRestriction n K σ τ hp k
          (Finsupp.single t a) = Finsupp.single s a := by
      simp [terminalStage7B3_collapseRestriction,
        Finsupp.linearCombination_single, hkeep, hidx]
    change terminalStage7B3_collapseRestriction n K σ τ hp k
        (terminalStage7B3_collapseZeroExtension n K σ τ hp k
          (Finsupp.single s a)) = Finsupp.single s a
    rw [hext]
    exact hrest
  have hw := congrArg
    (fun f : terminalStage7B3_intermediateCochains n
      (collapsedComplex n K σ τ hp) k →ₗ[ℤ]
        terminalStage7B3_intermediateCochains n
          (collapsedComplex n K σ τ hp) k => f w) hmaps
  simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hw

/-!
## AF. Exact remaining formal implication, not yet established

The universal theorems above identify exactly what the *concrete*
cochain construction for a simplicial collapse must prove:

* degreewise restriction and corrected section for `CutComplex n`;
* their compatibility with the **signed** simplicial coboundary;
* an integral homotopy `id - section ∘ restriction = δH + Hδ`;
* identification of the terminal simplicial cochain complex with the
  explicitly computed graph complex in sections T–AC.

Once these are proved for every `OneStepCollapse`, the already proven
`fifthStage_dual_to_graph_chain` yields a genuinely unconditional
`terminalStage7B3_DualCohomologyComputation`.  The latter is NOT yet
constructed by this module.  A successful compilation of the current
auxiliary results is not sufficient to claim B3 complete.
-/

#check terminalStage7B3_SDR_exactness_backward
#check terminalStage7B3_SDR_exactness_forward
#check terminalStage7B3_SDR_cohomologous_iff
#check terminalStage7B3_SDR_cocycle_class_surjective
#check terminalStage7B3_collapse_face_partition
#check terminalStage7B3_freeFace_cofaces_exact
#check terminalStage7B3_collapse_pair_has_integral_unit
#check terminalStage7B3_otherCardinality_survives
#check terminalStage7B3_oneStep_actual_unit_pivot
#check terminalStage7B3_collapseChain_backward_exactProperty
#check terminalStage7B3_intermediate_face_index_cases
#check terminalStage7B3_intermediate_all_faces_retained
#check terminalStage7B3_collapseRestriction
#check terminalStage7B3_collapseZeroExtension
#check terminalStage7B3_collapseRestriction_extension
#print axioms terminalStage7B3_SDR_cohomologous_iff
#print axioms terminalStage7B3_collapse_face_partition


/-!
## AI. Genuine signed coboundary on every intermediate simplicial complex

A collapse can be compared with the original Alexander-dual coboundary only
when all its intermediate chain modules carry the same incidence convention.
The coefficient of a codimension-one face is the **sum of actual signed
vertex deletions**, not an arbitrary matrix entry or a mod-two count.

This construction works for any `CutComplex n`.  Its naturality under
restriction, its square-zero identity, and the one-step quasi-isomorphism
must still be proved before the unconditional B3 result follows.
-/

/-- The actual signed coefficient of a face `s` in the boundary of a face
`t`, evaluated as an integer.  It is well-defined for all face indices and
all cardinalities, including the augmented empty-face degree. -/
noncomputable def terminalStage7B3_intermediateIncidenceCoeff
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (t : terminalStage7B3_intermediateFaceIndex n K (k + 1)) : ℤ := by
  classical
  exact ∑ v ∈ t.1,
    if t.1.erase v = s.1 then terminalStage7IncidenceSign n t.1 v else 0

/-- The standard signed coface sum on a single integral basis generator. -/
noncomputable def terminalStage7B3_intermediateCofaceGenerator
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k) :
    terminalStage7B3_intermediateCochains n K (k + 1) := by
  classical
  exact ∑ t : terminalStage7B3_intermediateFaceIndex n K (k + 1),
    Finsupp.single t (terminalStage7B3_intermediateIncidenceCoeff n K k s t)

/-- The genuine integral simplicial coboundary on an arbitrary intermediate
complex in *cardinality* degree `k`. -/
noncomputable def terminalStage7B3_intermediateCoboundary
    (n : ℕ) (K : CutComplex n) (k : ℕ) :
    terminalStage7B3_intermediateCochains n K k →ₗ[ℤ]
      terminalStage7B3_intermediateCochains n K (k + 1) :=
  Finsupp.linearCombination ℤ
    (terminalStage7B3_intermediateCofaceGenerator n K k)

/-- On a basis simplex, the new differential is the explicit coface sum. -/
theorem terminalStage7B3_intermediateCoboundary_single_one
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k) :
    terminalStage7B3_intermediateCoboundary n K k
      (Finsupp.single s (1 : ℤ)) =
      terminalStage7B3_intermediateCofaceGenerator n K k s := by
  simp [terminalStage7B3_intermediateCoboundary]

/-- Integer linearity with no reduction of signs modulo two. -/
theorem terminalStage7B3_intermediateCoboundary_single
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k) (a : ℤ) :
    terminalStage7B3_intermediateCoboundary n K k
      (Finsupp.single s a) =
      a • terminalStage7B3_intermediateCofaceGenerator n K k s := by
  rw [← Finsupp.smul_single_one s a, map_smul,
    terminalStage7B3_intermediateCoboundary_single_one]

/-!
## AJ. An exactness-transfer criterion for an elementary collapse

This is the more economical route for B3: the degreewise restriction is
an integral cochain map; its kernel is spanned by the two deleted faces,
whose differential is multiplication by `±1`.  Therefore that kernel is
acyclic.  The following lemmas prove the **entire homological algebra**
needed by this argument.  They do not assert that the particular
simplicial restriction satisfies the hypotheses; those are still to be
checked from the real incidence coefficients above.
-/

/-- A one-dimensional kernel on the target of a differential is exact
when its generator is hit with a unit coefficient `ε² = 1`. -/
theorem terminalStage7B3_unitKernel_exact
    {A B B' : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    [AddCommGroup B'] [Module ℤ B']
    (D : A →ₗ[ℤ] B) (rB : B →ₗ[ℤ] B')
    (σ : ℤ →ₗ[ℤ] A) (τ : ℤ →ₗ[ℤ] B)
    (ε : ℤ) (hunit : ε * ε = 1)
    (hD : ∀ z : ℤ, D (σ z) = τ (ε * z))
    (hker : ∀ b : B, rB b = 0 → ∃ z : ℤ, b = τ z)
    (b : B) (hb : rB b = 0) :
    ∃ a : A, D a = b := by
  obtain ⟨z, rfl⟩ := hker b hb
  refine ⟨σ (ε * z), ?_⟩
  rw [hD]
  have hcancel : ε * (ε * z) = z := by
    calc
      ε * (ε * z) = (ε * ε) * z := by ring
      _ = z := by rw [hunit]; ring
  rw [hcancel]

/-- A one-dimensional source kernel has no nonzero cocycles when the
unit incidence hits an injectively embedded target generator. -/
theorem terminalStage7B3_unitKernel_noCycles
    {B C B' : Type*}
    [AddCommGroup B] [Module ℤ B]
    [AddCommGroup C] [Module ℤ C]
    [AddCommGroup B'] [Module ℤ B']
    (E : B →ₗ[ℤ] C) (rB : B →ₗ[ℤ] B')
    (σ : ℤ →ₗ[ℤ] B) (τ : ℤ →ₗ[ℤ] C)
    (hτ : Function.Injective τ)
    (ε : ℤ) (hunit : ε * ε = 1)
    (hE : ∀ z : ℤ, E (σ z) = τ (ε * z))
    (hker : ∀ b : B, rB b = 0 → ∃ z : ℤ, b = σ z)
    (b : B) (hb : rB b = 0) (hcycle : E b = 0) :
    b = 0 := by
  obtain ⟨z, hz⟩ := hker b hb
  have hzero : τ (ε * z) = 0 := by
    rw [← hE, ← hz]
    exact hcycle
  have hεz : ε * z = 0 := hτ (by simpa only [map_zero] using hzero)
  have hz0 : z = 0 := by
    calc
      z = (ε * ε) * z := by rw [hunit]; ring
      _ = ε * (ε * z) := by ring
      _ = 0 := by rw [hεz]; ring
  rw [hz, hz0, map_zero]

/-- Kernel acyclicity one degree above removes the obstruction to
lifting a cocycle through a surjective cochain restriction. -/
theorem terminalStage7B3_acyclicKernel_liftsCocycle
    {B C D B' C' : Type*}
    [AddCommGroup B] [Module ℤ B]
    [AddCommGroup C] [Module ℤ C]
    [AddCommGroup D] [Module ℤ D]
    [AddCommGroup B'] [Module ℤ B']
    [AddCommGroup C'] [Module ℤ C']
    (E : B →ₗ[ℤ] C) (F : C →ₗ[ℤ] D)
    (E' : B' →ₗ[ℤ] C')
    (rB : B →ₗ[ℤ] B') (rC : C →ₗ[ℤ] C')
    (hsq : ∀ b : B, F (E b) = 0)
    (hcomm : ∀ b : B, rC (E b) = E' (rB b))
    (hsurj : Function.Surjective rB)
    (hker : ∀ c : C, F c = 0 → rC c = 0 →
       ∃ b : B, rB b = 0 ∧ E b = c)
    (y : B') (hy : E' y = 0) :
    ∃ x : B, E x = 0 ∧ rB x = y := by
  obtain ⟨x, hx⟩ := hsurj y
  have hrc : rC (E x) = 0 := by
    rw [hcomm, hx, hy]
  obtain ⟨b, hb, hEb⟩ := hker (E x) (hsq x) hrc
  refine ⟨x - b, ?_, ?_⟩
  · rw [map_sub, hEb, sub_self]
  · rw [map_sub, hx, hb, sub_zero]

/-- Kernel acyclicity in the current degree makes exactness of a
cocycle descend AND ascend along a surjective cochain restriction. -/
theorem terminalStage7B3_acyclicKernel_reflectsExactness
    {A B C A' B' : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    [AddCommGroup C] [Module ℤ C]
    [AddCommGroup A'] [Module ℤ A']
    [AddCommGroup B'] [Module ℤ B']
    (D : A →ₗ[ℤ] B) (E : B →ₗ[ℤ] C)
    (D' : A' →ₗ[ℤ] B')
    (rA : A →ₗ[ℤ] A') (rB : B →ₗ[ℤ] B')
    (hsq : ∀ a : A, E (D a) = 0)
    (hcomm : ∀ a : A, rB (D a) = D' (rA a))
    (hsurj : Function.Surjective rA)
    (hker : ∀ b : B, E b = 0 → rB b = 0 → ∃ a : A, D a = b)
    (x : B) (hx : E x = 0) :
    (∃ a : A, D a = x) ↔
      (∃ a' : A', D' a' = rB x) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨rA a, ?_⟩
    rw [← hcomm, ha]
  · rintro ⟨a', ha'⟩
    obtain ⟨a, ha⟩ := hsurj a'
    have hcycle : E (x - D a) = 0 := by
      rw [map_sub, hx, hsq, sub_self]
    have hrest : rB (x - D a) = 0 := by
      rw [map_sub, hcomm, ha, ha', sub_self]
    obtain ⟨t, ht⟩ := hker (x - D a) hcycle hrest
    refine ⟨a + t, ?_⟩
    calc
      D (a + t) = D a + D t := map_add D a t
      _ = D a + (x - D a) := by rw [ht]
      _ = x := by abel

/-- The same exactness criterion identifies integral cohomology classes
of cocycles, rather than only whether a single cocycle is a boundary. -/
theorem terminalStage7B3_acyclicKernel_cohomologous_iff
    {A B C A' B' : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    [AddCommGroup C] [Module ℤ C]
    [AddCommGroup A'] [Module ℤ A']
    [AddCommGroup B'] [Module ℤ B']
    (D : A →ₗ[ℤ] B) (E : B →ₗ[ℤ] C)
    (D' : A' →ₗ[ℤ] B')
    (rA : A →ₗ[ℤ] A') (rB : B →ₗ[ℤ] B')
    (hsq : ∀ a : A, E (D a) = 0)
    (hcomm : ∀ a : A, rB (D a) = D' (rA a))
    (hsurj : Function.Surjective rA)
    (hker : ∀ b : B, E b = 0 → rB b = 0 → ∃ a : A, D a = b)
    (x y : B) (hx : E x = 0) (hy : E y = 0) :
    (∃ a : A, D a = x - y) ↔
      (∃ a' : A', D' a' = rB x - rB y) := by
  have hcycle : E (x - y) = 0 := by
    rw [map_sub, hx, hy, sub_self]
  have hresult := terminalStage7B3_acyclicKernel_reflectsExactness
    D E D' rA rB hsq hcomm hsurj hker (x - y) hcycle
  simpa only [map_sub] using hresult

#check terminalStage7B3_intermediateIncidenceCoeff
#check terminalStage7B3_intermediateCofaceGenerator
#check terminalStage7B3_intermediateCoboundary
#check terminalStage7B3_unitKernel_exact
#check terminalStage7B3_unitKernel_noCycles
#check terminalStage7B3_acyclicKernel_liftsCocycle
#check terminalStage7B3_acyclicKernel_reflectsExactness
#check terminalStage7B3_acyclicKernel_cohomologous_iff
#print axioms terminalStage7B3_acyclicKernel_cohomologous_iff


/-!
## AK. The initial dual complex is an actual intermediate cochain module

The B1 dual degrees are *complementary face cardinalities*.  A cochain
in B1 degree `d` therefore belongs to an intermediate simplicial
cochain group of cardinality `2*n-d`.  The two types of basis vectors
below are definitionally the same finite face but have different
indexed predicates.  This equivalence is needed before any chain-level
comparison with the actual collapses.
-/

/-- Identify B1's complementary-degree dual simplex with a simplex of
the same underlying Alexander-dual complex and *ordinary* cardinality. -/
noncomputable def terminalStage7B3_dualIntermediateIndexEquiv
    (n d : ℕ) (hd : d ≤ 2 * n) :
    terminalStage7DualIndex n d ≃
      terminalStage7B3_intermediateFaceIndex n
        (mobiusDualComplex n) (2 * n - d) where
  toFun := by
    intro s
    refine ⟨s.1, ?_, s.property.2⟩
    have hs := s.property.1
    omega
  invFun := by
    intro s
    refine ⟨s.1, ?_, s.property.2⟩
    have hs := s.property.1
    omega
  left_inv := by
    intro s
    apply Subtype.ext
    rfl
  right_inv := by
    intro s
    apply Subtype.ext
    rfl

/-- The above basis equivalence is a genuine integral linear equivalence
of the finitely supported cochain modules. -/
noncomputable def terminalStage7B3_dualIntermediateCochainsEquiv
    (n d : ℕ) (hd : d ≤ 2 * n) :
    terminalStage7DualCochains n d ≃ₗ[ℤ]
      terminalStage7B3_intermediateCochains n
        (mobiusDualComplex n) (2 * n - d) :=
  Finsupp.domLCongr (terminalStage7B3_dualIntermediateIndexEquiv n d hd)

/-- A basis simplex is unchanged as a finite vertex set by the
complementary-cardinality reindexing. -/
theorem terminalStage7B3_dualIntermediateIndexEquiv_val
    (n d : ℕ) (hd : d ≤ 2 * n)
    (s : terminalStage7DualIndex n d) :
    (terminalStage7B3_dualIntermediateIndexEquiv n d hd s).1 = s.1 := rfl

#check terminalStage7B3_dualIntermediateIndexEquiv
#check terminalStage7B3_dualIntermediateCochainsEquiv
#print axioms terminalStage7B3_dualIntermediateCochainsEquiv

/-!
### Exact outstanding obligations for a kernel-checked B3 conclusion

To apply `terminalStage7B3_acyclicKernel_liftsCocycle` and
`terminalStage7B3_acyclicKernel_cohomologous_iff` to the actual collapse
sequence, the following facts must still be formalized (they are NOT
asserted as Lean assumptions or axioms here):

1. `intermediateCoboundary` squares to zero on **every** `CutComplex n`.
2. The restriction already defined in section AH commutes with that
   coboundary, using the downward-closed face condition.
3. The restriction kernel is exactly the two deleted simplex generators
   in the consecutive cardinality degrees. Their genuine differential
   is multiplication by the incidence unit, and the kernel vanishes
   in every other degree.
4. The resulting isomorphism on actual cohomology groups must be
   iterated along `fifthStage_dual_to_graph_chain` and identified at
   the two endpoints with the B1 dual complex and the graph complex.
5. Finally the actual `ChainComplex.homology` objects, not only their
   predicates of exactness, must be compared to obtain the
   categorical isomorphism `DualCohomologyComputation.topIso`.

These are theorem-level obligations. Successful compilation of the
current module does not itself construct the unconditional inhabitant
of `terminalStage7B3_DualCohomologyComputation`.
-/


/-!
## AL. Concrete signed-incidence facts for retained simplices

The earlier abstract cancellation results become applicable only after
checking the actual incidence coefficients for the two deleted faces.
The lemmas in this section are about the concrete `CutComplex` face
predicate; none of them assume the desired cohomology comparison.
-/

/-- Restriction onto the faces surviving an elementary collapse is
surjective in every cardinality degree, with the actual zero-extension
as an explicit right inverse. -/
theorem terminalStage7B3_collapseRestriction_surjective
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ) :
    Function.Surjective (terminalStage7B3_collapseRestriction
      n K σ τ hp k) := by
  intro w
  refine ⟨terminalStage7B3_collapseZeroExtension n K σ τ hp k w, ?_⟩
  exact terminalStage7B3_collapseRestriction_extension n K σ τ hp k w

/-- A retained simplex cannot contain the deleted free face as a subset.
This is the exact *free-face* property needed when checking naturality
of the simplicial coboundary. -/
theorem terminalStage7B3_retained_not_contains_freeFace
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (s : Finset (Vertex n))
    (hs : (collapsedComplex n K σ τ hp).IsFace
      (s : Set (Vertex n))) :
    ¬ σ ⊆ s := by
  intro hsub
  have hsK : K.IsFace (s : Set (Vertex n)) :=
    ((terminalStage7B3_collapsed_face_iff n K σ τ s hp).mp hs).1
  rcases terminalStage7B3_freeFace_cofaces_exact
      n K σ τ s hp hsK hsub with hσ | hτ
  · exact ((terminalStage7B3_collapsed_face_iff
      n K σ τ s hp).mp hs).2.1 hσ
  · exact ((terminalStage7B3_collapsed_face_iff
      n K σ τ s hp).mp hs).2.2 hτ

/-- In particular no retained simplex contains the deleted coface. -/
theorem terminalStage7B3_retained_not_contains_coface
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (s : Finset (Vertex n))
    (hs : (collapsedComplex n K σ τ hp).IsFace
      (s : Set (Vertex n))) :
    ¬ τ ⊆ s := by
  intro hsub
  exact terminalStage7B3_retained_not_contains_freeFace
    n K σ τ hp s hs (hp.2.2.2.1.subset.trans hsub)

/-- Every facet of a retained simplex also survives.  This is the
simplicial closure condition used to compare the signed differentials. -/
theorem terminalStage7B3_retained_erase_is_face
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (s : Finset (Vertex n))
    (hs : (collapsedComplex n K σ τ hp).IsFace
      (s : Set (Vertex n))) (v : Vertex n) :
    (collapsedComplex n K σ τ hp).IsFace
      ((s.erase v : Finset (Vertex n)) : Set (Vertex n)) := by
  apply (collapsedComplex n K σ τ hp).downward_closed
    (s : Set (Vertex n)) (s.erase v : Set (Vertex n))
  · intro x hx
    exact Finset.erase_subset v s hx
  · exact hs

/-- The signed incidence coefficient is zero whenever the lower face
is not a subset of the upper face. This works for any intermediate
complex and all integer degrees. -/
theorem terminalStage7B3_incidence_zero_of_not_subset
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (t : terminalStage7B3_intermediateFaceIndex n K (k + 1))
    (hns : ¬ s.1 ⊆ t.1) :
    terminalStage7B3_intermediateIncidenceCoeff n K k s t = 0 := by
  classical
  unfold terminalStage7B3_intermediateIncidenceCoeff
  apply Finset.sum_eq_zero
  intro v hv
  have hne : t.1.erase v ≠ s.1 := by
    intro h
    apply hns
    rw [← h]
    exact Finset.erase_subset v t.1
  simp only [ite_eq_right hne]

/-- The actual coefficient on two retained faces is unchanged by an
(orientation-preserving) elementary collapse. No quotienting, and no
mod-two identification, is used here. -/
theorem terminalStage7B3_retained_incidence_eq
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n
      (collapsedComplex n K σ τ hp) k)
    (t : terminalStage7B3_intermediateFaceIndex n
      (collapsedComplex n K σ τ hp) (k + 1)) :
    terminalStage7B3_intermediateIncidenceCoeff n K k
        (terminalStage7B3_retainedFaceInOriginal n K σ τ hp k s)
        (terminalStage7B3_retainedFaceInOriginal n K σ τ hp (k + 1) t) =
      terminalStage7B3_intermediateIncidenceCoeff n
        (collapsedComplex n K σ τ hp) k s t := by
  rfl

/-- For any old face deleted by the collapse, its signed incidence
coefficient at every retained coface is zero. This is the essential
basis-level obstruction that would otherwise prevent cochain
restriction from commuting with the differential. -/
theorem terminalStage7B3_deleted_to_retained_incidence_zero
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (t : terminalStage7B3_intermediateFaceIndex n
      (collapsedComplex n K σ τ hp) (k + 1))
    (hs : ¬ (collapsedComplex n K σ τ hp).IsFace
      (s.1 : Set (Vertex n))) :
    terminalStage7B3_intermediateIncidenceCoeff n K k s
      (terminalStage7B3_retainedFaceInOriginal n K σ τ hp (k + 1) t) = 0 := by
  have hcase := (terminalStage7B3_collapse_face_partition
    n K σ τ s.1 hp).mp s.property.2
  have hremoved : s.1 = σ ∨ s.1 = τ := by
    rcases hcase with hkeep | hσ | hτ
    · exact False.elim (hs hkeep)
    · exact Or.inl hσ
    · exact Or.inr hτ
  apply terminalStage7B3_incidence_zero_of_not_subset
  intro hsub
  rcases hremoved with hσ | hτ
  · exact (terminalStage7B3_retained_not_contains_freeFace
      n K σ τ hp t.1 t.property.2) (hσ ▸ hsub)
  · exact (terminalStage7B3_retained_not_contains_coface
      n K σ τ hp t.1 t.property.2) (hτ ▸ hsub)

/-- The deleted pair contributes nothing to the signed differential
as observed on the surviving basis. This lemma packages the two cases
without constructing any artificial chain map. -/
theorem terminalStage7B3_deleted_generator_has_no_retained_cofaces
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (hdel : s.1 = σ ∨ s.1 = τ)
    (t : terminalStage7B3_intermediateFaceIndex n
      (collapsedComplex n K σ τ hp) (k + 1)) :
    terminalStage7B3_intermediateIncidenceCoeff n K k s
      (terminalStage7B3_retainedFaceInOriginal n K σ τ hp (k + 1) t) = 0 := by
  apply terminalStage7B3_deleted_to_retained_incidence_zero n K σ τ hp k s t
  intro hs
  have hne := (terminalStage7B3_collapsed_face_iff
    n K σ τ s.1 hp).mp hs
  rcases hdel with hσ | hτ
  · exact hne.2.1 hσ
  · exact hne.2.2 hτ

#check terminalStage7B3_collapseRestriction_surjective
#check terminalStage7B3_retained_not_contains_freeFace
#check terminalStage7B3_retained_not_contains_coface
#check terminalStage7B3_retained_erase_is_face
#check terminalStage7B3_incidence_zero_of_not_subset
#check terminalStage7B3_retained_incidence_eq
#check terminalStage7B3_deleted_to_retained_incidence_zero
#print axioms terminalStage7B3_deleted_to_retained_incidence_zero


/-! ## AM. Coefficients of the genuine integral intermediate differential -/

/-- A coface-generator coefficient is literally the signed incidence
coefficient, even in the empty-face/augmentation degree. -/
theorem terminalStage7B3_intermediateCofaceGenerator_coeff
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (t : terminalStage7B3_intermediateFaceIndex n K (k + 1)) :
    (terminalStage7B3_intermediateCofaceGenerator n K k s) t =
      terminalStage7B3_intermediateIncidenceCoeff n K k s t := by
  classical
  unfold terminalStage7B3_intermediateCofaceGenerator
  rw [Finset.sum_apply' t]
  rw [Finset.sum_eq_single t]
  · simp
  · intro u hu hut
    simp [hut]
  · simp

/-- The full integral cochain differential has the expected finite
matrix multiplication formula. Its matrix entries are not artificially
redefined at the collapse steps. -/
theorem terminalStage7B3_intermediateCoboundary_coeff
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (c : terminalStage7B3_intermediateCochains n K k)
    (t : terminalStage7B3_intermediateFaceIndex n K (k + 1)) :
    (terminalStage7B3_intermediateCoboundary n K k c) t =
      ∑ s ∈ c.support,
        c s * terminalStage7B3_intermediateIncidenceCoeff n K k s t := by
  classical
  simp [terminalStage7B3_intermediateCoboundary, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply, terminalStage7B3_intermediateCofaceGenerator_coeff]


/-- Matrix-level naturality of signed coboundary under a genuine
simplicial collapse. The deleted face columns have zero coefficient on
all retained cofaces; the other columns have unchanged coefficients.
This is the non-conditional combinatorial part of cochain naturality. -/
theorem terminalStage7B3_collapse_incidence_matrix_compat
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (t : terminalStage7B3_intermediateFaceIndex n
      (collapsedComplex n K σ τ hp) (k + 1)) :
    terminalStage7B3_intermediateIncidenceCoeff n K k s
        (terminalStage7B3_retainedFaceInOriginal n K σ τ hp (k + 1) t) =
      (letI : Decidable ((collapsedComplex n K σ τ hp).IsFace
          (s.1 : Set (Vertex n))) := Classical.propDecidable _
       if hkeep : (collapsedComplex n K σ τ hp).IsFace
          (s.1 : Set (Vertex n)) then
        terminalStage7B3_intermediateIncidenceCoeff n
          (collapsedComplex n K σ τ hp) k
          (⟨s.1, s.property.1, hkeep⟩ :
            terminalStage7B3_intermediateFaceIndex n
              (collapsedComplex n K σ τ hp) k) t
      else 0) := by
  classical
  split_ifs with hkeep
  · rfl
  · exact terminalStage7B3_deleted_to_retained_incidence_zero
      n K σ τ hp k s t hkeep

#check terminalStage7B3_collapse_incidence_matrix_compat
#print axioms terminalStage7B3_collapse_incidence_matrix_compat

#check terminalStage7B3_intermediateCofaceGenerator_coeff
#check terminalStage7B3_intermediateCoboundary_coeff
#print axioms terminalStage7B3_intermediateCoboundary_coeff

/-!
## AN. Restriction and the actual signed differential

The first genuinely new fact needed to turn the combinatorial collapse
certificate into a cohomological calculation is that degreewise restriction
commutes with the *concrete signed* intermediate differential.

Unlike a zero extension, restriction is a cochain map: every coface of a
removed simplex is removed, while incidences between surviving simplices
are unchanged.  We first calculate every coefficient of this map on a
basis element and then extend linearly.
-/

/-- Evaluate the restriction of a single original basis simplex at a
particular retained simplex.  This is a literal coordinate formula. -/
theorem terminalStage7B3_collapseRestriction_single_apply
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (a : ℤ)
    (t : terminalStage7B3_intermediateFaceIndex n
      (collapsedComplex n K σ τ hp) k) :
    (terminalStage7B3_collapseRestriction n K σ τ hp k
      (Finsupp.single s a)) t =
      @ite ℤ
        (s = terminalStage7B3_retainedFaceInOriginal n K σ τ hp k t)
        (Classical.propDecidable
          (s = terminalStage7B3_retainedFaceInOriginal n K σ τ hp k t))
        a 0 := by
  classical
  unfold terminalStage7B3_collapseRestriction
  rw [Finsupp.linearCombination_single]
  by_cases hkeep : (collapsedComplex n K σ τ hp).IsFace
      (s.1 : Set (Vertex n))
  · rw [dite_eq_left hkeep]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    let u : terminalStage7B3_intermediateFaceIndex n
        (collapsedComplex n K σ τ hp) k :=
      ⟨s.1, s.property.1, hkeep⟩
    -- Both equivalences are equalities of underlying finite subsets.
    -- Explicitly type the `congrArg` functions: the two indices belong
    -- to different subtype families, so `congrArg Subtype.val` alone
    -- can infer the wrong family from the expected equality.
    have hiff : u = t ↔
        s = terminalStage7B3_retainedFaceInOriginal n K σ τ hp k t := by
      constructor
      · intro h
        have hv : s.1 = t.1 := by
          exact congrArg
            (fun x : terminalStage7B3_intermediateFaceIndex n
              (collapsedComplex n K σ τ hp) k => x.1) h
        apply Subtype.ext
        change s.1 = t.1
        exact hv
      · intro h
        have hv : s.1 = t.1 := by
          have hv' := congrArg
            (fun x : terminalStage7B3_intermediateFaceIndex n K k => x.1) h
          change s.1 = t.1 at hv'
          exact hv'
        apply Subtype.ext
        change s.1 = t.1
        exact hv
    change a * (Finsupp.single u (1 : ℤ)) t =
      if s = terminalStage7B3_retainedFaceInOriginal n K σ τ hp k t
      then a else 0
    by_cases ht : u = t
    · have hs : s =
          terminalStage7B3_retainedFaceInOriginal n K σ τ hp k t :=
        hiff.mp ht
      rw [ite_eq_left hs, ← ht]
      simp
    · have hs : s ≠
          terminalStage7B3_retainedFaceInOriginal n K σ τ hp k t := by
        intro hs
        exact ht (hiff.mpr hs)
      rw [ite_eq_right hs]
      have hzero : (Finsupp.single u (1 : ℤ)) t = 0 := by
        simp [ht]
      rw [hzero]
      simp
  · have heq : s ≠
        terminalStage7B3_retainedFaceInOriginal n K σ τ hp k t := by
      intro h
      apply hkeep
      have hval : s.1 = t.1 := by
        have hv := congrArg
          (fun x : terminalStage7B3_intermediateFaceIndex n K k => x.1) h
        change s.1 = t.1 at hv
        exact hv
      rw [hval]
      exact t.property.2
    rw [dite_eq_right hkeep]
    simp [heq]

/-- Restriction simply reads the coefficient of the corresponding old
simplex; no other old basis coordinate contributes. -/
theorem terminalStage7B3_collapseRestriction_coeff
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (w : terminalStage7B3_intermediateCochains n K k)
    (t : terminalStage7B3_intermediateFaceIndex n
      (collapsedComplex n K σ τ hp) k) :
    (terminalStage7B3_collapseRestriction n K σ τ hp k w) t =
      w (terminalStage7B3_retainedFaceInOriginal n K σ τ hp k t) := by
  classical
  have hmaps :
      (Finsupp.lapply t).comp
          (terminalStage7B3_collapseRestriction n K σ τ hp k) =
        Finsupp.lapply
          (terminalStage7B3_retainedFaceInOriginal n K σ τ hp k t) := by
    apply Finsupp.lhom_ext
    intro s a
    change (terminalStage7B3_collapseRestriction n K σ τ hp k
        (Finsupp.single s a)) t =
      (Finsupp.single s a)
        (terminalStage7B3_retainedFaceInOriginal n K σ τ hp k t)
    rw [terminalStage7B3_collapseRestriction_single_apply]
    by_cases hs : s =
        terminalStage7B3_retainedFaceInOriginal n K σ τ hp k t
    · simp [hs]
    · simp [hs]
  have hw := congrArg
    (fun L : terminalStage7B3_intermediateCochains n K k →ₗ[ℤ] ℤ => L w)
    hmaps
  simpa only [LinearMap.comp_apply, Finsupp.lapply_apply] using hw

/-- A basis vector is sent by the intermediate coboundary to the
corresponding incidence matrix column, with an arbitrary integer scale. -/
theorem terminalStage7B3_intermediateCoboundary_single_coeff
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k) (a : ℤ)
    (t : terminalStage7B3_intermediateFaceIndex n K (k + 1)) :
    (terminalStage7B3_intermediateCoboundary n K k
      (Finsupp.single s a)) t =
      a * terminalStage7B3_intermediateIncidenceCoeff n K k s t := by
  rw [terminalStage7B3_intermediateCoboundary_single]
  rw [Finsupp.smul_apply, smul_eq_mul]
  rw [terminalStage7B3_intermediateCofaceGenerator_coeff]

/-- When the old basis simplex survives, its restriction is the identical
basis vector of the collapsed complex, with the same integer weight. -/
theorem terminalStage7B3_collapseRestriction_single_kept
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (a : ℤ)
    (hs : (collapsedComplex n K σ τ hp).IsFace
      (s.1 : Set (Vertex n))) :
    terminalStage7B3_collapseRestriction n K σ τ hp k
      (Finsupp.single s a) =
        Finsupp.single
          (⟨s.1, s.property.1, hs⟩ :
            terminalStage7B3_intermediateFaceIndex n
              (collapsedComplex n K σ τ hp) k) a := by
  classical
  unfold terminalStage7B3_collapseRestriction
  rw [Finsupp.linearCombination_single]
  rw [dite_eq_left hs]
  exact Finsupp.smul_single_one _ a

/-- When the old basis simplex is one of the deleted pair, its
restriction is identically zero, including in the augmentation degree. -/
theorem terminalStage7B3_collapseRestriction_single_not_kept
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (a : ℤ)
    (hs : ¬ (collapsedComplex n K σ τ hp).IsFace
      (s.1 : Set (Vertex n))) :
    terminalStage7B3_collapseRestriction n K σ τ hp k
      (Finsupp.single s a) = 0 := by
  classical
  simp [terminalStage7B3_collapseRestriction,
    Finsupp.linearCombination_single, hs]

/-- **Actual cochain naturality under an elementary collapse.**
The restriction is a morphism of the genuine integer cochain complexes
in every cardinality degree, not merely a degreewise linear split.
All signs are inherited from the original incidence coefficients. -/
theorem terminalStage7B3_collapseRestriction_commutes
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ) :
    (terminalStage7B3_collapseRestriction n K σ τ hp (k + 1)).comp
        (terminalStage7B3_intermediateCoboundary n K k) =
      (terminalStage7B3_intermediateCoboundary n
        (collapsedComplex n K σ τ hp) k).comp
        (terminalStage7B3_collapseRestriction n K σ τ hp k) := by
  classical
  apply Finsupp.lhom_ext
  intro s a
  apply Finsupp.ext
  intro t
  change (terminalStage7B3_collapseRestriction n K σ τ hp (k + 1)
      (terminalStage7B3_intermediateCoboundary n K k
        (Finsupp.single s a))) t =
    (terminalStage7B3_intermediateCoboundary n
      (collapsedComplex n K σ τ hp) k
      (terminalStage7B3_collapseRestriction n K σ τ hp k
        (Finsupp.single s a))) t
  rw [terminalStage7B3_collapseRestriction_coeff]
  rw [terminalStage7B3_intermediateCoboundary_single_coeff]
  by_cases hs : (collapsedComplex n K σ τ hp).IsFace
      (s.1 : Set (Vertex n))
  · rw [terminalStage7B3_collapseRestriction_single_kept
      n K σ τ hp k s a hs]
    change a * terminalStage7B3_intermediateIncidenceCoeff n K k s
        (terminalStage7B3_retainedFaceInOriginal n K σ τ hp (k + 1) t) =
      (terminalStage7B3_intermediateCoboundary n
        (collapsedComplex n K σ τ hp) k
        (Finsupp.single
          (⟨s.1, s.property.1, hs⟩ :
            terminalStage7B3_intermediateFaceIndex n
              (collapsedComplex n K σ τ hp) k) a)) t
    rw [terminalStage7B3_intermediateCoboundary_single_coeff
      n (collapsedComplex n K σ τ hp) k
      (⟨s.1, s.property.1, hs⟩ :
        terminalStage7B3_intermediateFaceIndex n
          (collapsedComplex n K σ τ hp) k) a t]
    rw [terminalStage7B3_collapse_incidence_matrix_compat
      n K σ τ hp k s t]
    simp [hs]
  · rw [terminalStage7B3_collapseRestriction_single_not_kept
      n K σ τ hp k s a hs]
    simp only [map_zero, Finsupp.zero_apply]
    rw [terminalStage7B3_deleted_to_retained_incidence_zero
      n K σ τ hp k s t hs]
    simp

/-!
## AO. The kernel really contains no retained coordinates

We now identify the *support* of the kernel of each degreewise
restriction.  This is the precise prerequisite for showing that the
kernel is the two-term unit complex carried by the free simplex and
its unique coface.
-/

/-- If restriction of a cochain is zero, its coefficient at every
retained face must be zero. -/
theorem terminalStage7B3_collapseRestriction_kernel_kept_zero
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (w : terminalStage7B3_intermediateCochains n K k)
    (hw : terminalStage7B3_collapseRestriction n K σ τ hp k w = 0)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (hs : (collapsedComplex n K σ τ hp).IsFace
      (s.1 : Set (Vertex n))) :
    w s = 0 := by
  let t : terminalStage7B3_intermediateFaceIndex n
      (collapsedComplex n K σ τ hp) k :=
        ⟨s.1, s.property.1, hs⟩
  have hh := congrArg
    (fun z : terminalStage7B3_intermediateCochains n
      (collapsedComplex n K σ τ hp) k => z t) hw
  rw [terminalStage7B3_collapseRestriction_coeff] at hh
  change w s = 0 at hh
  exact hh

/-- Every nonzero coefficient in the kernel is carried by one of the
two faces actually deleted in the elementary collapse. -/
theorem terminalStage7B3_collapseRestriction_kernel_support
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (w : terminalStage7B3_intermediateCochains n K k)
    (hw : terminalStage7B3_collapseRestriction n K σ τ hp k w = 0)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (hs : w s ≠ 0) :
    s.1 = σ ∨ s.1 = τ := by
  by_cases hkeep : (collapsedComplex n K σ τ hp).IsFace
      (s.1 : Set (Vertex n))
  · exact False.elim
      (hs (terminalStage7B3_collapseRestriction_kernel_kept_zero
        n K σ τ hp k w hw s hkeep))
  · rcases (terminalStage7B3_collapse_face_partition
      n K σ τ s.1 hp).mp s.property.2 with hh | hh | hh
    · exact False.elim (hkeep hh)
    · exact Or.inl hh
    · exact Or.inr hh

/-- Outside the two adjacent deleted cardinalities, restriction is an
isomorphism already on cochain groups: its kernel is literally zero. -/
theorem terminalStage7B3_collapseRestriction_kernel_zero_outside
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (hkσ : k ≠ σ.card) (hkτ : k ≠ τ.card)
    (w : terminalStage7B3_intermediateCochains n K k)
    (hw : terminalStage7B3_collapseRestriction n K σ τ hp k w = 0) :
    w = 0 := by
  apply Finsupp.ext
  intro s
  by_cases hs : w s = 0
  · exact hs
  · rcases terminalStage7B3_collapseRestriction_kernel_support
      n K σ τ hp k w hw s hs with hσ | hτ
    · have hc := s.property.1
      rw [hσ] at hc
      exact False.elim (hkσ hc.symm)
    · have hc := s.property.1
      rw [hτ] at hc
      exact False.elim (hkτ hc.symm)

#check terminalStage7B3_collapseRestriction_commutes
#check terminalStage7B3_collapseRestriction_kernel_zero_outside
#print axioms terminalStage7B3_collapseRestriction_commutes
#print axioms terminalStage7B3_collapseRestriction_kernel_zero_outside

/-!
## AP. The actual two-term unimodular kernel of a free-face collapse

These assertions are about the original signed incidence operator, with
no formal replacement differential.  The two removed coordinates occur
in consecutive cardinalities and the unique matrix entry between them
is a unit in `ℤ`.
-/

/-- The free face is a basis element of the old cochain group. -/
noncomputable def terminalStage7B3_collapseSigmaIndex
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) :
    terminalStage7B3_intermediateFaceIndex n K σ.card :=
  ⟨σ, rfl, hp.1⟩

/-- The unique coface is a basis element one cardinality higher. -/
noncomputable def terminalStage7B3_collapseTauIndex
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) :
    terminalStage7B3_intermediateFaceIndex n K (σ.card + 1) :=
  ⟨τ, hp.2.2.2.2.1, hp.2.1⟩

/-- Deleting the newly inserted vertex is the **only** deletion that
returns the original free face. -/
theorem terminalStage7B3_collapse_unique_deletion
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (_hp : IsElementaryCollapsePair n K σ τ)
    (v : Vertex n) (hv : τ = insert v σ) (hnot : v ∉ σ)
    (w : Vertex n) (hw : w ∈ τ) :
    τ.erase w = σ ↔ w = v := by
  constructor
  · intro heq
    by_contra hne
    have hvτ : v ∈ τ := by rw [hv]; simp
    have hvErase : v ∈ τ.erase w :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, hvτ⟩
    rw [heq] at hvErase
    exact hnot hvErase
  · intro heq
    subst w
    rw [hv]
    exact Finset.erase_insert hnot

/-- The actual signed matrix coefficient at the deleted pair is a
single incidence sign; the sum contains exactly one nonzero summand. -/
theorem terminalStage7B3_collapse_pivot_incidence
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (v : Vertex n) (hv : τ = insert v σ) (hnot : v ∉ σ) :
    terminalStage7B3_intermediateIncidenceCoeff n K σ.card
       (terminalStage7B3_collapseSigmaIndex n K σ τ hp)
       (terminalStage7B3_collapseTauIndex n K σ τ hp) =
      terminalStage7IncidenceSign n τ v := by
  classical
  unfold terminalStage7B3_intermediateIncidenceCoeff
  change (∑ w ∈ τ,
    if τ.erase w = σ then terminalStage7IncidenceSign n τ w else 0) =
      terminalStage7IncidenceSign n τ v
  rw [Finset.sum_eq_single v]
  · have hvErase : τ.erase v = σ :=
      (terminalStage7B3_collapse_unique_deletion n K σ τ hp
        v hv hnot v (by rw [hv]; simp)).2 rfl
    simp [hvErase]
  · intro w hw hne
    have hnErase : τ.erase w ≠ σ := by
      intro heq
      exact hne ((terminalStage7B3_collapse_unique_deletion
        n K σ τ hp v hv hnot w hw).1 heq)
    simp [hnErase]
  · intro hvnotin
    exfalso
    apply hvnotin
    rw [hv]
    simp

/-- An unremoved coface cannot contain the deleted free face; hence
all other entries of the free-face coboundary column are zero. -/
theorem terminalStage7B3_collapse_sigma_other_coface_zero
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (t : terminalStage7B3_intermediateFaceIndex n K (σ.card + 1))
    (ht : t ≠ terminalStage7B3_collapseTauIndex n K σ τ hp) :
    terminalStage7B3_intermediateIncidenceCoeff n K σ.card
      (terminalStage7B3_collapseSigmaIndex n K σ τ hp) t = 0 := by
  apply terminalStage7B3_incidence_zero_of_not_subset
  intro hsub
  rcases terminalStage7B3_freeFace_cofaces_exact
      n K σ τ t.1 hp t.property.2 hsub with hσ | hτ
  · have hc := t.property.1
    rw [hσ] at hc
    omega
  · apply ht
    apply Subtype.ext
    exact hτ

/-- The coboundary of the deleted coface is zero, because the coface
is maximal among ALL faces of the original complex. -/
theorem terminalStage7B3_collapse_tau_coboundary_zero
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) :
    terminalStage7B3_intermediateCoboundary n K (σ.card + 1)
      (Finsupp.single
        (terminalStage7B3_collapseTauIndex n K σ τ hp) (1 : ℤ)) = 0 := by
  classical
  apply Finsupp.ext
  intro t
  rw [terminalStage7B3_intermediateCoboundary_single_coeff]
  have hns : ¬ τ ⊆ t.1 := by
    intro hsub
    have hsub' : (τ : Set (Vertex n)) ⊆ (t.1 : Set (Vertex n)) := by
      intro x hx
      exact hsub hx
    have heq := elementaryCollapsePair_coface_maximal
      n K σ τ hp (t.1 : Set (Vertex n)) t.property.2 hsub'
    have hval : t.1 = τ := Finset.coe_inj.mp heq
    have hc := t.property.1
    have hτcard := hp.2.2.2.2.1
    rw [hval] at hc
    omega
  have hh := terminalStage7B3_incidence_zero_of_not_subset n K
    (σ.card + 1) (terminalStage7B3_collapseTauIndex n K σ τ hp)
    t hns
  simp [hh]

/-- The complete free-face column is the deleted coface generator,
multiplied by a unit integer sign.  There is no contribution on any
other face, so the kernel really is a two-term acyclic complex. -/
theorem terminalStage7B3_collapse_sigma_coboundary_pivot
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) :
    ∃ ε : ℤ, ε * ε = 1 ∧
      terminalStage7B3_intermediateCoboundary n K σ.card
        (Finsupp.single
          (terminalStage7B3_collapseSigmaIndex n K σ τ hp) (1 : ℤ)) =
        Finsupp.single
          (terminalStage7B3_collapseTauIndex n K σ τ hp) ε := by
  classical
  obtain ⟨v, _hvτ, hvnot, hv, _⟩ :=
    terminalStage7B3_collapse_pair_has_integral_unit n K σ τ hp
  refine ⟨terminalStage7IncidenceSign n τ v,
    terminalStage7B3_incidence_sign_square n τ v, ?_⟩
  apply Finsupp.ext
  intro t
  rw [terminalStage7B3_intermediateCoboundary_single_coeff]
  by_cases ht : t = terminalStage7B3_collapseTauIndex n K σ τ hp
  · subst t
    rw [terminalStage7B3_collapse_pivot_incidence n K σ τ hp v hv hvnot]
    simp
  · have hz := terminalStage7B3_collapse_sigma_other_coface_zero
        n K σ τ hp t ht
    simp [hz, ht]

#check terminalStage7B3_collapse_sigma_coboundary_pivot
#check terminalStage7B3_collapse_tau_coboundary_zero
#print axioms terminalStage7B3_collapse_sigma_coboundary_pivot

/-!
## AQ. Exactness of the actual two-coordinate kernel

An elementary collapse has precisely one deleted coordinate in each of
two consecutive cardinalities.  The following statements identify their
entire kernels, not just the number of generators.  Together with the
signed unit-pivot theorem above, they establish acyclicity on the
literal integer cochain modules of `K` and `collapsedComplex`.
-/

/-- In the free-face degree, an element killed by restriction is
supported exactly on the free face. -/
theorem terminalStage7B3_collapse_kernel_sigma_single
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (w : terminalStage7B3_intermediateCochains n K σ.card)
    (hw : terminalStage7B3_collapseRestriction n K σ τ hp σ.card w = 0) :
    w = Finsupp.single
      (terminalStage7B3_collapseSigmaIndex n K σ τ hp)
      (w (terminalStage7B3_collapseSigmaIndex n K σ τ hp)) := by
  classical
  apply Finsupp.ext
  intro s
  by_cases hs : s = terminalStage7B3_collapseSigmaIndex n K σ τ hp
  · subst s
    simp
  · have hz : w s = 0 := by
      by_contra hnz
      rcases terminalStage7B3_collapseRestriction_kernel_support
        n K σ τ hp σ.card w hw s hnz with heq | heq
      · apply hs
        apply Subtype.ext
        exact heq
      · have hc := s.property.1
        have hsize := hp.2.2.2.2.1
        rw [heq] at hc
        omega
    simp [hs, hz]

/-- In the deleted-coface degree, an element killed by restriction is
supported exactly on that coface. -/
theorem terminalStage7B3_collapse_kernel_tau_single
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (w : terminalStage7B3_intermediateCochains n K (σ.card + 1))
    (hw : terminalStage7B3_collapseRestriction n K σ τ hp
      (σ.card + 1) w = 0) :
    w = Finsupp.single
      (terminalStage7B3_collapseTauIndex n K σ τ hp)
      (w (terminalStage7B3_collapseTauIndex n K σ τ hp)) := by
  classical
  apply Finsupp.ext
  intro s
  by_cases hs : s = terminalStage7B3_collapseTauIndex n K σ τ hp
  · subst s
    simp
  · have hz : w s = 0 := by
      by_contra hnz
      rcases terminalStage7B3_collapseRestriction_kernel_support
        n K σ τ hp (σ.card + 1) w hw s hnz with heq | heq
      · have hc := s.property.1
        rw [heq] at hc
        omega
      · apply hs
        apply Subtype.ext
        exact heq
    simp [hs, hz]

/-- Every cochain in the deleted-coface kernel is an actual
coboundary of a cochain in the free-face kernel over `ℤ`. The inverse
coefficient uses only `ε² = 1`; no division is performed. -/
theorem terminalStage7B3_collapse_kernel_tau_exact
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (w : terminalStage7B3_intermediateCochains n K (σ.card + 1))
    (hw : terminalStage7B3_collapseRestriction n K σ τ hp
      (σ.card + 1) w = 0) :
    ∃ u : terminalStage7B3_intermediateCochains n K σ.card,
      terminalStage7B3_collapseRestriction n K σ τ hp σ.card u = 0 ∧
      terminalStage7B3_intermediateCoboundary n K σ.card u = w := by
  classical
  obtain ⟨ε, hunit, hpivot⟩ :=
    terminalStage7B3_collapse_sigma_coboundary_pivot n K σ τ hp
  let z : ℤ := w (terminalStage7B3_collapseTauIndex n K σ τ hp)
  let u : terminalStage7B3_intermediateCochains n K σ.card :=
    Finsupp.single (terminalStage7B3_collapseSigmaIndex n K σ τ hp)
      (ε * z)
  refine ⟨u, ?_, ?_⟩
  · exact terminalStage7B3_collapseRestriction_erases_pair
      n K σ τ hp σ.card
      (terminalStage7B3_collapseSigmaIndex n K σ τ hp) (ε * z)
      (Or.inl rfl)
  · have hwrep := terminalStage7B3_collapse_kernel_tau_single
      n K σ τ hp w hw
    have hs : ε * (ε * z) = z := by
      calc
        ε * (ε * z) = (ε * ε) * z := by ring
        _ = z := by rw [hunit]; ring
    calc
      terminalStage7B3_intermediateCoboundary n K σ.card u =
          (ε * z) •
            (terminalStage7B3_intermediateCoboundary n K σ.card
              (Finsupp.single
                (terminalStage7B3_collapseSigmaIndex n K σ τ hp)
                (1 : ℤ))) := by
                  dsimp [u]
                  rw [← Finsupp.smul_single_one
                    (terminalStage7B3_collapseSigmaIndex n K σ τ hp)
                    (ε * z), map_smul]
      _ = (ε * z) •
          Finsupp.single (terminalStage7B3_collapseTauIndex n K σ τ hp)
            ε := by rw [hpivot]
      _ = Finsupp.single
          (terminalStage7B3_collapseTauIndex n K σ τ hp) z := by
            rw [Finsupp.smul_single, smul_eq_mul]
            congr 1
            calc
              (ε * z) * ε = ε * (ε * z) := by ring
              _ = z := hs
      _ = w := by simpa only [z] using hwrep.symm

/-- There is no nonzero cocycle in the deleted-free-face kernel:
its differential has the nonzero unit-pivot coordinate at the
unique deleted coface. -/
theorem terminalStage7B3_collapse_kernel_sigma_noCycles
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (w : terminalStage7B3_intermediateCochains n K σ.card)
    (hw : terminalStage7B3_collapseRestriction n K σ τ hp σ.card w = 0)
    (hcycle : terminalStage7B3_intermediateCoboundary n K σ.card w = 0) :
    w = 0 := by
  classical
  obtain ⟨ε, hunit, hpivot⟩ :=
    terminalStage7B3_collapse_sigma_coboundary_pivot n K σ τ hp
  let z : ℤ := w (terminalStage7B3_collapseSigmaIndex n K σ τ hp)
  have hwrep := terminalStage7B3_collapse_kernel_sigma_single
    n K σ τ hp w hw
  have hδ :
      terminalStage7B3_intermediateCoboundary n K σ.card w =
        Finsupp.single (terminalStage7B3_collapseTauIndex n K σ τ hp)
          (z * ε) := by
    rw [hwrep]
    change terminalStage7B3_intermediateCoboundary n K σ.card
      (Finsupp.single (terminalStage7B3_collapseSigmaIndex n K σ τ hp) z) = _
    rw [← Finsupp.smul_single_one
      (terminalStage7B3_collapseSigmaIndex n K σ τ hp) z, map_smul,
      hpivot, Finsupp.smul_single, smul_eq_mul]
  have heq := congrArg
    (fun c : terminalStage7B3_intermediateCochains n K (σ.card + 1) =>
      c (terminalStage7B3_collapseTauIndex n K σ τ hp))
    (hδ.symm.trans hcycle)
  have hze : z * ε = 0 := by simpa using heq
  have hz : z = 0 := by
    calc
      z = z * (ε * ε) := by rw [hunit]; ring
      _ = (z * ε) * ε := by ring
      _ = 0 := by rw [hze]; ring
  calc
    w = Finsupp.single
        (terminalStage7B3_collapseSigmaIndex n K σ τ hp) z := by
          simpa only [z] using hwrep
    _ = 0 := by rw [hz]; simp

/-!
These local results are sufficient to show the kernel of restriction
is a two-term exact complex: its only possibly nonzero degrees are
`σ.card` and `σ.card+1`, and the connecting differential is a unit.
A completely unconditional B3 still requires packaging the intermediate
signed differentials as square-zero complexes and proving the resulting
induced homology isomorphisms along the concrete collapse chain.
-/

#check terminalStage7B3_collapse_kernel_sigma_single
#check terminalStage7B3_collapse_kernel_tau_single
#check terminalStage7B3_collapse_kernel_tau_exact
#check terminalStage7B3_collapse_kernel_sigma_noCycles
#print axioms terminalStage7B3_collapse_kernel_tau_exact

/-!
## AR. Kernel acyclicity in every nonnegative degree

The previous results are assembled into the exactness criterion required
by a long homology sequence. This is not a dimension argument: exactness
is witnessed by an explicit integer cochain in each degree.
-/

/-- The free-face kernel has no cycles even when its degree is passed
as an arbitrary natural number propositionally equal to `σ.card`. -/
theorem terminalStage7B3_collapse_kernel_sigma_noCycles_at_degree
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (k : ℕ) (hk : k = σ.card)
    (w : terminalStage7B3_intermediateCochains n K k)
    (hw : terminalStage7B3_collapseRestriction n K σ τ hp k w = 0)
    (hcycle : terminalStage7B3_intermediateCoboundary n K k w = 0) :
    w = 0 := by
  subst k
  exact terminalStage7B3_collapse_kernel_sigma_noCycles
    n K σ τ hp w hw hcycle

/-- **Acyclicity of the actual elementary-collapse kernel, in every
positive cardinality degree**.  There are three cases: the deleted
coface has an explicit preimage using the unit pivot; the deleted free
face has no nonzero cocycles; all other kernel groups vanish. -/
theorem terminalStage7B3_collapse_kernel_exact_positive
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (k : ℕ)
    (w : terminalStage7B3_intermediateCochains n K (k + 1))
    (hw : terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) w = 0)
    (hcycle : terminalStage7B3_intermediateCoboundary n K (k + 1) w = 0) :
    ∃ u : terminalStage7B3_intermediateCochains n K k,
      terminalStage7B3_collapseRestriction n K σ τ hp k u = 0 ∧
      terminalStage7B3_intermediateCoboundary n K k u = w := by
  by_cases ht : k + 1 = σ.card + 1
  · have hk : k = σ.card := by omega
    subst k
    exact terminalStage7B3_collapse_kernel_tau_exact n K σ τ hp w hw
  · by_cases hs : k + 1 = σ.card
    · have hzero := terminalStage7B3_collapse_kernel_sigma_noCycles_at_degree
        n K σ τ hp (k + 1) hs w hw hcycle
      refine ⟨0, ?_, ?_⟩
      · simp
      · rw [hzero]
        simp
    · have hτcard : τ.card = σ.card + 1 := hp.2.2.2.2.1
      have hnt : k + 1 ≠ τ.card := by
        intro heq
        exact ht (by omega)
      have hzero := terminalStage7B3_collapseRestriction_kernel_zero_outside
        n K σ τ hp (k + 1) hs hnt w hw
      refine ⟨0, ?_, ?_⟩
      · simp
      · rw [hzero]
        simp

/-- The augmentation-degree kernel vanishes: an elementary collapse
never deletes the empty simplex, because its free face is nonempty. -/
theorem terminalStage7B3_collapse_kernel_zero_at_empty
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (w : terminalStage7B3_intermediateCochains n K 0)
    (hw : terminalStage7B3_collapseRestriction n K σ τ hp 0 w = 0) :
    w = 0 := by
  have hpos : 0 < σ.card := Finset.card_pos.mpr hp.2.2.1
  have hσ : 0 ≠ σ.card := by omega
  have hτ : 0 ≠ τ.card := by
    have hcard := hp.2.2.2.2.1
    omega
  exact terminalStage7B3_collapseRestriction_kernel_zero_outside
    n K σ τ hp 0 hσ hτ w hw

#check terminalStage7B3_collapse_kernel_exact_positive
#check terminalStage7B3_collapse_kernel_zero_at_empty
#print axioms terminalStage7B3_collapse_kernel_exact_positive

/-!
## AS. The actual one-step cohomology comparison, reduced to square-zero

These results specialize the generic kernel-exactness lemmas to the
actual signed integral cochain maps of an elementary simplicial collapse.
The square-zero condition is **displayed as an explicit assumption** here;
it has not yet been established for arbitrary intermediate `CutComplex`s.
Consequently these theorems cannot, by themselves, establish B3.
-/

/-- The restriction identifies cohomology classes of actual integer
cocycles across one genuine elementary collapse, provided the old
intermediate signed coboundary squares to zero.  The cohomology classes
are described by genuine boundaries, rather than numerical ranks. -/
theorem terminalStage7B3_oneStep_cohomologous_iff_of_sq_zero
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (hsq : ∀ a : terminalStage7B3_intermediateCochains n K k,
      terminalStage7B3_intermediateCoboundary n K (k + 1)
        (terminalStage7B3_intermediateCoboundary n K k a) = 0)
    (x y : terminalStage7B3_intermediateCochains n K (k + 1))
    (hx : terminalStage7B3_intermediateCoboundary n K (k + 1) x = 0)
    (hy : terminalStage7B3_intermediateCoboundary n K (k + 1) y = 0) :
    (∃ a : terminalStage7B3_intermediateCochains n K k,
      terminalStage7B3_intermediateCoboundary n K k a = x - y) ↔
    (∃ a : terminalStage7B3_intermediateCochains n
      (collapsedComplex n K σ τ hp) k,
      terminalStage7B3_intermediateCoboundary n
        (collapsedComplex n K σ τ hp) k a =
        terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) x -
        terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) y) := by
  apply terminalStage7B3_acyclicKernel_cohomologous_iff
    (terminalStage7B3_intermediateCoboundary n K k)
    (terminalStage7B3_intermediateCoboundary n K (k + 1))
    (terminalStage7B3_intermediateCoboundary n
      (collapsedComplex n K σ τ hp) k)
    (terminalStage7B3_collapseRestriction n K σ τ hp k)
    (terminalStage7B3_collapseRestriction n K σ τ hp (k + 1))
    hsq
  · intro a
    exact congrArg
      (fun f : terminalStage7B3_intermediateCochains n K k →ₗ[ℤ]
        terminalStage7B3_intermediateCochains n
          (collapsedComplex n K σ τ hp) (k + 1) => f a)
      (terminalStage7B3_collapseRestriction_commutes n K σ τ hp k)
  · exact terminalStage7B3_collapseRestriction_surjective n K σ τ hp k
  · intro b hb hrest
    obtain ⟨a, _ha, hda⟩ :=
      terminalStage7B3_collapse_kernel_exact_positive
        n K σ τ hp k b hrest hb
    exact ⟨a, hda⟩
  · exact hx
  · exact hy

/-- Every cocycle after a genuine elementary collapse lifts to an
actual integral cocycle before the collapse. Again, the square-zero
hypothesis is exposed rather than silently assumed. -/
theorem terminalStage7B3_oneStep_lifts_cocycle_of_sq_zero
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (hsq : ∀ b : terminalStage7B3_intermediateCochains n K (k + 1),
      terminalStage7B3_intermediateCoboundary n K (k + 2)
        (terminalStage7B3_intermediateCoboundary n K (k + 1) b) = 0)
    (y : terminalStage7B3_intermediateCochains n
      (collapsedComplex n K σ τ hp) (k + 1))
    (hy : terminalStage7B3_intermediateCoboundary n
      (collapsedComplex n K σ τ hp) (k + 1) y = 0) :
    ∃ x : terminalStage7B3_intermediateCochains n K (k + 1),
      terminalStage7B3_intermediateCoboundary n K (k + 1) x = 0 ∧
      terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) x = y := by
  apply terminalStage7B3_acyclicKernel_liftsCocycle
    (terminalStage7B3_intermediateCoboundary n K (k + 1))
    (terminalStage7B3_intermediateCoboundary n K (k + 2))
    (terminalStage7B3_intermediateCoboundary n
      (collapsedComplex n K σ τ hp) (k + 1))
    (terminalStage7B3_collapseRestriction n K σ τ hp (k + 1))
    (terminalStage7B3_collapseRestriction n K σ τ hp (k + 2))
    hsq
  · intro b
    exact congrArg
      (fun f : terminalStage7B3_intermediateCochains n K (k + 1) →ₗ[ℤ]
        terminalStage7B3_intermediateCochains n
          (collapsedComplex n K σ τ hp) (k + 2) => f b)
      (terminalStage7B3_collapseRestriction_commutes n K σ τ hp (k + 1))
  · exact terminalStage7B3_collapseRestriction_surjective n K σ τ hp (k + 1)
  · intro c hc hrest
    obtain ⟨a, ha, hda⟩ :=
      terminalStage7B3_collapse_kernel_exact_positive
        n K σ τ hp (k + 1) c hrest hc
    exact ⟨a, ha, hda⟩
  · exact hy

#check terminalStage7B3_oneStep_cohomologous_iff_of_sq_zero
#check terminalStage7B3_oneStep_lifts_cocycle_of_sq_zero

/-- Vanishing of one positive cohomology group propagates backwards over
one elementary collapse, assuming the required actual square-zero law.
This is a concrete application of the kernel cancellation proved above. -/
theorem terminalStage7B3_oneStep_exactness_backward_of_sq_zero
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (hsq : ∀ a : terminalStage7B3_intermediateCochains n K k,
      terminalStage7B3_intermediateCoboundary n K (k + 1)
        (terminalStage7B3_intermediateCoboundary n K k a) = 0)
    (hexact : ∀ y : terminalStage7B3_intermediateCochains n
        (collapsedComplex n K σ τ hp) (k + 1),
      terminalStage7B3_intermediateCoboundary n
        (collapsedComplex n K σ τ hp) (k + 1) y = 0 →
      ∃ b : terminalStage7B3_intermediateCochains n
        (collapsedComplex n K σ τ hp) k,
        terminalStage7B3_intermediateCoboundary n
          (collapsedComplex n K σ τ hp) k b = y)
    (x : terminalStage7B3_intermediateCochains n K (k + 1))
    (hx : terminalStage7B3_intermediateCoboundary n K (k + 1) x = 0) :
    ∃ a : terminalStage7B3_intermediateCochains n K k,
      terminalStage7B3_intermediateCoboundary n K k a = x := by
  have hres : terminalStage7B3_intermediateCoboundary n
      (collapsedComplex n K σ τ hp) (k + 1)
      (terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) x) = 0 := by
    have hh := congrArg
      (fun f : terminalStage7B3_intermediateCochains n K (k + 1) →ₗ[ℤ]
        terminalStage7B3_intermediateCochains n
          (collapsedComplex n K σ τ hp) (k + 2) => f x)
      (terminalStage7B3_collapseRestriction_commutes n K σ τ hp (k + 1))
    simpa only [LinearMap.comp_apply, hx, map_zero] using hh.symm
  obtain ⟨b, hb⟩ := hexact _ hres
  have hzero : terminalStage7B3_intermediateCoboundary n K (k + 1)
      (0 : terminalStage7B3_intermediateCochains n K (k + 1)) = 0 := by
    simp
  have hclasses := terminalStage7B3_oneStep_cohomologous_iff_of_sq_zero
      n K σ τ hp k hsq x 0 hx hzero
  have hright : ∃ b : terminalStage7B3_intermediateCochains n
      (collapsedComplex n K σ τ hp) k,
      terminalStage7B3_intermediateCoboundary n
        (collapsedComplex n K σ τ hp) k b =
        terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) x -
          terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) 0 := by
    refine ⟨b, ?_⟩
    simpa using hb
  obtain ⟨a, ha⟩ := hclasses.mpr hright
  refine ⟨a, ?_⟩
  simpa using ha

#check terminalStage7B3_oneStep_exactness_backward_of_sq_zero


/-!
## AT. The remaining square-zero and global exactness bridge

The preceding file proves a *specific* signed cochain restriction and the
acyclicity of its actual kernel at every elementary collapse.  We now
reduce the remaining square-zero obligation to the universal, already
proved double-deletion involution and carry exactness along the *whole*
certified collapse chain.

The missing input `hcoeff` below is deliberately an EXPLICIT hypothesis:
it is the coefficient-expansion identity connecting the new arbitrary
complex coboundary to the original signed double-deletion sum.  It has not
been proved above.  The resulting square-zero theorem is therefore not
being misrepresented as unconditional.  The original B3 theorem remains
open until `hcoeff` is discharged and the full homology comparisons have
been constructed.
-/

/-- Every deleted-vertex face of an actual intermediate simplex is
    again a face of that same `CutComplex`, including the empty face. -/
noncomputable def terminalStage7B3_intermediateFacet
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (t : terminalStage7B3_intermediateFaceIndex n K (k + 1))
    (v : Vertex n) (hv : v ∈ t.1) :
    terminalStage7B3_intermediateFaceIndex n K k := by
  classical
  refine ⟨t.1.erase v, ?_, ?_⟩
  · have hc := Finset.card_erase_add_one hv
    rw [t.property.1] at hc
    omega
  · apply K.downward_closed (t.1 : Set (Vertex n))
      ((t.1.erase v : Finset (Vertex n)) : Set (Vertex n)) ?_ t.property.2
    intro x hx
    exact Finset.mem_of_mem_erase hx

/-- Equality of two dependent intermediate face indices is just
    equality of their underlying finite subsets. -/
theorem terminalStage7B3_intermediateFacet_index_eq
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (t : terminalStage7B3_intermediateFaceIndex n K (k + 1))
    (v : Vertex n) (hv : v ∈ t.1)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (h : t.1.erase v = s.1) :
    terminalStage7B3_intermediateFacet n K k t v hv = s := by
  apply Subtype.ext
  exact h

/-- Incidence vanishes when the alleged smaller face is not contained
    in the alleged coface. This uses the actual signed coefficient. -/
theorem terminalStage7B3_intermediateIncidenceCoeff_zero_of_not_subset
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (t : terminalStage7B3_intermediateFaceIndex n K (k + 1))
    (hnot : ¬ s.1 ⊆ t.1) :
    terminalStage7B3_intermediateIncidenceCoeff n K k s t = 0 := by
  classical
  unfold terminalStage7B3_intermediateIncidenceCoeff
  apply Finset.sum_eq_zero
  intro v hv
  have hne : t.1.erase v ≠ s.1 := by
    intro heq
    apply hnot
    rw [← heq]
    exact Finset.erase_subset v t.1
  simp [hne]

/-- The finite signed cancellation used in every intermediate complex.
    This is unconditional and independent of the ambient complex. -/
theorem terminalStage7B3_doubleDeletion_vanishes_for_intermediate_faces
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (t : terminalStage7B3_intermediateFaceIndex n K (k + 2)) :
    (∑ uv ∈ t.1.product t.1,
      terminalStage7DoubleDeletionTerm n t.1 s.1 uv) = 0 := by
  exact terminalStage7_doubleDeletionSum_eq_zero n t.1 s.1

/-- Once the ACTUAL coefficient expansion of the iterated differential
    is proved, its square-zero identity follows for arbitrary integral
    cochains, not merely for a list of selected generators. -/
theorem terminalStage7B3_intermediate_sq_zero_of_coeff_expansion
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (hcoeff : ∀
      (s : terminalStage7B3_intermediateFaceIndex n K k)
      (t : terminalStage7B3_intermediateFaceIndex n K (k + 2)),
      (terminalStage7B3_intermediateCoboundary n K (k + 1)
        (terminalStage7B3_intermediateCoboundary n K k
          (Finsupp.single s (1 : ℤ)))) t =
        ∑ uv ∈ t.1.product t.1,
          terminalStage7DoubleDeletionTerm n t.1 s.1 uv) :
    (terminalStage7B3_intermediateCoboundary n K (k + 1)).comp
      (terminalStage7B3_intermediateCoboundary n K k) = 0 := by
  classical
  apply Finsupp.lhom_ext
  intro s a
  rw [← Finsupp.smul_single_one s a]
  simp only [LinearMap.comp_apply, map_smul]
  have hunit :
      terminalStage7B3_intermediateCoboundary n K (k + 1)
        (terminalStage7B3_intermediateCoboundary n K k
          (Finsupp.single s (1 : ℤ))) = 0 := by
    apply Finsupp.ext
    intro t
    rw [hcoeff s t]
    exact terminalStage7B3_doubleDeletion_vanishes_for_intermediate_faces
      n K k s t
  simp [hunit]

/-- A precise zero-homology predicate in a positive cardinality degree,
    for the ACTUAL intermediate signed cochain operator. -/
def terminalStage7B3_IntermediateExact
    (n : ℕ) (K : CutComplex n) (k : ℕ) : Prop :=
  ∀ x : terminalStage7B3_intermediateCochains n K (k + 1),
    terminalStage7B3_intermediateCoboundary n K (k + 1) x = 0 →
      ∃ a : terminalStage7B3_intermediateCochains n K k,
        terminalStage7B3_intermediateCoboundary n K k a = x

/-- The already proved one-step cancellation gives an implication
    between exactness predicates of the two ACTUAL simplicial complexes. -/
theorem terminalStage7B3_oneStep_intermediate_exactness_backward
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (hsq : ∀ a : terminalStage7B3_intermediateCochains n K k,
      terminalStage7B3_intermediateCoboundary n K (k + 1)
        (terminalStage7B3_intermediateCoboundary n K k a) = 0)
    (hafter : terminalStage7B3_IntermediateExact n
      (collapsedComplex n K σ τ hp) k) :
    terminalStage7B3_IntermediateExact n K k := by
  intro x hx
  exact terminalStage7B3_oneStep_exactness_backward_of_sq_zero
    n K σ τ hp k hsq hafter x hx

/-- Iterate the actual elementary-collapse cancellation over the
    certified Möbius chain. This theorem is not just a generic graph
    rank argument: it applies the concrete one-step result at every
    intermediate complex. The only missing square-zero premise remains
    explicitly visible. -/
theorem terminalStage7B3_global_exactness_of_square_zero
    (n : ℕ) (hn : n ≥ 4)
    (hsq : ∀ (K : CutComplex n) (k : ℕ)
       (a : terminalStage7B3_intermediateCochains n K k),
      terminalStage7B3_intermediateCoboundary n K (k + 1)
        (terminalStage7B3_intermediateCoboundary n K k a) = 0)
    (hterminal : ∀ k : ℕ,
       terminalStage7B3_IntermediateExact n
         (fourthSpokeAfter n hn Finset.univ) k) :
    ∀ k : ℕ,
      terminalStage7B3_IntermediateExact n (mobiusDualComplex n) k := by
  apply terminalStage7B3_collapseChain_backward_exactProperty n hn
    (fun K k => terminalStage7B3_IntermediateExact n K k)
  · intro K L hKL k hL
    rcases hKL with ⟨σ, τ, hp, hcollapse⟩
    subst L
    exact terminalStage7B3_oneStep_intermediate_exactness_backward
      n K σ τ hp k (hsq K k) hL
  · exact hterminal

#check terminalStage7B3_intermediateFacet
#check terminalStage7B3_intermediateIncidenceCoeff_zero_of_not_subset
#check terminalStage7B3_doubleDeletion_vanishes_for_intermediate_faces
#check terminalStage7B3_intermediate_sq_zero_of_coeff_expansion
#check terminalStage7B3_global_exactness_of_square_zero
#print axioms terminalStage7B3_doubleDeletion_vanishes_for_intermediate_faces

/-!
## AU. Historical obligations at this point of the source (see AV/AW below)

At this point of the earlier source, the following obligations remained.
The first two are addressed by the *candidate* code in AV/AW below;
those new declarations have NOT been checked by a Lean compiler.
* Establish the actual terminal cochain identification with the
  oriented graph differential (and the augmented degree).
* Upgrade the cochain-level class bijections to genuine
  `ChainComplex.homology` isomorphisms, using the same signed convention.
* Identify the initial intermediate cochain complex with the B1 signed
  dual complex in complementary cardinality degrees.
* Construct an UNCONDITIONAL inhabitant of
  `terminalStage7B3_DualCohomologyComputation n hn` and check its axioms.

The items below still remain to be formalized and compiled. The source
contains no new axioms or proof placeholders.
-/

/-!
## AV. Unconditional square-zero for the actual intermediate cochains

This section removes the previously exposed `hcoeff` premise. It first
expresses the genuine coface coboundary as a signed sum over facets, then
identifies its second iterate with the already proved integer-valued
ordered double-deletion sum. The source is still the original
`terminalStage7B3_intermediateCoboundary`, not an artificial replacement.
-/

/-- Evaluation of the actual signed coboundary as a sum over facets of
    the target simplex. The crucial downward-closure assumption is built
    into `terminalStage7B3_intermediateFacet`. -/
theorem terminalStage7B3_intermediateCoboundary_coeff_facets
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (c : terminalStage7B3_intermediateCochains n K k)
    (t : terminalStage7B3_intermediateFaceIndex n K (k + 1)) :
    (terminalStage7B3_intermediateCoboundary n K k c) t =
      ∑ w ∈ t.1.attach,
        terminalStage7IncidenceSign n t.1 w.1 *
          c (terminalStage7B3_intermediateFacet n K k t w.1 w.2) := by
  classical
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro x y hx hy
    simpa only [map_add, Finsupp.add_apply, mul_add,
      Finset.sum_add_distrib] using congrArg₂ (· + ·) hx hy
  · intro s a
    rw [terminalStage7B3_intermediateCoboundary_single]
    rw [Finsupp.smul_apply, smul_eq_mul,
      terminalStage7B3_intermediateCofaceGenerator_coeff]
    unfold terminalStage7B3_intermediateIncidenceCoeff
    rw [← Finset.sum_attach]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    by_cases heq : t.1.erase w.1 = s.1
    · have hface :
          terminalStage7B3_intermediateFacet n K k t w.1 w.2 = s := by
        apply Subtype.ext
        exact heq
      simp [heq, hface, mul_comm]
    · have hface :
          terminalStage7B3_intermediateFacet n K k t w.1 w.2 ≠ s := by
        intro h
        exact heq (congrArg Subtype.val h)
      simp [heq, hface]

/-- Coefficient of the square of the genuine cochain coboundary on a
    basis simplex, written as the complete ordered double-deletion sum.
    This is the missing expansion that was formerly exposed as `hcoeff`.
-/
theorem terminalStage7B3_intermediate_double_deletion_coeff
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (s : terminalStage7B3_intermediateFaceIndex n K k)
    (t : terminalStage7B3_intermediateFaceIndex n K (k + 2)) :
    (terminalStage7B3_intermediateCoboundary n K (k + 1)
      (terminalStage7B3_intermediateCoboundary n K k
        (Finsupp.single s (1 : ℤ)))) t =
      ∑ uv ∈ t.1.product t.1,
        terminalStage7DoubleDeletionTerm n t.1 s.1 uv := by
  classical
  rw [terminalStage7B3_intermediateCoboundary_coeff_facets]
  calc
    (∑ w ∈ t.1.attach,
        terminalStage7IncidenceSign n t.1 w.1 *
          (terminalStage7B3_intermediateCoboundary n K k
            (Finsupp.single s (1 : ℤ)))
              (terminalStage7B3_intermediateFacet n K (k + 1) t w.1 w.2)) =
      ∑ w ∈ t.1.attach,
        ∑ v ∈ (t.1.erase w.1).attach,
          terminalStage7DoubleDeletionTerm n t.1 s.1 (w.1, v.1) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [terminalStage7B3_intermediateCoboundary_coeff_facets]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      have hne : w.1 ≠ v.1 := by
        intro heq
        exact (Finset.mem_erase.mp v.property).1 heq.symm
      -- Normalize the nested dependent facet to the underlying two erasures.
      -- This keeps the ordered incidence signs in exactly the same form as
      -- the definition of `terminalStage7DoubleDeletionTerm`.
      change
        terminalStage7IncidenceSign n t.1 w.1 *
          (terminalStage7IncidenceSign n (t.1.erase w.1) v.1 *
            (Finsupp.single s (1 : ℤ))
              (terminalStage7B3_intermediateFacet n K k
                (terminalStage7B3_intermediateFacet n K (k + 1) t w.1 w.2)
                v.1 v.2)) =
          terminalStage7DoubleDeletionTerm n t.1 s.1 (w.1, v.1)
      by_cases heq : (t.1.erase w.1).erase v.1 = s.1
      · have hface :
            terminalStage7B3_intermediateFacet n K k
              (terminalStage7B3_intermediateFacet n K (k + 1) t w.1 w.2)
              v.1 v.2 = s := by
          apply Subtype.ext
          exact heq
        rw [hface]
        simp [terminalStage7DoubleDeletionTerm, hne, heq]
      · have hface :
            terminalStage7B3_intermediateFacet n K k
              (terminalStage7B3_intermediateFacet n K (k + 1) t w.1 w.2)
              v.1 v.2 ≠ s := by
          intro h
          exact heq (congrArg Subtype.val h)
        have hface' : s ≠
            terminalStage7B3_intermediateFacet n K k
              (terminalStage7B3_intermediateFacet n K (k + 1) t w.1 w.2)
              v.1 v.2 := Ne.symm hface
        simp [hface, terminalStage7DoubleDeletionTerm, hne, heq]
    _ = _ := terminalStage7_erasedDoubleSum_eq_product n t.1 s.1

/-- Genuine unconditional signed square-zero for every intermediate
    `CutComplex`, with integral coefficients and all cardinality degrees. -/
theorem terminalStage7B3_intermediate_sq_zero
    (n : ℕ) (K : CutComplex n) (k : ℕ) :
    (terminalStage7B3_intermediateCoboundary n K (k + 1)).comp
      (terminalStage7B3_intermediateCoboundary n K k) = 0 := by
  apply terminalStage7B3_intermediate_sq_zero_of_coeff_expansion n K k
  intro s t
  exact terminalStage7B3_intermediate_double_deletion_coeff n K k s t

/-- Pointwise square-zero, directly usable by every collapse lemma. -/
theorem terminalStage7B3_intermediate_sq_zero_apply
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (a : terminalStage7B3_intermediateCochains n K k) :
    terminalStage7B3_intermediateCoboundary n K (k + 1)
      (terminalStage7B3_intermediateCoboundary n K k a) = 0 := by
  have h := congrArg
    (fun F : terminalStage7B3_intermediateCochains n K k →ₗ[ℤ]
        terminalStage7B3_intermediateCochains n K (k + 2) => F a)
    (terminalStage7B3_intermediate_sq_zero n K k)
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h

/-- The one-step exactness transfer no longer requires `hsq`. -/
theorem terminalStage7B3_oneStep_intermediate_exactness_unconditional
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (hafter : terminalStage7B3_IntermediateExact n
      (collapsedComplex n K σ τ hp) k) :
    terminalStage7B3_IntermediateExact n K k := by
  exact terminalStage7B3_oneStep_intermediate_exactness_backward
    n K σ τ hp k
    (terminalStage7B3_intermediate_sq_zero_apply n K k) hafter

/-- Degreewise transfer of exactness from the actual terminal graph
    back to the Alexander-dual complex. This intentionally makes NO
    claim at degrees where the terminal graph has nonzero cohomology.

    IMPORTANT: a hypothesis `∀ k, Exact ... k` would be false for a
    terminal graph with nonzero H¹, so it must not be used here. -/
theorem terminalStage7B3_exactness_at_degree_of_terminal
    (n : ℕ) (hn : n ≥ 4) (k : ℕ)
    (hterminal : terminalStage7B3_IntermediateExact n
      (fourthSpokeAfter n hn Finset.univ) k) :
    terminalStage7B3_IntermediateExact n (mobiusDualComplex n) k := by
  have hall := terminalStage7B3_collapseChain_backward_exactProperty n hn
    (fun K (_ : ℕ) => terminalStage7B3_IntermediateExact n K k)
    (by
      intro K L hKL _ hL
      rcases hKL with ⟨σ, τ, hp, hcollapse⟩
      subst L
      exact terminalStage7B3_oneStep_intermediate_exactness_unconditional
        n K σ τ hp k hL)
    (by intro d; exact hterminal)
  exact hall k

#check terminalStage7B3_intermediateCoboundary_coeff_facets
#check terminalStage7B3_intermediate_double_deletion_coeff
#check terminalStage7B3_intermediate_sq_zero
#print axioms terminalStage7B3_intermediate_sq_zero


/-!
## AW. Actual integer cochain complexes and collapse chain maps

The preceding square-zero result allows the intermediate cochain groups
of *every* `CutComplex` to form a genuine object in the abelian category
of cochain complexes of integer modules. The previously proved naturality
of restriction gives an actual morphism of those complexes.
-/

noncomputable abbrev terminalStage7B3_intermediateModule
    (n : ℕ) (K : CutComplex n) (k : ℕ) : ModuleCat ℤ :=
  ModuleCat.of ℤ (terminalStage7B3_intermediateCochains n K k)

noncomputable def terminalStage7B3_intermediateModuleCoboundary
    (n : ℕ) (K : CutComplex n) (k : ℕ) :
    terminalStage7B3_intermediateModule n K k ⟶
      terminalStage7B3_intermediateModule n K (k + 1) :=
  ModuleCat.ofHom (terminalStage7B3_intermediateCoboundary n K k)

theorem terminalStage7B3_intermediateModuleCoboundary_sq_zero
    (n : ℕ) (K : CutComplex n) (k : ℕ) :
    terminalStage7B3_intermediateModuleCoboundary n K k ≫
      terminalStage7B3_intermediateModuleCoboundary n K (k + 1) = 0 := by
  change ModuleCat.ofHom (terminalStage7B3_intermediateCoboundary n K k) ≫
    ModuleCat.ofHom (terminalStage7B3_intermediateCoboundary n K (k + 1)) = 0
  rw [← ModuleCat.ofHom_comp]
  change ModuleCat.ofHom
    ((terminalStage7B3_intermediateCoboundary n K (k + 1)).comp
      (terminalStage7B3_intermediateCoboundary n K k)) = 0
  rw [terminalStage7B3_intermediate_sq_zero]
  simp

/-- A genuine categorical cochain complex for each intermediate
    simplicial complex; no square-zero assumptions are passed in. -/
noncomputable def terminalStage7B3_intermediateCochainComplex
    (n : ℕ) (K : CutComplex n) : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of
    (terminalStage7B3_intermediateModule n K)
    (terminalStage7B3_intermediateModuleCoboundary n K)
    (terminalStage7B3_intermediateModuleCoboundary_sq_zero n K)

/-- Normal form for a real consecutive differential in the cochain complex. -/
@[simp] theorem terminalStage7B3_intermediateComplex_d_succ
    (n : ℕ) (K : CutComplex n) (k : ℕ) :
    ModuleCat.Hom.hom
        ((terminalStage7B3_intermediateCochainComplex n K).d k (k + 1)) =
      terminalStage7B3_intermediateCoboundary n K k := by
  simp [terminalStage7B3_intermediateCochainComplex,
    terminalStage7B3_intermediateModuleCoboundary, CochainComplex.of_d]
  rfl

/-- Cochain restriction promoted to a categorical morphism of the actual
    cochain complexes before and after an elementary collapse. -/
noncomputable def terminalStage7B3_collapseCochainMap
    (n : ℕ) (K : CutComplex n) (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) :
    terminalStage7B3_intermediateCochainComplex n K ⟶
      terminalStage7B3_intermediateCochainComplex n
        (collapsedComplex n K σ τ hp) :=
  CochainComplex.ofHom
    (fun k => ModuleCat.ofHom
      (terminalStage7B3_collapseRestriction n K σ τ hp k))
    (by
      intro k
      simp only [terminalStage7B3_intermediateCochainComplex,
        CochainComplex.of_d]
      change ModuleCat.ofHom
          (terminalStage7B3_collapseRestriction n K σ τ hp k) ≫
          ModuleCat.ofHom (terminalStage7B3_intermediateCoboundary n
            (collapsedComplex n K σ τ hp) k) =
        ModuleCat.ofHom (terminalStage7B3_intermediateCoboundary n K k) ≫
          ModuleCat.ofHom
            (terminalStage7B3_collapseRestriction n K σ τ hp (k + 1))
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
      exact congrArg ModuleCat.ofHom
        (terminalStage7B3_collapseRestriction_commutes n K σ τ hp k).symm)

#check terminalStage7B3_intermediateCochainComplex
#check terminalStage7B3_collapseCochainMap

/-!
## AX. Completion gate — B3 is NOT yet a verified theorem

The AV/AW candidate attempts to prove square-zero and constructs genuine intermediate
cochain complexes and collapse maps, provided these NEW statements compile
in the project's pinned Lean/Mathlib environment.

The following essential claims are NOT established in this file:

1. Each actual `terminalStage7B3_collapseCochainMap` induces an isomorphism
   on `HomologicalComplex.homology` in every degree. The already proved
   two-term acyclic kernel and cohomologous/lifting criteria must be
   transferred to the categorical homology objects, not merely asserted.
2. Compose those isomorphisms along the concrete certified collapse chain.
3. Identify the final cochain complex, including its augmented degree and
   canonical signs, with the graph cochain complex whose H^1 was computed.
4. Identify the initial intermediate complex in complementary degrees
   with the existing B1 `terminalStage7B3_dualChainComplex`.
5. Prove `terminalStage7B3_DualCohomologyComputation n hn` UNCONDITIONALLY.

No theorem named `terminalStage7B3_graphCohomology_proved` is declared here.
A successful `lake build` of this candidate does NOT by itself close B3.
-/



/-!
## AY. Genuine integral cohomology CLASSES across the certified collapses

This section deliberately works directly with the actual closed cochains
modulo coboundaries.  The existing cocycle-lifting and boundary-reflection
lemmas are now unconditional because AW established `δ² = 0` for every
intermediate complex.  This produces the honest set-theoretic isomorphism of
cohomology classes, rather than only a criterion for exactness.

IMPORTANT: the quotient of closed cochains below is a **type** with an
explicit equivalence relation.  It is not yet the ModuleCat object returned
by `CochainComplex.homology`.  This distinction is important when claiming
an actual B3 theorem.
-/

/-- Unconditional preservation and reflection of cohomology-class equality
    in each strictly positive cardinality degree. -/
theorem terminalStage7B3_oneStep_cohomologous_unconditional
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (x y : terminalStage7B3_intermediateCochains n K (k + 1))
    (hx : terminalStage7B3_intermediateCoboundary n K (k + 1) x = 0)
    (hy : terminalStage7B3_intermediateCoboundary n K (k + 1) y = 0) :
    (∃ a : terminalStage7B3_intermediateCochains n K k,
      terminalStage7B3_intermediateCoboundary n K k a = x - y) ↔
    (∃ a : terminalStage7B3_intermediateCochains n
        (collapsedComplex n K σ τ hp) k,
      terminalStage7B3_intermediateCoboundary n
        (collapsedComplex n K σ τ hp) k a =
        terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) x -
        terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) y) := by
  exact terminalStage7B3_oneStep_cohomologous_iff_of_sq_zero
    n K σ τ hp k
    (terminalStage7B3_intermediate_sq_zero_apply n K k)
    x y hx hy

/-- Every closed integer cochain of the collapsed complex admits a closed
    lift in the original complex.  This is not merely a lift modulo image. -/
theorem terminalStage7B3_oneStep_cocycle_lift_unconditional
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (y : terminalStage7B3_intermediateCochains n
      (collapsedComplex n K σ τ hp) (k + 1))
    (hy : terminalStage7B3_intermediateCoboundary n
      (collapsedComplex n K σ τ hp) (k + 1) y = 0) :
    ∃ x : terminalStage7B3_intermediateCochains n K (k + 1),
      terminalStage7B3_intermediateCoboundary n K (k + 1) x = 0 ∧
      terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) x = y := by
  exact terminalStage7B3_oneStep_lifts_cocycle_of_sq_zero
    n K σ τ hp k
    (terminalStage7B3_intermediate_sq_zero_apply n K (k + 1))
    y hy

/-- The genuine integral cocycles, rather than all cochains. -/
def terminalStage7B3_positiveCocycle
    (n : ℕ) (K : CutComplex n) (k : ℕ) : Type :=
  {x : terminalStage7B3_intermediateCochains n K (k + 1) //
    terminalStage7B3_intermediateCoboundary n K (k + 1) x = 0}

/-- Two closed cochains represent the same cohomology class precisely
    when their difference is an actual integral coboundary. -/
def terminalStage7B3_positiveCohomologySetoid
    (n : ℕ) (K : CutComplex n) (k : ℕ) :
    Setoid (terminalStage7B3_positiveCocycle n K k) where
  r x y := ∃ a : terminalStage7B3_intermediateCochains n K k,
    terminalStage7B3_intermediateCoboundary n K k a = x.1 - y.1
  iseqv := by
    constructor
    · intro x
      refine ⟨0, ?_⟩
      simp
    · intro x y hxy
      obtain ⟨a, ha⟩ := hxy
      refine ⟨-a, ?_⟩
      calc
        terminalStage7B3_intermediateCoboundary n K k (-a) =
            -(terminalStage7B3_intermediateCoboundary n K k a) := map_neg _ _
        _ = -(x.1 - y.1) := by rw [ha]
        _ = y.1 - x.1 := by abel
    · intro x y z hxy hyz
      obtain ⟨a, ha⟩ := hxy
      obtain ⟨b, hb⟩ := hyz
      refine ⟨a + b, ?_⟩
      calc
        terminalStage7B3_intermediateCoboundary n K k (a + b) =
          terminalStage7B3_intermediateCoboundary n K k a +
          terminalStage7B3_intermediateCoboundary n K k b := map_add _ _ _
        _ = (x.1 - y.1) + (y.1 - z.1) := by rw [ha, hb]
        _ = x.1 - z.1 := by abel

/-- Honest quotient of integral closed cochains by actual boundaries.
    This carrier will subsequently need to be compared to ModuleCat homology. -/
abbrev terminalStage7B3_positiveCohomology
    (n : ℕ) (K : CutComplex n) (k : ℕ) : Type :=
  Quotient (terminalStage7B3_positiveCohomologySetoid n K k)

/-- Restricting a cocycle along a genuine collapse yields a cocycle. -/
noncomputable def terminalStage7B3_positiveCocycleRestriction
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ) :
    terminalStage7B3_positiveCocycle n K k →
      terminalStage7B3_positiveCocycle n
        (collapsedComplex n K σ τ hp) k := by
  intro x
  refine ⟨terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) x.1, ?_⟩
  have hcomm := congrArg
    (fun f : terminalStage7B3_intermediateCochains n K (k + 1) →ₗ[ℤ]
        terminalStage7B3_intermediateCochains n
          (collapsedComplex n K σ τ hp) (k + 2) => f x.1)
    (terminalStage7B3_collapseRestriction_commutes n K σ τ hp (k + 1))
  calc
    terminalStage7B3_intermediateCoboundary n
      (collapsedComplex n K σ τ hp) (k + 1)
        (terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) x.1) =
      terminalStage7B3_collapseRestriction n K σ τ hp (k + 2)
        (terminalStage7B3_intermediateCoboundary n K (k + 1) x.1) := by
          simpa only [LinearMap.comp_apply] using hcomm.symm
    _ = 0 := by rw [x.property]; simp

/-- The class map is well-defined because every coboundary restricts to
    a coboundary with the same integral coefficients. -/
noncomputable def terminalStage7B3_positiveCohomologyRestriction
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ) :
    terminalStage7B3_positiveCohomology n K k →
      terminalStage7B3_positiveCohomology n
        (collapsedComplex n K σ τ hp) k :=
  Quotient.map
    (terminalStage7B3_positiveCocycleRestriction n K σ τ hp k)
    (by
      intro x y hxy
      exact (terminalStage7B3_oneStep_cohomologous_unconditional
        n K σ τ hp k x.1 y.1 x.2 y.2).mp hxy)

/-- **Injectivity on actual cohomology classes** under one elementary
    collapse, proved by reflecting integral boundaries. -/
theorem terminalStage7B3_positiveCohomologyRestriction_injective
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ) :
    Function.Injective
      (terminalStage7B3_positiveCohomologyRestriction n K σ τ hp k) := by
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro x y hxy
  -- On quotient representatives the class map computes definitionally.
  -- Avoid simplifying `Quotient.map` through an implicit Setoid instance:
  -- the explicit equality below is exactly the type of `Quotient.exact`.
  change
    (Quotient.mk (terminalStage7B3_positiveCohomologySetoid n
      (collapsedComplex n K σ τ hp) k)
        (terminalStage7B3_positiveCocycleRestriction n K σ τ hp k x) :
      terminalStage7B3_positiveCohomology n
        (collapsedComplex n K σ τ hp) k) =
    (Quotient.mk (terminalStage7B3_positiveCohomologySetoid n
      (collapsedComplex n K σ τ hp) k)
        (terminalStage7B3_positiveCocycleRestriction n K σ τ hp k y) :
      terminalStage7B3_positiveCohomology n
        (collapsedComplex n K σ τ hp) k) at hxy
  have hrel := Quotient.exact hxy
  exact Quotient.sound
    ((terminalStage7B3_oneStep_cohomologous_unconditional
      n K σ τ hp k x.1 y.1 x.2 y.2).mpr hrel)

/-- **Surjectivity on actual cohomology classes** follows from the
    previously proved integral cocycle-lifting theorem. -/
theorem terminalStage7B3_positiveCohomologyRestriction_surjective
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ) :
    Function.Surjective
      (terminalStage7B3_positiveCohomologyRestriction n K σ τ hp k) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro y
  obtain ⟨x, hx, hrest⟩ :=
    terminalStage7B3_oneStep_cocycle_lift_unconditional
      n K σ τ hp k y.1 y.2
  refine ⟨Quotient.mk (terminalStage7B3_positiveCohomologySetoid n K k)
    (⟨x, hx⟩ : terminalStage7B3_positiveCocycle n K k), ?_⟩
  apply Quotient.sound
  change ∃ a : terminalStage7B3_intermediateCochains n
      (collapsedComplex n K σ τ hp) k,
    terminalStage7B3_intermediateCoboundary n
      (collapsedComplex n K σ τ hp) k a =
      terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) x - y.1
  refine ⟨0, ?_⟩
  simp [hrest]

/-- **A real equivalence of integral cohomology-class sets** in each
    positive cardinality degree of an elementary collapse. -/
noncomputable def terminalStage7B3_oneStepPositiveCohomologyEquiv
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ) :
    terminalStage7B3_positiveCohomology n K k ≃
      terminalStage7B3_positiveCohomology n
        (collapsedComplex n K σ τ hp) k :=
  Equiv.ofBijective
    (terminalStage7B3_positiveCohomologyRestriction n K σ τ hp k)
    ⟨terminalStage7B3_positiveCohomologyRestriction_injective
       n K σ τ hp k,
     terminalStage7B3_positiveCohomologyRestriction_surjective
       n K σ τ hp k⟩

theorem terminalStage7B3_positiveCohomologyEquivAlongCollapses_nonempty
    (n : ℕ) (k : ℕ) {K L : CutComplex n}
    (h : Relation.ReflTransGen (OneStepCollapse n) K L) :
    Nonempty (terminalStage7B3_positiveCohomology n K k ≃
      terminalStage7B3_positiveCohomology n L k) := by
  apply terminalStage7B3_property_backward_along_collapses n
    (fun M => Nonempty (terminalStage7B3_positiveCohomology n M k ≃
      terminalStage7B3_positiveCohomology n L k))
    (by
      intro A B hAB hB
      obtain ⟨e⟩ := hB
      rcases hAB with ⟨σ, τ, hp, heq⟩
      subst B
      exact ⟨(terminalStage7B3_oneStepPositiveCohomologyEquiv
        n A σ τ hp k).trans e⟩)
    K L h
  exact ⟨Equiv.refl _⟩

/-- Choose the equivalence whose existence was proved propositionally.
    This uses only Lean's standard `Classical.choice` axiom. -/
noncomputable def terminalStage7B3_positiveCohomologyEquivAlongCollapses
    (n : ℕ) (k : ℕ) {K L : CutComplex n}
    (h : Relation.ReflTransGen (OneStepCollapse n) K L) :
    terminalStage7B3_positiveCohomology n K k ≃
      terminalStage7B3_positiveCohomology n L k :=
  Classical.choice
    (terminalStage7B3_positiveCohomologyEquivAlongCollapses_nonempty n k h)

/-- Nonconditional equality of the entire positive-degree cohomology
    CLASSIFICATIONS of the original Alexander dual and its terminal graph. -/
noncomputable def terminalStage7B3_dualGraphPositiveCohomologyEquiv
    (n : ℕ) (hn : n ≥ 4) (k : ℕ) :
    terminalStage7B3_positiveCohomology n (mobiusDualComplex n) k ≃
      terminalStage7B3_positiveCohomology n
        (fourthSpokeAfter n hn Finset.univ) k :=
  terminalStage7B3_positiveCohomologyEquivAlongCollapses n k
    (fifthStage_dual_to_graph_chain n hn)

#check terminalStage7B3_oneStep_cohomologous_unconditional
#check terminalStage7B3_oneStep_cocycle_lift_unconditional
#check terminalStage7B3_oneStepPositiveCohomologyEquiv
#check terminalStage7B3_dualGraphPositiveCohomologyEquiv
#print axioms terminalStage7B3_dualGraphPositiveCohomologyEquiv

/-!
STATUS CHECK (do not misread a clean build as a proof of all B3):
This section proves a set equivalence between quotients of genuine integer
cocycles by genuine boundaries in all positive degrees, subject to kernel
checking of the new Lean code. Still necessary for the original requested
`terminalStage7B3_DualCohomologyComputation`:
  * transport this equivalence to actual `ModuleCat` homology objects;
  * identify the terminal quotient with the *specific* graph quotient,
    including the signed oriented-edge basis and augmented empty face;
  * identify the initial B1 dual complex in complementary degrees.
These are genuine comparison theorems, not casts or omitted proof details.
-/



/-!
## AZ. Unconditional vanishing beyond the edge degree

This is the part of the graph computation that follows directly from the
CERTIFIED dimension bound, without an unproved comparison of homology objects.
The terminal simplicial complex has no simplices with three or more
vertices. Via the already established elementary-collapse exactness, this
also proves exactness of the ORIGINAL dual's integral cochains in every
cardinality degree at least three.  These are genuine signed cochains,
not a rank-only or mod-two calculation.
-/

/-- The actual terminal graph has no basis simplex of cardinality ≥ 3. -/
theorem terminalStage7B3_terminal_no_high_face
    (n : ℕ) (hn : n ≥ 4) (k : ℕ) (hk : 3 ≤ k)
    (s : terminalStage7B3_intermediateFaceIndex n
      (fourthSpokeAfter n hn Finset.univ) k) : False := by
  have hcard : s.1.card = k := s.property.1
  have hbound : s.1.card ≤ 2 :=
    fourthSpokeAfter_full_card_le_two n hn s.1 s.property.2
  omega

/-- Thus the *entire integral cochain group* vanishes above edge degree. -/
theorem terminalStage7B3_terminal_high_cochains_zero
    (n : ℕ) (hn : n ≥ 4) (k : ℕ) (hk : 3 ≤ k)
    (x : terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) k) : x = 0 := by
  classical
  apply Finsupp.ext
  intro s
  exact False.elim
    (terminalStage7B3_terminal_no_high_face n hn k hk s)

/-- Unconditional *integral* exactness of the terminal simplicial
    coboundary complex in positive cardinality degrees ≥ 3. -/
theorem terminalStage7B3_terminal_exact_high
    (n : ℕ) (hn : n ≥ 4) (k : ℕ) (hk : 2 ≤ k) :
    terminalStage7B3_IntermediateExact n
      (fourthSpokeAfter n hn Finset.univ) k := by
  intro x _hx
  have hx : x = 0 :=
    terminalStage7B3_terminal_high_cochains_zero
      n hn (k + 1) (by omega) x
  refine ⟨0, ?_⟩
  simp [hx]

/-- This vanishing holds for the ORIGINAL Alexander dual, by the
    actually certified sequence of collapses (not an artificial graph). -/
theorem terminalStage7B3_original_dual_exact_high
    (n : ℕ) (hn : n ≥ 4) (k : ℕ) (hk : 2 ≤ k) :
    terminalStage7B3_IntermediateExact n (mobiusDualComplex n) k :=
  terminalStage7B3_exactness_at_degree_of_terminal n hn k
    (terminalStage7B3_terminal_exact_high n hn k hk)

/-- In particular, all positive cohomology CLASSES above degree one
    in the terminal graph coincide, independently of the coefficient ring's
    characteristic (here coefficients are the actual integers). -/
theorem terminalStage7B3_terminal_high_classes_unique
    (n : ℕ) (hn : n ≥ 4) (k : ℕ) (hk : 2 ≤ k)
    (q r : terminalStage7B3_positiveCohomology n
      (fourthSpokeAfter n hn Finset.univ) k) : q = r := by
  refine Quotient.inductionOn₂ q r ?_
  intro x y
  apply Quotient.sound
  change ∃ a : terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) k,
    terminalStage7B3_intermediateCoboundary n
      (fourthSpokeAfter n hn Finset.univ) k a = x.1 - y.1
  refine ⟨0, ?_⟩
  have hx : x.1 = 0 :=
    terminalStage7B3_terminal_high_cochains_zero
      n hn (k + 1) (by omega) x.1
  have hy : y.1 = 0 :=
    terminalStage7B3_terminal_high_cochains_zero
      n hn (k + 1) (by omega) y.1
  simp [hx, hy]

/-- Consequently these classes coincide on the ORIGINAL dual as well.
    The proof uses the proved collapse-class equivalence, not a hypothetical
    isomorphism of geometric realizations. -/
theorem terminalStage7B3_original_dual_high_classes_unique
    (n : ℕ) (hn : n ≥ 4) (k : ℕ) (hk : 2 ≤ k)
    (q r : terminalStage7B3_positiveCohomology n
      (mobiusDualComplex n) k) : q = r := by
  let e := terminalStage7B3_dualGraphPositiveCohomologyEquiv n hn k
  apply e.injective
  exact terminalStage7B3_terminal_high_classes_unique
    n hn k hk (e q) (e r)

#check terminalStage7B3_terminal_high_cochains_zero
#check terminalStage7B3_original_dual_exact_high
#check terminalStage7B3_original_dual_high_classes_unique
#print axioms terminalStage7B3_original_dual_exact_high
#print axioms terminalStage7B3_original_dual_high_classes_unique

/-!
AUDIT: These results are genuine high-degree vanishing theorems in the
intermediate cochain model. They do NOT yet construct the requested
`terminalStage7B3_DualCohomologyComputation` inhabitant, because the
identifications with B1's complementary-degree `ChainComplex.homology`
and with the graph's degree-one quotient remain to be formalized.
-/



/-!
## BA. Literal identification of the terminal 2-simplex basis

The actual basis of terminal simplicial degree one consists of precisely
the graph's unordered edges. This is a basis equivalence, not yet the
coboundary comparison needed for the final H¹ isomorphism.
-/

/-- Retained terminal 2-faces are precisely elements of the already
    counted concrete finite edge family. -/
noncomputable def terminalStage7B3_terminalTwoFacesEdgesEquiv
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B3_intermediateFaceIndex n
      (fourthSpokeAfter n hn Finset.univ) 2 ≃
      {e : Finset (Vertex n) // e ∈ fifthStageFinalEdges n hn} where
  toFun := by
    intro s
    exact ⟨s.1,
      (mem_fifthStageEdgeFaces_iff n
        (fourthSpokeAfter n hn Finset.univ) s.1).2 s.property⟩
  invFun := by
    intro e
    exact ⟨e.1,
      (mem_fifthStageEdgeFaces_iff n
        (fourthSpokeAfter n hn Finset.univ) e.1).1 e.property⟩
  left_inv := by
    intro s
    apply Subtype.ext
    rfl
  right_inv := by
    intro e
    apply Subtype.ext
    rfl

/-- Thus the full integral 1-cochain module of the terminal simplicial
    complex is a free module on exactly its genuine unordered edges. -/
noncomputable def terminalStage7B3_terminalTwoCochainsEdgesLinearEquiv
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) 2 ≃ₗ[ℤ]
      ({e : Finset (Vertex n) // e ∈ fifthStageFinalEdges n hn} →₀ ℤ) :=
  Finsupp.domLCongr (terminalStage7B3_terminalTwoFacesEdgesEquiv n hn)

#check terminalStage7B3_terminalTwoFacesEdgesEquiv
#check terminalStage7B3_terminalTwoCochainsEdgesLinearEquiv


/-!
## BB. Literal integer cochain bases of the terminal graph

Unlike a mere cardinality calculation, the equivalences in this section
identify the ACTUAL simplicial cochain groups with the ACTUAL oriented graph
cochain groups. The comparison of their DIFFERENTIALS remains a separate
proof obligation: these equivalences alone are not a quasi-isomorphism.
-/

/-- The one-element faces of the genuine terminal complex are in bijection
with the ambient vertices. This uses the previously proved absence of ghost
vertices, rather than merely counting `2*n` elements. -/
noncomputable def terminalStage7B3_terminalVertexFaceEquiv
    (n : ℕ) (hn : n ≥ 4) :
    Vertex n ≃ terminalStage7B3_intermediateFaceIndex n
      (fourthSpokeAfter n hn Finset.univ) 1 := by
  classical
  let f : Vertex n → terminalStage7B3_intermediateFaceIndex n
        (fourthSpokeAfter n hn Finset.univ) 1 := fun v =>
    ⟨{v}, by simp, by
      simpa only [Finset.coe_singleton] using
        (fifthStage_all_singletons_survive n hn v)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    have hfin : ({a} : Finset (Vertex n)) = {b} :=
      congrArg Subtype.val h
    have ha : a ∈ ({b} : Finset (Vertex n)) := by
      rw [← hfin]
      simp
    simpa only [Finset.mem_singleton] using ha
  · intro s
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp s.property.1
    refine ⟨v, ?_⟩
    apply Subtype.ext
    exact hv.symm

/-- The strictly increasing orientations of graph edges form exactly
its cardinality-two simplicial faces, with no choice of orientation left
unspecified. -/
noncomputable def terminalStage7B3_terminalOrientedEdgeFaceEquiv
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) ≃
      terminalStage7B3_intermediateFaceIndex n
        (fourthSpokeAfter n hn Finset.univ) 2 := by
  classical
  let f : terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) →
      terminalStage7B3_intermediateFaceIndex n
        (fourthSpokeAfter n hn Finset.univ) 2 := fun e =>
    ⟨{e.1.1, e.1.2}, Finset.card_pair (ne_of_lt e.2.1),
      by
        simpa [Finset.coe_pair] using
          ((fifthStageGraph_adj_iff n hn e.1.1 e.1.2).mp e.2.2).2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro e g heq
    have hfin : ({e.1.1, e.1.2} : Finset (Vertex n)) =
        {g.1.1, g.1.2} := congrArg Subtype.val heq
    have hsym : s(e.1.1, e.1.2) = s(g.1.1, g.1.2) :=
      fifthStage_sym2_toFinset_injective n
        (by simpa only [Sym2.toFinset_mk_eq] using hfin)
    rcases (Sym2.eq_iff.mp hsym) with h | h
    · apply Subtype.ext
      exact Prod.ext h.1 h.2
    · have hlt := e.2.1
      rw [h.1, h.2] at hlt
      exact (lt_asymm hlt g.2.1).elim
  · intro t
    obtain ⟨a, b, hab, hp⟩ := Finset.card_eq_two.mp t.property.1
    have hf : (fourthSpokeAfter n hn Finset.univ).IsFace
        (({a, b} : Finset (Vertex n)) : Set (Vertex n)) := by
      rw [← hp]
      exact t.property.2
    have hadj : (fifthStageGraph n hn).Adj a b :=
      (fifthStageGraph_adj_iff n hn a b).mpr ⟨hab, by simpa using hf⟩
    rcases lt_trichotomy a b with hlt | heq | hgt
    · refine ⟨⟨(a, b), hlt, hadj⟩, ?_⟩
      apply Subtype.ext
      exact hp.symm
    · exact (hab heq).elim
    · refine ⟨⟨(b, a), hgt, hadj.symm⟩, ?_⟩
      apply Subtype.ext
      calc
        ({b, a} : Finset (Vertex n)) = {a, b} := by
          ext v
          simp [or_comm]
        _ = t.1 := hp.symm

/-- Actual integral vertex cochains, as the vertex-function module used
by the previously proved graph differential. -/
noncomputable def terminalStage7B3_terminalVertexCochainsLinearEquiv
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) 1 ≃ₗ[ℤ]
      (Vertex n → ℤ) :=
  (Finsupp.domLCongr
    (terminalStage7B3_terminalVertexFaceEquiv n hn).symm).trans
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Vertex n))

/-- Actual integral terminal edge cochains, as integer functions on
canonically oriented graph edges. -/
noncomputable def terminalStage7B3_terminalEdgeCochainsLinearEquiv
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) 2 ≃ₗ[ℤ]
      (terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) → ℤ) := by
  classical
  letI : Finite (terminalStage7B3_OrientedEdge n
      (fifthStageGraph n hn)) :=
    Finite.of_injective
      (fun e : terminalStage7B3_OrientedEdge n
        (fifthStageGraph n hn) => e.1)
      (by
        intro a b h
        exact Subtype.ext h)
  exact
    (Finsupp.domLCongr
      (terminalStage7B3_terminalOrientedEdgeFaceEquiv n hn).symm).trans
      (Finsupp.linearEquivFunOnFinite ℤ ℤ
        (terminalStage7B3_OrientedEdge n (fifthStageGraph n hn)))

#check terminalStage7B3_terminalVertexFaceEquiv
#check terminalStage7B3_terminalOrientedEdgeFaceEquiv
#check terminalStage7B3_terminalVertexCochainsLinearEquiv
#check terminalStage7B3_terminalEdgeCochainsLinearEquiv
#print axioms terminalStage7B3_terminalVertexFaceEquiv
#print axioms terminalStage7B3_terminalOrientedEdgeFaceEquiv

/-!
## BC. Complementary-cardinality basis of the original B1 dual complex

This is the other needed BASIS comparison, now for every cardinality
within the vertex range.  The differential compatibility and induced
homology isomorphisms are deliberately not inferred from a basis bijection.
-/

/-- The B1 dual basis at complementary cardinality `2*n-k` is exactly
the cardinality-`k` basis of the same original Alexander-dual complex.
The hypothesis `k ≤ 2*n` prevents truncated subtraction from silently
changing the indexed face set. -/
noncomputable def terminalStage7B3_dualComplementFaceEquiv
    (n : ℕ) (_hn : n ≥ 4) (k : ℕ) (hk : k ≤ 2 * n) :
    terminalStage7B3_intermediateFaceIndex n (mobiusDualComplex n) k ≃
      terminalStage7DualIndex n (2 * n - k) := by
  classical
  let f : terminalStage7B3_intermediateFaceIndex n
      (mobiusDualComplex n) k → terminalStage7DualIndex n (2 * n - k) :=
    fun s => ⟨s.1, (by
      have hs : s.1.card = k := s.property.1
      omega), s.property.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro s t h
    apply Subtype.ext
    simpa [f] using
      congrArg (fun x : terminalStage7DualIndex n (2 * n - k) => x.1) h
  · intro s
    refine ⟨⟨s.1, ?_, s.property.2⟩, ?_⟩
    · have hcard := s.property.1
      omega
    · apply Subtype.ext
      rfl

/-- Integral cochains in these two conventions are linearly isomorphic.
No transport of the differential is assumed by this statement. -/
noncomputable def terminalStage7B3_dualComplementCochainsLinearEquiv
    (n : ℕ) (hn : n ≥ 4) (k : ℕ) (hk : k ≤ 2 * n) :
    terminalStage7B3_intermediateCochains n (mobiusDualComplex n) k ≃ₗ[ℤ]
      terminalStage7DualCochains n (2 * n - k) :=
  Finsupp.domLCongr (terminalStage7B3_dualComplementFaceEquiv n hn k hk)

/-- The complementary degree really has the required total cardinality. -/
theorem terminalStage7B3_dualComplement_cardinality
    (n k : ℕ) (hk : k ≤ 2 * n) :
    k + (2 * n - k) = 2 * n := by
  omega

#check terminalStage7B3_dualComplementFaceEquiv
#check terminalStage7B3_dualComplementCochainsLinearEquiv
#print axioms terminalStage7B3_dualComplementFaceEquiv
#print axioms terminalStage7B3_dualComplement_cardinality

/-! ## BD. The reduced/augmented empty-face basis -/

/-- The augmentation degree has one genuine basis face, namely `∅`.
This matters because its coboundary is the constant-vertex cochain and
cannot be dropped from reduced cohomology. -/
noncomputable def terminalStage7B3_terminalEmptyFaceEquiv
    (n : ℕ) (hn : n ≥ 4) :
    PUnit.{1} ≃ terminalStage7B3_intermediateFaceIndex n
      (fourthSpokeAfter n hn Finset.univ) 0 := by
  classical
  let K := fourthSpokeAfter n hn Finset.univ
  let f : PUnit.{1} → terminalStage7B3_intermediateFaceIndex n K 0 :=
    fun _ => ⟨∅, by simp, by simpa using K.empty_face⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b _
    cases a
    cases b
    rfl
  · intro s
    refine ⟨PUnit.unit, ?_⟩
    apply Subtype.ext
    exact (Finset.card_eq_zero.mp s.property.1).symm

/-- The augmentation-cochain module is the free integer module on a
single point; it must be retained in the reduced complex. -/
noncomputable def terminalStage7B3_terminalEmptyCochainsLinearEquiv
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) 0 ≃ₗ[ℤ]
      (PUnit.{1} →₀ ℤ) :=
  Finsupp.domLCongr (terminalStage7B3_terminalEmptyFaceEquiv n hn).symm

#check terminalStage7B3_terminalEmptyFaceEquiv
#check terminalStage7B3_terminalEmptyCochainsLinearEquiv

/-!
Completion audit.  The remaining statements for the original B3 are
not declarations of this file and are NOT silently postulated:

1. Prove `graphDelta` equals the transported `intermediateCoboundary` in
   cardinality degrees 1→2, and prove augmentation compatibility in 0→1.
2. Derive a linear equivalence of their kernel/image quotients and a
   categorical homology isomorphism for the terminal complex.
3. Prove that the complementary-degree B1 basis equivalence established
   above also intertwines the signed coface DIFFERENTIALS (and handles
   empty/vanishing degrees); the basis comparison alone does not suffice.
4. Compose the resulting isomorphisms with the unconditional collapse
   comparison and construct an inhabitant of
   `terminalStage7B3_DualCohomologyComputation n hn` without hypotheses.

Until these four comparisons are formalized and compiled, B3 remains open.
-/


/-!
## BE. The signed terminal graph differential: coefficient-level comparison

This section works with the actual `terminalStage7B3_intermediateCoboundary`
and the concrete terminal graph, not with a replacement differential.
The canonical orientation of an edge `{a,b}` with `a < b` yields
`δf(a,b) = f(b) - f(a)` over the integers.
-/

private theorem terminalStage7B3_attach_pair_sum
    {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (a b : α) (hab : a ≠ b)
    (F : {x : α // x ∈ ({a, b} : Finset α)} → β) :
    (∑ x ∈ ({a, b} : Finset α).attach, F x) =
      F ⟨a, by simp⟩ + F ⟨b, by simp⟩ := by
  classical
  let A : {x : α // x ∈ ({a, b} : Finset α)} := ⟨a, by simp⟩
  let B : {x : α // x ∈ ({a, b} : Finset α)} := ⟨b, by simp⟩
  have hAB : A ≠ B := by
    intro heq
    exact hab (congrArg Subtype.val heq)
  have hpair : ({a, b} : Finset α).attach = {A, B} := by
    ext x
    constructor
    · intro _
      have hx : x.1 = a ∨ x.1 = b := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using x.2
      rcases hx with hx | hx
      · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hx))
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr (Subtype.ext hx)))
    · intro _
      exact Finset.mem_attach _ _
  rw [hpair]
  simpa only [A, B] using (Finset.sum_pair hAB (f := F))

private theorem terminalStage7B3_incidence_pair_left
    (n : ℕ) (a b : Vertex n) (hab : a < b) :
    terminalStage7IncidenceSign n ({a, b} : Finset (Vertex n)) a = 1 := by
  classical
  have hfilter :
      (({a, b} : Finset (Vertex n)).filter (fun w => w < a)) = ∅ := by
    ext w
    constructor
    · intro hw
      obtain ⟨hwab, hlt⟩ := Finset.mem_filter.mp hw
      rcases Finset.mem_insert.mp hwab with hwa | hwb
      · rw [hwa] at hlt
        exact ((lt_irrefl a) hlt).elim
      · have hwb' : w = b := Finset.mem_singleton.mp hwb
        rw [hwb'] at hlt
        exact ((not_lt_of_ge (le_of_lt hab)) hlt).elim
    · intro hw
      simp at hw
  have hbelow : terminalStage7Below n ({a, b} : Finset (Vertex n)) a = 0 := by
    unfold terminalStage7Below
    rw [hfilter]
    simp
  simp [terminalStage7IncidenceSign, hbelow]

private theorem terminalStage7B3_incidence_pair_right
    (n : ℕ) (a b : Vertex n) (hab : a < b) :
    terminalStage7IncidenceSign n ({a, b} : Finset (Vertex n)) b = -1 := by
  classical
  have hfilter :
      (({a, b} : Finset (Vertex n)).filter (fun w => w < b)) = {a} := by
    ext w
    constructor
    · intro hw
      obtain ⟨hwab, hlt⟩ := Finset.mem_filter.mp hw
      rcases Finset.mem_insert.mp hwab with hwa | hwb
      · exact Finset.mem_singleton.mpr hwa
      · have hwb' : w = b := Finset.mem_singleton.mp hwb
        rw [hwb'] at hlt
        exact ((lt_irrefl b) hlt).elim
    · intro hw
      have hwa : w = a := Finset.mem_singleton.mp hw
      rw [hwa]
      exact Finset.mem_filter.mpr ⟨by simp, hab⟩
  have hbelow : terminalStage7Below n ({a, b} : Finset (Vertex n)) b = 1 := by
    unfold terminalStage7Below
    rw [hfilter]
    simp
  simp [terminalStage7IncidenceSign, hbelow]

/-- Evaluating the literal signed terminal simplicial coboundary on an
oriented edge gives the standard integral graph incidence formula. -/
theorem terminalStage7B3_terminal_signed_edge_formula
    (n : ℕ) (hn : n ≥ 4)
    (c : terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) 1)
    (e : terminalStage7B3_OrientedEdge n (fifthStageGraph n hn)) :
    (terminalStage7B3_intermediateCoboundary n
      (fourthSpokeAfter n hn Finset.univ) 1 c)
        (terminalStage7B3_terminalOrientedEdgeFaceEquiv n hn e) =
      c (terminalStage7B3_terminalVertexFaceEquiv n hn e.1.2) -
      c (terminalStage7B3_terminalVertexFaceEquiv n hn e.1.1) := by
  classical
  let a : Vertex n := e.1.1
  let b : Vertex n := e.1.2
  have hab : a < b := e.2.1
  have hne : a ≠ b := ne_of_lt hab
  let K := fourthSpokeAfter n hn Finset.univ
  let t : terminalStage7B3_intermediateFaceIndex n K 2 :=
    terminalStage7B3_terminalOrientedEdgeFaceEquiv n hn e
  have ht : t.1 = ({a, b} : Finset (Vertex n)) := rfl
  have hleft : terminalStage7B3_intermediateFacet n K 1 t a
      (by change a ∈ ({a, b} : Finset (Vertex n)); simp) =
      terminalStage7B3_terminalVertexFaceEquiv n hn b := by
    apply Subtype.ext
    change ({a, b} : Finset (Vertex n)).erase a = {b}
    apply Finset.erase_insert
    simpa using hne
  have hright : terminalStage7B3_intermediateFacet n K 1 t b
      (by change b ∈ ({a, b} : Finset (Vertex n)); simp) =
      terminalStage7B3_terminalVertexFaceEquiv n hn a := by
    apply Subtype.ext
    change ({a, b} : Finset (Vertex n)).erase b = {a}
    rw [Finset.erase_insert_of_ne hne]
    simp
  have hsa := terminalStage7B3_incidence_pair_left n a b hab
  have hsb := terminalStage7B3_incidence_pair_right n a b hab
  change (terminalStage7B3_intermediateCoboundary n K 1 c) t = _
  rw [terminalStage7B3_intermediateCoboundary_coeff_facets]
  change
    (∑ w ∈ ({a, b} : Finset (Vertex n)).attach,
      terminalStage7IncidenceSign n ({a, b} : Finset (Vertex n)) w.1 *
        c (terminalStage7B3_intermediateFacet n K 1 t w.1 w.2)) = _
  rw [terminalStage7B3_attach_pair_sum a b hne]
  rw [hsa, hsb, hleft, hright]
  ring

/-- Reading a simplicial vertex cochain in its graph vertex basis. -/
theorem terminalStage7B3_terminalVertexCochainsLinearEquiv_apply
    (n : ℕ) (hn : n ≥ 4)
    (c : terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) 1)
    (v : Vertex n) :
    (terminalStage7B3_terminalVertexCochainsLinearEquiv n hn c) v =
      c (terminalStage7B3_terminalVertexFaceEquiv n hn v) := by
  classical
  simp [terminalStage7B3_terminalVertexCochainsLinearEquiv]

/-- Reading a simplicial edge cochain in the oriented graph edge basis. -/
theorem terminalStage7B3_terminalEdgeCochainsLinearEquiv_apply
    (n : ℕ) (hn : n ≥ 4)
    (c : terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) 2)
    (e : terminalStage7B3_OrientedEdge n (fifthStageGraph n hn)) :
    (terminalStage7B3_terminalEdgeCochainsLinearEquiv n hn c) e =
      c (terminalStage7B3_terminalOrientedEdgeFaceEquiv n hn e) := by
  classical
  simp [terminalStage7B3_terminalEdgeCochainsLinearEquiv]

/-- A genuine commutative square of integral linear maps: the
simplicial signed coboundary 1 -> 2 is the oriented graph delta. -/
theorem terminalStage7B3_terminal_signed_graphDelta_intertwines
    (n : ℕ) (hn : n ≥ 4) :
    (terminalStage7B3_terminalEdgeCochainsLinearEquiv n hn).toLinearMap.comp
      (terminalStage7B3_intermediateCoboundary n
        (fourthSpokeAfter n hn Finset.univ) 1) =
    (terminalStage7B3_graphDelta n (fifthStageGraph n hn)).comp
      (terminalStage7B3_terminalVertexCochainsLinearEquiv n hn).toLinearMap := by
  apply LinearMap.ext
  intro c
  funext e
  change
    (terminalStage7B3_terminalEdgeCochainsLinearEquiv n hn
      (terminalStage7B3_intermediateCoboundary n
        (fourthSpokeAfter n hn Finset.univ) 1 c)) e =
      (terminalStage7B3_graphDelta n (fifthStageGraph n hn)
        (terminalStage7B3_terminalVertexCochainsLinearEquiv n hn c)) e
  rw [terminalStage7B3_terminalEdgeCochainsLinearEquiv_apply]
  change
    (terminalStage7B3_intermediateCoboundary n
      (fourthSpokeAfter n hn Finset.univ) 1 c)
        (terminalStage7B3_terminalOrientedEdgeFaceEquiv n hn e) =
      (terminalStage7B3_terminalVertexCochainsLinearEquiv n hn c) e.1.2 -
      (terminalStage7B3_terminalVertexCochainsLinearEquiv n hn c) e.1.1
  rw [terminalStage7B3_terminalVertexCochainsLinearEquiv_apply,
      terminalStage7B3_terminalVertexCochainsLinearEquiv_apply]
  exact terminalStage7B3_terminal_signed_edge_formula n hn c e

/-- The next differential at the terminal graph is literally zero:
there are no faces of cardinality three. -/
theorem terminalStage7B3_terminal_after_edges_zero
    (n : ℕ) (hn : n ≥ 4)
    (c : terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) 2) :
    terminalStage7B3_intermediateCoboundary n
      (fourthSpokeAfter n hn Finset.univ) 2 c = 0 := by
  apply Finsupp.ext
  intro t
  exact False.elim
    (terminalStage7B3_terminal_no_high_face n hn 3 (by omega) t)

#check terminalStage7B3_terminal_signed_edge_formula
#check terminalStage7B3_terminal_signed_graphDelta_intertwines
#check terminalStage7B3_terminal_after_edges_zero
#print axioms terminalStage7B3_terminal_signed_graphDelta_intertwines

/-!
This closes the literal 1-to-2 SIGNED-DIFFERENTIAL comparison, if this
new section passes the user's Lean build. Still required for B3's final
categorical `DualCohomologyComputation`: augmentation in degree 0->1,
comparison in all complementary cardinalities with the B1 chain complex,
and transport of the collapse quasi-isomorphisms to `ModuleCat.homology`.
-/

/-! ## BF. Explicit augmentation: the empty face maps to constants -/

private theorem terminalStage7B3_attach_singleton_sum
  {α β : Type*} [AddCommMonoid β]
    (a : α)
    (F : {x : α // x ∈ ({a} : Finset α)} → β) :
    (∑ x ∈ ({a} : Finset α).attach, F x) = F ⟨a, by simp⟩ := by
  classical
  let A : {x : α // x ∈ ({a} : Finset α)} := ⟨a, by simp⟩
  have hsingleton : ({a} : Finset α).attach = {A} := by
    ext x
    constructor
    · intro _
      have hx : x.1 = a := by simpa only [Finset.mem_singleton] using x.2
      exact Finset.mem_singleton.mpr (Subtype.ext hx)
    · intro _
      exact Finset.mem_attach _ _
  rw [hsingleton]
  simp only [Finset.sum_singleton, A]

/-- The genuine degree-zero augmentation coboundary on a singleton face.
This is needed for REDUCED H⁰; omitting it would give a wrong result. -/
theorem terminalStage7B3_terminal_augmentation_formula
    (n : ℕ) (hn : n ≥ 4)
    (c : terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) 0)
    (v : Vertex n) :
    (terminalStage7B3_intermediateCoboundary n
      (fourthSpokeAfter n hn Finset.univ) 0 c)
        (terminalStage7B3_terminalVertexFaceEquiv n hn v) =
      c (terminalStage7B3_terminalEmptyFaceEquiv n hn PUnit.unit) := by
  classical
  let K := fourthSpokeAfter n hn Finset.univ
  let t : terminalStage7B3_intermediateFaceIndex n K 1 :=
    terminalStage7B3_terminalVertexFaceEquiv n hn v
  have hfacet : terminalStage7B3_intermediateFacet n K 0 t v
      (by change v ∈ ({v} : Finset (Vertex n)); simp) =
      terminalStage7B3_terminalEmptyFaceEquiv n hn PUnit.unit := by
    apply Subtype.ext
    change ({v} : Finset (Vertex n)).erase v = ∅
    simp
  have hsign : terminalStage7IncidenceSign n
      ({v} : Finset (Vertex n)) v = 1 := by
    simp [terminalStage7IncidenceSign, terminalStage7Below,
      Finset.filter_singleton]
  change (terminalStage7B3_intermediateCoboundary n K 0 c) t = _
  rw [terminalStage7B3_intermediateCoboundary_coeff_facets]
  change
    (∑ w ∈ ({v} : Finset (Vertex n)).attach,
      terminalStage7IncidenceSign n ({v} : Finset (Vertex n)) w.1 *
        c (terminalStage7B3_intermediateFacet n K 0 t w.1 w.2)) = _
  rw [terminalStage7B3_attach_singleton_sum v]
  rw [hsign, hfacet]
  ring

/-- The augmented empty simplex maps to constant vertex potentials
under the canonical vertex basis equivalence. -/
theorem terminalStage7B3_terminal_augmentation_intertwines
    (n : ℕ) (hn : n ≥ 4)
    (c : terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) 0) :
    terminalStage7B3_terminalVertexCochainsLinearEquiv n hn
      (terminalStage7B3_intermediateCoboundary n
        (fourthSpokeAfter n hn Finset.univ) 0 c) =
      terminalStage7B3_graphConstant n
        (c (terminalStage7B3_terminalEmptyFaceEquiv n hn PUnit.unit)) := by
  funext v
  rw [terminalStage7B3_terminalVertexCochainsLinearEquiv_apply]
  change
    (terminalStage7B3_intermediateCoboundary n
      (fourthSpokeAfter n hn Finset.univ) 0 c)
        (terminalStage7B3_terminalVertexFaceEquiv n hn v) = _
  exact terminalStage7B3_terminal_augmentation_formula n hn c v

#check terminalStage7B3_terminal_augmentation_formula
#check terminalStage7B3_terminal_augmentation_intertwines
#print axioms terminalStage7B3_terminal_augmentation_intertwines

/-!
## BG. The actual coboundary SUBMODULE, not just its carrier

An equality of differentials in conjugated bases implies that their
integer coboundary images agree. This is the critical input for an
isomorphism of the H¹ quotient modules (no field coefficients).
-/

theorem terminalStage7B3_terminal_signed_graphDelta_apply
    (n : ℕ) (hn : n ≥ 4)
    (c : terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) 1) :
    terminalStage7B3_terminalEdgeCochainsLinearEquiv n hn
      (terminalStage7B3_intermediateCoboundary n
        (fourthSpokeAfter n hn Finset.univ) 1 c) =
      terminalStage7B3_graphDelta n (fifthStageGraph n hn)
        (terminalStage7B3_terminalVertexCochainsLinearEquiv n hn c) := by
  have h := congrArg
    (fun f : terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) 1 →ₗ[ℤ]
        (terminalStage7B3_OrientedEdge n (fifthStageGraph n hn) → ℤ) =>
          f c)
    (terminalStage7B3_terminal_signed_graphDelta_intertwines n hn)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using h

/-- Map the literal integral simplicial coboundary image through the
edge-basis equivalence; the result is precisely the graph coboundary image. -/
theorem terminalStage7B3_terminal_signed_graphDelta_range
    (n : ℕ) (hn : n ≥ 4) :
    Submodule.map
      (terminalStage7B3_terminalEdgeCochainsLinearEquiv n hn).toLinearMap
      (terminalStage7B3_intermediateCoboundary n
        (fourthSpokeAfter n hn Finset.univ) 1).range =
      (terminalStage7B3_graphDelta n (fifthStageGraph n hn)).range := by
  classical
  ext y
  constructor
  · rintro ⟨x, ⟨c, rfl⟩, rfl⟩
    exact ⟨terminalStage7B3_terminalVertexCochainsLinearEquiv n hn c,
      (terminalStage7B3_terminal_signed_graphDelta_apply n hn c).symm⟩
  · rintro ⟨f, rfl⟩
    let c := (terminalStage7B3_terminalVertexCochainsLinearEquiv n hn).symm f
    refine ⟨terminalStage7B3_intermediateCoboundary n
      (fourthSpokeAfter n hn Finset.univ) 1 c, ⟨c, rfl⟩, ?_⟩
    have h := terminalStage7B3_terminal_signed_graphDelta_apply n hn c
    simpa only [c, LinearEquiv.apply_symm_apply, LinearEquiv.coe_toLinearMap] using h

#check terminalStage7B3_terminal_signed_graphDelta_range
#print axioms terminalStage7B3_terminal_signed_graphDelta_range

/-!
## BH. Linear equivalence on quotient modules induced by basis equivalence

The next lemma uses Mathlib's `Submodule.Quotient.equiv`; no
handmade quotient-module instances or lifts are necessary.
-/

private noncomputable def terminalStage7B3_quotientEquivOfMap
    {A B : Type*}
    [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    (e : A ≃ₗ[ℤ] B)
    (S : Submodule ℤ A) (T : Submodule ℤ B)
    (hmap : Submodule.map e.toLinearMap S = T) :
    (letI : Module ℤ (A ⧸ S) := Submodule.Quotient.module S
     letI : Module ℤ (B ⧸ T) := Submodule.Quotient.module T
     (A ⧸ S) ≃ₗ[ℤ] (B ⧸ T)) :=
  Submodule.Quotient.equiv S T e hmap

/-- The terminal simplicial integral H¹, computed as the C² module
modulo the image of its true integer coboundary, is FREE with the exact
non-tree-edge basis used in the B3 target. No ranks-only argument. -/
noncomputable def terminalStage7B3_terminalHOneQuotient_predictedFree
    (n : ℕ) (hn : n ≥ 4) :
    (let S := (terminalStage7B3_intermediateCoboundary n
      (fourthSpokeAfter n hn Finset.univ) 1).range
     letI : Module ℤ
       (terminalStage7B3_intermediateCochains n
         (fourthSpokeAfter n hn Finset.univ) 2 ⧸ S) :=
       Submodule.Quotient.module S
     (terminalStage7B3_intermediateCochains n
       (fourthSpokeAfter n hn Finset.univ) 2 ⧸ S) ≃ₗ[ℤ]
       (terminalStage7B3_nonTreeEdgeIndex n hn →₀ ℤ)) :=
  (terminalStage7B3_quotientEquivOfMap
    (terminalStage7B3_terminalEdgeCochainsLinearEquiv n hn)
    (terminalStage7B3_intermediateCoboundary n
      (fourthSpokeAfter n hn Finset.univ) 1).range
    (terminalStage7B3_graphDelta n (fifthStageGraph n hn)).range
    (terminalStage7B3_terminal_signed_graphDelta_range n hn)).trans
      (terminalStage7B3_terminalGraphHOne_predictedFreeModule n hn)

#check terminalStage7B3_terminalHOneQuotient_predictedFree
#print axioms terminalStage7B3_terminalHOneQuotient_predictedFree


/-!
## BI. Reduced H⁰: integral exactness, including the empty simplex

This is a proof at the level of the actual cochain operators. It uses the
verified connected-graph kernel calculation and the *signed* augmented
empty-face differential, not unreduced H⁰.
-/

/-- The entire image of the empty-face differential equals the kernel of
    the vertex-to-edge differential at the connected terminal graph. -/
theorem terminalStage7B3_terminal_reducedHZero_exact
    (n : ℕ) (hn : n ≥ 4) :
    (terminalStage7B3_intermediateCoboundary n
      (fourthSpokeAfter n hn Finset.univ) 0).range =
    (terminalStage7B3_intermediateCoboundary n
      (fourthSpokeAfter n hn Finset.univ) 1).ker := by
  classical
  let K := fourthSpokeAfter n hn Finset.univ
  let E := terminalStage7B3_terminalVertexCochainsLinearEquiv n hn
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    exact terminalStage7B3_intermediate_sq_zero_apply n K 0 c
  · intro hx
    have hxc : terminalStage7B3_intermediateCoboundary n K 1 x = 0 := hx
    have hg : terminalStage7B3_graphDelta n (fifthStageGraph n hn) (E x) = 0 := by
      rw [← terminalStage7B3_terminal_signed_graphDelta_apply n hn x, hxc]
      simp
    have hmem : E x ∈ (terminalStage7B3_graphConstant n).range := by
      rw [terminalStage7B3_graphReducedHZero_exact n hn]
      exact hg
    obtain ⟨z, hz⟩ := hmem
    let c : terminalStage7B3_intermediateCochains n K 0 :=
      Finsupp.single
        (terminalStage7B3_terminalEmptyFaceEquiv n hn PUnit.unit) z
    have hc : c (terminalStage7B3_terminalEmptyFaceEquiv n hn PUnit.unit) = z := by
      simp only [c, Finsupp.single_eq_same]
    have hE : E (terminalStage7B3_intermediateCoboundary n K 0 c) = E x := by
      calc
        E (terminalStage7B3_intermediateCoboundary n K 0 c) =
            terminalStage7B3_graphConstant n
              (c (terminalStage7B3_terminalEmptyFaceEquiv n hn PUnit.unit)) :=
          terminalStage7B3_terminal_augmentation_intertwines n hn c
        _ = terminalStage7B3_graphConstant n z := by rw [hc]
        _ = E x := hz
    exact ⟨c, E.injective hE⟩

/-- Reduced integral H⁰ is zero for the ACTUAL terminal simplicial
    coboundary complex; the augmentation is included. -/
theorem terminalStage7B3_terminal_exact_reducedHZero
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B3_IntermediateExact n
      (fourthSpokeAfter n hn Finset.univ) 0 := by
  intro x hx
  have hxker : x ∈ (terminalStage7B3_intermediateCoboundary n
    (fourthSpokeAfter n hn Finset.univ) 1).ker := hx
  rw [← terminalStage7B3_terminal_reducedHZero_exact n hn] at hxker
  exact hxker

/-- The ORIGINAL Alexander dual has zero reduced integral H⁰.
    This is transferred along the real certified collapse chain. -/
theorem terminalStage7B3_original_exact_reducedHZero
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B3_IntermediateExact n (mobiusDualComplex n) 0 :=
  terminalStage7B3_exactness_at_degree_of_terminal n hn 0
    (terminalStage7B3_terminal_exact_reducedHZero n hn)

/-- Complete degreewise exactness in the direct cardinality cochain model,
    outside the unique potentially nonzero H¹ degree (the edge cochains). -/
theorem terminalStage7B3_original_direct_exact_except_edges
    (n : ℕ) (hn : n ≥ 4) (k : ℕ) (hk : k ≠ 1) :
    terminalStage7B3_IntermediateExact n (mobiusDualComplex n) k := by
  rcases k with _ | k
  · exact terminalStage7B3_original_exact_reducedHZero n hn
  · rcases k with _ | k
    · exact (hk rfl).elim
    · exact terminalStage7B3_original_dual_exact_high n hn (k + 2) (by omega)

#check terminalStage7B3_terminal_reducedHZero_exact
#check terminalStage7B3_original_exact_reducedHZero
#check terminalStage7B3_original_direct_exact_except_edges
#print axioms terminalStage7B3_original_direct_exact_except_edges


theorem terminalStage7B3_terminal_augmentation_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective (terminalStage7B3_intermediateCoboundary n
      (fourthSpokeAfter n hn Finset.univ) 0) := by
  classical
  intro x y hxy
  let root : Vertex n := terminalStage7B2C_coneVertex n hn
  have hv := congrArg
    (fun c : terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) 1 =>
        c (terminalStage7B3_terminalVertexFaceEquiv n hn root)) hxy
  rw [terminalStage7B3_terminal_augmentation_formula n hn x root,
      terminalStage7B3_terminal_augmentation_formula n hn y root] at hv
  apply Finsupp.ext
  intro s
  have hs : s = terminalStage7B3_terminalEmptyFaceEquiv n hn PUnit.unit := by
    apply Subtype.ext
    change s.1 = ∅
    exact Finset.card_eq_zero.mp s.property.1
  rw [hs]
  exact hv

/-- There are no closed nonzero integral cochains in the augmented empty
    face degree of the connected terminal simplicial complex. -/
theorem terminalStage7B3_terminal_empty_cocycles_zero
    (n : ℕ) (hn : n ≥ 4)
    (c : terminalStage7B3_intermediateCochains n
      (fourthSpokeAfter n hn Finset.univ) 0)
    (hc : terminalStage7B3_intermediateCoboundary n
      (fourthSpokeAfter n hn Finset.univ) 0 c = 0) : c = 0 :=
  (terminalStage7B3_terminal_augmentation_injective n hn)
    (by simpa using hc)

#check terminalStage7B3_terminal_augmentation_injective
#check terminalStage7B3_terminal_empty_cocycles_zero
#print axioms terminalStage7B3_terminal_empty_cocycles_zero


/-!
## BK. The elementary B1-versus-intermediate orientation identity

B1 signs an inserted vertex using the smaller simplex, while the
intermediate coboundary signs the same vertex in the enlarged simplex.
The two signs agree because the inserted vertex is NOT less than itself.
This identity is necessary but, by itself, does not establish equality
of the two linear differentials after the basis reindexing.
-/

theorem terminalStage7B3_incidence_inserted_vertex_sign
    (n : ℕ) (s : Finset (Vertex n)) (v : Vertex n) :
    terminalStage7IncidenceSign n (insert v s) v =
      terminalStage7IncidenceSign n s v := by
  classical
  unfold terminalStage7IncidenceSign terminalStage7Below
  simp only [Finset.filter_insert]
  simp

#check terminalStage7B3_incidence_inserted_vertex_sign
#print axioms terminalStage7B3_incidence_inserted_vertex_sign



/-!
## BL. Categorical homology from the proven integral cochain operators

This is deliberately built over the SAME `ModuleCat ℤ` cochain complexes
already defined in AW.  It introduces no changed coefficient ring and no
unproved cohomology assumption.  The exactness result is a general categorical
conversion of the existing signed integral exactness predicate.
-/

/-- An exact integral intermediate cochain sequence has zero categorical
    homology in the corresponding positive cardinality degree. -/
theorem terminalStage7B3_intermediateExact_isZero_homology
    (n : ℕ) (K : CutComplex n) (k : ℕ)
    (hex : terminalStage7B3_IntermediateExact n K k) :
    Limits.IsZero
      ((terminalStage7B3_intermediateCochainComplex n K).homology (k + 1)) := by
  classical
  let C := terminalStage7B3_intermediateCochainComplex n K
  have hrange :
      (terminalStage7B3_intermediateCoboundary n K k).range =
        (terminalStage7B3_intermediateCoboundary n K (k + 1)).ker := by
    apply Submodule.ext
    intro x
    constructor
    · rintro ⟨a, rfl⟩
      exact terminalStage7B3_intermediate_sq_zero_apply n K k a
    · intro hx
      obtain ⟨a, ha⟩ := hex x hx
      exact ⟨a, ha⟩
  apply (HomologicalComplex.exactAt_iff_isZero_homology C (k + 1)).mp
  change (C.sc (k + 1)).Exact
  apply (CategoryTheory.ShortComplex.moduleCat_exact_iff_range_eq_ker
    (C.sc (k + 1))).mpr
  -- The arrows in `sc` use choice-based predecessor and successor indices.
  have hp : (ComplexShape.up ℕ).prev (k + 1) = k := by
    apply ComplexShape.prev_eq'
    simp
  have hn : (ComplexShape.up ℕ).next (k + 1) = k + 1 + 1 := by
    apply ComplexShape.next_eq'
    simp
  change (ModuleCat.Hom.hom
      (C.d ((ComplexShape.up ℕ).prev (k + 1)) (k + 1))).range =
    (ModuleCat.Hom.hom
      (C.d (k + 1) ((ComplexShape.up ℕ).next (k + 1)))).ker
  rw [hp, hn]
  rw [terminalStage7B3_intermediateComplex_d_succ n K k,
    terminalStage7B3_intermediateComplex_d_succ n K (k + 1)]
  exact hrange

/-- The original Alexander-dual cochain complex is categorically acyclic
    in every positive degree except the edge-cochain degree. -/
theorem terminalStage7B3_original_intermediate_homology_isZero_except_edges
    (n : ℕ) (hn : n ≥ 4) (k : ℕ) (hk : k ≠ 1) :
    Limits.IsZero
      ((terminalStage7B3_intermediateCochainComplex n
        (mobiusDualComplex n)).homology (k + 1)) :=
  terminalStage7B3_intermediateExact_isZero_homology n
    (mobiusDualComplex n) k
    (terminalStage7B3_original_direct_exact_except_edges n hn k hk)

/-- The reduced degree-zero categorical homology of the terminal
    connected graph is zero, with the empty-face augmentation retained. -/
theorem terminalStage7B3_terminal_categorical_reducedHZero_isZero
    (n : ℕ) (hn : n ≥ 4) :
    Limits.IsZero
      ((terminalStage7B3_intermediateCochainComplex n
        (fourthSpokeAfter n hn Finset.univ)).homology 1) :=
  terminalStage7B3_intermediateExact_isZero_homology n
    (fourthSpokeAfter n hn Finset.univ) 0
    (terminalStage7B3_terminal_exact_reducedHZero n hn)

/-- The terminal 1-cochain group's coboundary is literally zero: there
    are no retained three-vertex faces.  This gives an honest categorical
    identification of H¹ with a quotient of the actual 1-cochain module. -/
theorem terminalStage7B3_terminal_edge_next_differential_zero
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B3_intermediateCoboundary n
      (fourthSpokeAfter n hn Finset.univ) 2 = 0 := by
  classical
  apply LinearMap.ext
  intro x
  exact terminalStage7B3_terminal_high_cochains_zero n hn 3 (by omega)
    (terminalStage7B3_intermediateCoboundary n
      (fourthSpokeAfter n hn Finset.univ) 2 x)

/-- This is the *categorical* H¹ computation for the real terminal
    simplicial graph.  The right-hand side is the very module in the B3
    target, not an arbitrary set of graph classes or a mod-two count. -/
noncomputable def terminalStage7B3_terminal_categoricalHOneIso
    (n : ℕ) (hn : n ≥ 4) :
    (terminalStage7B3_intermediateCochainComplex n
      (fourthSpokeAfter n hn Finset.univ)).homology 2 ≅
        terminalStage7B3_predictedTopModule n hn := by
  classical
  let K := fourthSpokeAfter n hn Finset.univ
  let C := terminalStage7B3_intermediateCochainComplex n K
  -- explicit indices: no choice-based prev/next inside the short complex
  let S := C.sc' 1 (1 + 1) (1 + 1 + 1)
  have hprv : (ComplexShape.up ℕ).prev (1 + 1) = 1 := by
    apply ComplexShape.prev_eq'
    simp
  have hnxt : (ComplexShape.up ℕ).next (1 + 1) = 1 + 1 + 1 := by
    apply ComplexShape.next_eq'
    simp
  have hg : S.g = 0 := by
    have hzero := terminalStage7B3_terminal_edge_next_differential_zero n hn
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_zero]
    change (ModuleCat.Hom.hom (C.d (1 + 1) (1 + 1 + 1))) = 0
    rw [terminalStage7B3_intermediateComplex_d_succ n K (1 + 1)]
    exact hzero
  let e := terminalStage7B3_terminalHOneQuotient_predictedFree n hn
  have hf : ModuleCat.Hom.hom S.f =
      terminalStage7B3_intermediateCoboundary n K 1 :=
    terminalStage7B3_intermediateComplex_d_succ n K 1
  have he :
      (ModuleCat.of ℤ (↥S.X₂ ⧸ (ModuleCat.Hom.hom S.f).range)) ≅
        terminalStage7B3_predictedTopModule n hn := by
    rw [hf]
    exact e.toModuleIso
  exact (HomologicalComplex.homologyIsoSc' C 1 (1 + 1) (1 + 1 + 1) hprv hnxt) ≪≫
    (S.asIsoHomologyι hg) ≪≫ S.moduleCatOpcyclesIso ≪≫ he

#check terminalStage7B3_intermediateExact_isZero_homology
#check terminalStage7B3_original_intermediate_homology_isZero_except_edges
#check terminalStage7B3_terminal_edge_next_differential_zero
#check terminalStage7B3_terminal_categoricalHOneIso
#print axioms terminalStage7B3_terminal_categoricalHOneIso


/-!
## BM. The augmented degree under the entire certified collapse chain

The positive-degree comparison does not cover the empty simplex.  Its
zero-cochain map has no kernel at any elementary collapse, so injectivity
of the augmentation can instead be transferred directly.
-/

/-- Injectivity of the empty-face differential propagates backwards over
    a *single genuine collapse*, including the integer signs. -/
theorem terminalStage7B3_oneStep_augmentation_injective
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (hafter : Function.Injective
      (terminalStage7B3_intermediateCoboundary n
        (collapsedComplex n K σ τ hp) 0)) :
    Function.Injective (terminalStage7B3_intermediateCoboundary n K 0) := by
  classical
  intro x y hxy
  have hcomm (a : terminalStage7B3_intermediateCochains n K 0) :
      terminalStage7B3_intermediateCoboundary n
        (collapsedComplex n K σ τ hp) 0
        (terminalStage7B3_collapseRestriction n K σ τ hp 0 a) =
      terminalStage7B3_collapseRestriction n K σ τ hp 1
        (terminalStage7B3_intermediateCoboundary n K 0 a) := by
    have h := congrArg
      (fun f : terminalStage7B3_intermediateCochains n K 0 →ₗ[ℤ]
        terminalStage7B3_intermediateCochains n
          (collapsedComplex n K σ τ hp) 1 => f a)
      (terminalStage7B3_collapseRestriction_commutes n K σ τ hp 0)
    simpa only [LinearMap.comp_apply] using h.symm
  have hrest : terminalStage7B3_collapseRestriction n K σ τ hp 0 x =
      terminalStage7B3_collapseRestriction n K σ τ hp 0 y := by
    apply hafter
    calc
      terminalStage7B3_intermediateCoboundary n
          (collapsedComplex n K σ τ hp) 0
          (terminalStage7B3_collapseRestriction n K σ τ hp 0 x) =
        terminalStage7B3_collapseRestriction n K σ τ hp 1
          (terminalStage7B3_intermediateCoboundary n K 0 x) := hcomm x
      _ = terminalStage7B3_collapseRestriction n K σ τ hp 1
            (terminalStage7B3_intermediateCoboundary n K 0 y) := by rw [hxy]
      _ = terminalStage7B3_intermediateCoboundary n
          (collapsedComplex n K σ τ hp) 0
          (terminalStage7B3_collapseRestriction n K σ τ hp 0 y) := (hcomm y).symm
  have hz : terminalStage7B3_collapseRestriction n K σ τ hp 0 (x - y) = 0 := by
    rw [map_sub, hrest, sub_self]
  have hxy0 := terminalStage7B3_collapse_kernel_zero_at_empty
    n K σ τ hp (x - y) hz
  exact sub_eq_zero.mp hxy0

/-- Injectivity of the original Alexander-dual augmentation, transferred
    from the actual terminal graph through EVERY certified collapse. -/
theorem terminalStage7B3_original_augmentation_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (terminalStage7B3_intermediateCoboundary n (mobiusDualComplex n) 0) := by
  apply terminalStage7B3_property_from_terminal_graph n hn
    (fun K => Function.Injective (terminalStage7B3_intermediateCoboundary n K 0))
  · intro K L hKL hL
    rcases hKL with ⟨σ, τ, hp, heq⟩
    subst L
    exact terminalStage7B3_oneStep_augmentation_injective n K σ τ hp hL
  · exact terminalStage7B3_terminal_augmentation_injective n hn

/-- Even the categorical empty-simplex homology group vanishes in the
    original Alexander dual.  This is a separate degree not handled by
    the positive-degree set quotient. -/
theorem terminalStage7B3_original_intermediate_empty_homology_isZero
    (n : ℕ) (hn : n ≥ 4) :
    Limits.IsZero
      ((terminalStage7B3_intermediateCochainComplex n
        (mobiusDualComplex n)).homology 0) := by
  classical
  let K := mobiusDualComplex n
  let C := terminalStage7B3_intermediateCochainComplex n K
  apply (HomologicalComplex.exactAt_iff_isZero_homology C 0).mp
  change (C.sc 0).Exact
  apply (CategoryTheory.ShortComplex.moduleCat_exact_iff_ker_sub_range
    (C.sc 0)).mpr
  intro x hx
  have hzero : terminalStage7B3_intermediateCoboundary n K 0 x = 0 := by
    have hx' := (LinearMap.mem_ker).mp hx
    have hnxt : (ComplexShape.up ℕ).next 0 = 1 := by
      apply ComplexShape.next_eq'
      simp
    change (ModuleCat.Hom.hom (C.d 0 ((ComplexShape.up ℕ).next 0))) x = 0 at hx'
    rw [hnxt, terminalStage7B3_intermediateComplex_d_succ n K 0] at hx'
    exact hx'
  have hx0 : x = 0 :=
    (terminalStage7B3_original_augmentation_injective n hn) hzero
  rw [hx0]
  exact Submodule.zero_mem _

#check terminalStage7B3_original_augmentation_injective
#check terminalStage7B3_original_intermediate_empty_homology_isZero
#print axioms terminalStage7B3_original_intermediate_empty_homology_isZero

/-!
The categorical computation above concerns the ACTUAL terminal `CochainComplex`.
To finish the original B3 theorem, the B1 `dualChainComplex` must still
be matched to the cardinality-reversed original intermediate cochain
complex, and each collapse map must be shown a categorical homology iso.
Neither of these is supplied by the existing set-level `Equiv`, so no
unconditional `terminalStage7B3_graphCohomology_proved` is declared here.
-/


/-!
## BN. Genuine integral *module* cohomology across an elementary collapse

The set equivalence in AY is not enough for `ModuleCat`.  We now construct
an honest ℤ-linear map on the submodule of cocycles, descend it to the
submodule quotient by coboundaries, and prove that the resulting map is
bijective using the integral lifting and boundary-reflection theorems
proved above.  Unlike the earlier set quotients, the quotients below
carry their actual ℤ-module structures.
-/

/-- Boundary map with its codomain restricted to **closed** cochains.
    The restriction is justified by the signed square-zero theorem. -/
noncomputable def terminalStage7B3_boundaryIntoClosed
    (n : ℕ) (K : CutComplex n) (k : ℕ) :
    terminalStage7B3_intermediateCochains n K k →ₗ[ℤ]
      ↥((terminalStage7B3_intermediateCoboundary n K (k + 1)).ker) :=
  (terminalStage7B3_intermediateCoboundary n K k).codRestrict
    (terminalStage7B3_intermediateCoboundary n K (k + 1)).ker
    (by
      intro a
      exact terminalStage7B3_intermediate_sq_zero_apply n K k a)

/-- Concrete integral cohomology in positive cardinality degree `k+1`:
    closed integer cochains divided by *genuine* integer coboundaries. -/
noncomputable abbrev terminalStage7B3_integralCohomology
    (n : ℕ) (K : CutComplex n) (k : ℕ) : Type :=
  ↥((terminalStage7B3_intermediateCoboundary n K (k + 1)).ker) ⧸
    (terminalStage7B3_boundaryIntoClosed n K k).range

/-- The restriction map from cocycles to cocycles is ℤ-linear. -/
noncomputable def terminalStage7B3_closedRestriction
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ) :
    ↥((terminalStage7B3_intermediateCoboundary n K (k + 1)).ker) →ₗ[ℤ]
      ↥((terminalStage7B3_intermediateCoboundary n
        (collapsedComplex n K σ τ hp) (k + 1)).ker) :=
  ((terminalStage7B3_collapseRestriction n K σ τ hp (k + 1)).comp
    (terminalStage7B3_intermediateCoboundary n K (k + 1)).ker.subtype).codRestrict
      (terminalStage7B3_intermediateCoboundary n
        (collapsedComplex n K σ τ hp) (k + 1)).ker
      (by
        intro x
        change
          terminalStage7B3_intermediateCoboundary n
            (collapsedComplex n K σ τ hp) (k + 1)
              (terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) x.1) = 0
        have h := congrArg
          (fun f : terminalStage7B3_intermediateCochains n K (k + 1) →ₗ[ℤ]
              terminalStage7B3_intermediateCochains n
                (collapsedComplex n K σ τ hp) (k + 2) => f x.1)
          (terminalStage7B3_collapseRestriction_commutes n K σ τ hp (k + 1))
        have hxzero :
            terminalStage7B3_intermediateCoboundary n K (k + 1) x.1 = 0 :=
          x.property
        simpa only [LinearMap.comp_apply, hxzero, map_zero] using h.symm)

/-- Crucial equality: restriction of an actual coboundary is the
    coboundary of the restricted integral cochain, inside `ker δ`. -/
theorem terminalStage7B3_closedRestriction_boundary
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ)
    (a : terminalStage7B3_intermediateCochains n K k) :
    terminalStage7B3_closedRestriction n K σ τ hp k
        (terminalStage7B3_boundaryIntoClosed n K k a) =
      terminalStage7B3_boundaryIntoClosed n
        (collapsedComplex n K σ τ hp) k
        (terminalStage7B3_collapseRestriction n K σ τ hp k a) := by
  apply Subtype.ext
  change
    terminalStage7B3_collapseRestriction n K σ τ hp (k + 1)
        (terminalStage7B3_intermediateCoboundary n K k a) =
      terminalStage7B3_intermediateCoboundary n
        (collapsedComplex n K σ τ hp) k
        (terminalStage7B3_collapseRestriction n K σ τ hp k a)
  have h := congrArg
    (fun f : terminalStage7B3_intermediateCochains n K k →ₗ[ℤ]
        terminalStage7B3_intermediateCochains n
          (collapsedComplex n K σ τ hp) (k + 1) => f a)
    (terminalStage7B3_collapseRestriction_commutes n K σ τ hp k)
  simpa only [LinearMap.comp_apply] using h

/-- The closed-cochain restriction preserves the actual boundary
    submodule; it therefore descends to integral cohomology. -/
noncomputable def terminalStage7B3_integralCohomologyRestriction
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ) :
    terminalStage7B3_integralCohomology n K k →ₗ[ℤ]
      terminalStage7B3_integralCohomology n
        (collapsedComplex n K σ τ hp) k :=
  (terminalStage7B3_boundaryIntoClosed n K k).range.mapQ
    (terminalStage7B3_boundaryIntoClosed n
      (collapsedComplex n K σ τ hp) k).range
    (terminalStage7B3_closedRestriction n K σ τ hp k)
    (by
      intro x hx
      obtain ⟨a, ha⟩ := hx
      rw [← ha]
      exact ⟨terminalStage7B3_collapseRestriction n K σ τ hp k a,
        (terminalStage7B3_closedRestriction_boundary n K σ τ hp k a).symm⟩)

/-- Restriction is injective on the ℤ-modules of positive-degree
    integral cohomology classes, not only on a setoid quotient. -/
theorem terminalStage7B3_integralCohomologyRestriction_injective
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ) :
    Function.Injective
      (terminalStage7B3_integralCohomologyRestriction n K σ τ hp k) := by
  classical
  intro q r hqr
  revert hqr
  refine Quotient.inductionOn₂ q r ?_
  intro x y hxy
  apply (Submodule.Quotient.eq _).2
  have hdown :
      terminalStage7B3_closedRestriction n K σ τ hp k x -
        terminalStage7B3_closedRestriction n K σ τ hp k y ∈
          (terminalStage7B3_boundaryIntoClosed n
            (collapsedComplex n K σ τ hp) k).range := by
    have hxy' :
        (Quotient.mk _ (terminalStage7B3_closedRestriction n K σ τ hp k x) :
          terminalStage7B3_integralCohomology n
            (collapsedComplex n K σ τ hp) k) =
        (Quotient.mk _ (terminalStage7B3_closedRestriction n K σ τ hp k y) :
          terminalStage7B3_integralCohomology n
            (collapsedComplex n K σ τ hp) k) := by
      change
        (terminalStage7B3_integralCohomologyRestriction n K σ τ hp k)
            (Quotient.mk _ x) =
          (terminalStage7B3_integralCohomologyRestriction n K σ τ hp k)
            (Quotient.mk _ y) at hxy
      simp only [terminalStage7B3_integralCohomologyRestriction] at hxy
      exact hxy
    exact (Submodule.Quotient.eq _).mp hxy'
  obtain ⟨a, ha⟩ := hdown
  have ha' :
      terminalStage7B3_intermediateCoboundary n
          (collapsedComplex n K σ τ hp) k a =
        terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) x.1 -
        terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) y.1 := by
    have hv := congrArg Subtype.val ha
    change terminalStage7B3_intermediateCoboundary n
        (collapsedComplex n K σ τ hp) k a =
      terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) x.1 -
        terminalStage7B3_collapseRestriction n K σ τ hp (k + 1) y.1 at hv
    exact hv
  obtain ⟨b, hb⟩ :=
    (terminalStage7B3_oneStep_cohomologous_unconditional
      n K σ τ hp k x.1 y.1 x.property y.property).mpr ⟨a, ha'⟩
  exact ⟨b, Subtype.ext hb⟩

/-- Every integral class downstairs has a closed integer lift upstairs. -/
theorem terminalStage7B3_integralCohomologyRestriction_surjective
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ) :
    Function.Surjective
      (terminalStage7B3_integralCohomologyRestriction n K σ τ hp k) := by
  classical
  intro q
  refine Quotient.inductionOn q ?_
  intro y
  obtain ⟨x, hx, hrest⟩ :=
    terminalStage7B3_oneStep_cocycle_lift_unconditional
      n K σ τ hp k y.1 y.property
  let z : ↥(terminalStage7B3_intermediateCoboundary n K (k + 1)).ker :=
    ⟨x, by
      change terminalStage7B3_intermediateCoboundary n K (k + 1) x = 0
      exact hx⟩
  refine ⟨Quotient.mk _ z, ?_⟩
  have hz : terminalStage7B3_closedRestriction n K σ τ hp k z = y := by
    apply Subtype.ext
    exact hrest
  have hq := congrArg
    (fun v : ↥((terminalStage7B3_intermediateCoboundary n
        (collapsedComplex n K σ τ hp) (k + 1)).ker) =>
      (Quotient.mk _ v :
        terminalStage7B3_integralCohomology n
          (collapsedComplex n K σ τ hp) k)) hz
  simp only [terminalStage7B3_integralCohomologyRestriction]
  exact hq

/-- Each elementary simplicial collapse induces a genuine ℤ-linear
    isomorphism of cohomology modules in every positive cardinality degree. -/
noncomputable def terminalStage7B3_oneStepIntegralCohomologyEquiv
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) (k : ℕ) :
    terminalStage7B3_integralCohomology n K k ≃ₗ[ℤ]
      terminalStage7B3_integralCohomology n
        (collapsedComplex n K σ τ hp) k :=
  LinearEquiv.ofBijective
    (terminalStage7B3_integralCohomologyRestriction n K σ τ hp k)
    ⟨terminalStage7B3_integralCohomologyRestriction_injective n K σ τ hp k,
     terminalStage7B3_integralCohomologyRestriction_surjective n K σ τ hp k⟩

/-- Propositionally construct a *linear* equivalence along the actual
    certified collapse chain.  Induction is in Prop, so there is no
    elimination of the transitive-closure proof into Type. -/
theorem terminalStage7B3_integralCohomologyEquivAlongCollapses_nonempty
    (n : ℕ) (k : ℕ) {K L : CutComplex n}
    (h : Relation.ReflTransGen (OneStepCollapse n) K L) :
    Nonempty (terminalStage7B3_integralCohomology n K k ≃ₗ[ℤ]
      terminalStage7B3_integralCohomology n L k) := by
  apply terminalStage7B3_property_backward_along_collapses n
    (fun M => Nonempty (terminalStage7B3_integralCohomology n M k ≃ₗ[ℤ]
      terminalStage7B3_integralCohomology n L k))
    (by
      intro A B hAB hB
      obtain ⟨e⟩ := hB
      rcases hAB with ⟨σ, τ, hp, heq⟩
      subst B
      exact ⟨(terminalStage7B3_oneStepIntegralCohomologyEquiv
        n A σ τ hp k).trans e⟩)
    K L h
  exact ⟨LinearEquiv.refl ℤ _⟩

/-- An unconditional ℤ-module isomorphism of actual integral classes
    between the original Alexander dual and its terminal graph. -/
noncomputable def terminalStage7B3_integralDualGraphEquiv
    (n : ℕ) (hn : n ≥ 4) (k : ℕ) :
    terminalStage7B3_integralCohomology n (mobiusDualComplex n) k ≃ₗ[ℤ]
      terminalStage7B3_integralCohomology n
        (fourthSpokeAfter n hn Finset.univ) k :=
  Classical.choice
    (terminalStage7B3_integralCohomologyEquivAlongCollapses_nonempty
      n k (fifthStage_dual_to_graph_chain n hn))

#check terminalStage7B3_oneStepIntegralCohomologyEquiv
#check terminalStage7B3_integralDualGraphEquiv
#print axioms terminalStage7B3_integralDualGraphEquiv


/-!
## BO. Genuine category-level H¹ of the initial Alexander dual

The cohomology modules in BN are no longer mere quotient sets.  They can be
compared with the Mathlib homology object via the standard short-complex
left-homology model: `ker g / range (f : X₁ → ker g)`.
-/

/-- Comparison of our explicit quotient of actual closed cochains and
    actual boundaries with the categorical `homology` object at degree k+1.
    This uses Mathlib's explicit `ShortComplex.moduleCatHomologyIso`. -/
noncomputable def terminalStage7B3_quotEquiv_of_eq
    {R : Type*} [CommRing R]
    {A B Cc : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup Cc] [Module R Cc]
    (f f' : A →ₗ[R] B) (g g' : B →ₗ[R] Cc) (hf : f = f') (hg : g = g')
    (h1 : ∀ a, f a ∈ LinearMap.ker g) (h2 : ∀ a, f' a ∈ LinearMap.ker g') :
    (↥(LinearMap.ker g) ⧸ (LinearMap.codRestrict (LinearMap.ker g) f h1).range)
      ≃ₗ[R] (↥(LinearMap.ker g') ⧸ (LinearMap.codRestrict (LinearMap.ker g') f' h2).range) := by
  subst hf; subst hg; exact LinearEquiv.refl _ _

noncomputable def terminalStage7B3_integralCohomology_categoryIso
    (n : ℕ) (K : CutComplex n) (k : ℕ) :
    (terminalStage7B3_intermediateCochainComplex n K).homology (k + 1) ≅
      ModuleCat.of ℤ (terminalStage7B3_integralCohomology n K k) := by
  classical
  let C := terminalStage7B3_intermediateCochainComplex n K
  let S := C.sc' k (k + 1) (k + 1 + 1)
  have hp : (ComplexShape.up ℕ).prev (k + 1) = k := by
    apply ComplexShape.prev_eq'
    simp
  have hn : (ComplexShape.up ℕ).next (k + 1) = k + 1 + 1 := by
    apply ComplexShape.next_eq'
    simp
  have hf : ModuleCat.Hom.hom S.f = terminalStage7B3_intermediateCoboundary n K k :=
    terminalStage7B3_intermediateComplex_d_succ n K k
  have hg : ModuleCat.Hom.hom S.g = terminalStage7B3_intermediateCoboundary n K (k + 1) :=
    terminalStage7B3_intermediateComplex_d_succ n K (k + 1)
  have h1 : ∀ a, (ModuleCat.Hom.hom S.f) a ∈ LinearMap.ker (ModuleCat.Hom.hom S.g) := by
    intro a
    rw [LinearMap.mem_ker, ← ModuleCat.comp_apply (f := S.f) (g := S.g), S.zero]
    simp
  have h2 : ∀ a, (terminalStage7B3_intermediateCoboundary n K k) a ∈
      LinearMap.ker (terminalStage7B3_intermediateCoboundary n K (k + 1)) := by
    intro a
    exact terminalStage7B3_intermediate_sq_zero_apply n K k a
  let q := terminalStage7B3_quotEquiv_of_eq
    (ModuleCat.Hom.hom S.f) (terminalStage7B3_intermediateCoboundary n K k)
    (ModuleCat.Hom.hom S.g) (terminalStage7B3_intermediateCoboundary n K (k + 1))
    hf hg h1 h2
  exact (HomologicalComplex.homologyIsoSc' C k (k + 1) (k + 1 + 1) hp hn) ≪≫
    S.moduleCatHomologyIso ≪≫ q.toModuleIso

/-- The original Alexander-dual's categorical positive-degree homology
    in the edge degree is the predicted free ℤ-module.  Every part of the
    comparison comes from actual signed differentials and the genuine
    certified elementary collapse chain. -/
noncomputable def terminalStage7B3_original_intermediate_categoricalHOneIso
    (n : ℕ) (hn : n ≥ 4) :
    (terminalStage7B3_intermediateCochainComplex n
      (mobiusDualComplex n)).homology 2 ≅
        terminalStage7B3_predictedTopModule n hn :=
  (terminalStage7B3_integralCohomology_categoryIso n
    (mobiusDualComplex n) 1) ≪≫
  (terminalStage7B3_integralDualGraphEquiv n hn 1).toModuleIso ≪≫
  (terminalStage7B3_integralCohomology_categoryIso n
    (fourthSpokeAfter n hn Finset.univ) 1).symm ≪≫
  terminalStage7B3_terminal_categoricalHOneIso n hn

#check terminalStage7B3_integralCohomology_categoryIso
#check terminalStage7B3_original_intermediate_categoricalHOneIso
#print axioms terminalStage7B3_original_intermediate_categoricalHOneIso


/-!
## BP. Exact comparison of the B1 insertion and intermediate deletion signs

This is the missing *matrix identity*, not merely a basis reindexing.  The
B1 standard coboundary inserts a new vertex into a smaller simplex, whereas
the intermediate differential deletes a vertex from a larger simplex.  For
simplices whose cardinalities differ by one, these two descriptions enumerate
exactly the same signed incidences.  The following statement keeps the full
integer signs, so no rank or field simplification is involved.
-/

/-- For any two finite vertex sets in adjacent cardinalities, signed
    insertion and signed deletion count the same incidences over ℤ. -/
theorem terminalStage7B3_signed_insert_delete_sum
    (n : ℕ) (s t : Finset (Vertex n))
    (_hcard : s.card + 1 = t.card) :
    (∑ w ∈ Finset.univ \ s,
        if insert w s = t then terminalStage7IncidenceSign n s w else 0) =
      ∑ w ∈ t,
        if t.erase w = s then terminalStage7IncidenceSign n t w else 0 := by
  classical
  have hsets :
      (Finset.univ \ s).filter (fun w => insert w s = t) =
        t.filter (fun w => t.erase w = s) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hnot, hins⟩
      constructor
      · rw [← hins]
        simp
      · rw [← hins]
        simp [hnot]
    · rintro ⟨hmem, herase⟩
      have hnot : w ∉ s := by
        rw [← herase]
        simp
      refine ⟨hnot, ?_⟩
      calc
        insert w s = insert w (t.erase w) := by rw [herase]
        _ = t := Finset.insert_erase hmem
  calc
    (∑ w ∈ Finset.univ \ s,
        if insert w s = t then terminalStage7IncidenceSign n s w else 0) =
      ∑ w ∈ (Finset.univ \ s).filter (fun w => insert w s = t),
        terminalStage7IncidenceSign n s w := by
          simp only [Finset.sum_filter]
    _ = ∑ w ∈ t.filter (fun w => t.erase w = s),
          terminalStage7IncidenceSign n t w := by
          rw [hsets]
          apply Finset.sum_congr rfl
          intro w hw
          have hw' : w ∈ (Finset.univ \ s).filter
              (fun z => insert z s = t) := by rw [hsets]; exact hw
          have hins : insert w s = t := (Finset.mem_filter.mp hw').2
          rw [← hins]
          exact (terminalStage7B3_incidence_inserted_vertex_sign n s w).symm
    _ = _ := by simp only [Finset.sum_filter]

/-- The coefficient of a B1 coface equals the coefficient of the
    corresponding intermediate coface, with no extra orientation factor. -/
theorem terminalStage7B3_B1_intermediate_generator_coefficient
    (n d : ℕ) (hd : d + 1 ≤ 2 * n)
    (s : terminalStage7DualIndex n (d + 1))
    (t : terminalStage7DualIndex n d) :
    (terminalStage7StandardCofaceGenerator n d s) t =
      terminalStage7B3_intermediateIncidenceCoeff n
        (mobiusDualComplex n) (2 * n - (d + 1))
        (terminalStage7B3_dualIntermediateIndexEquiv n (d + 1) hd s)
        (⟨t.1, (by
            have ht := t.property.1
            omega), t.property.2⟩ :
          terminalStage7B3_intermediateFaceIndex n (mobiusDualComplex n)
            ((2 * n - (d + 1)) + 1)) := by
  classical
  rw [terminalStage7StandardCofaceGenerator_coeff]
  change (∑ w ∈ (Finset.univ \ s.1).attach,
      if insert w.1 s.1 = t.1 then terminalStage7IncidenceSign n s.1 w.1
      else 0) =
    ∑ w ∈ t.1,
      if t.1.erase w = s.1 then terminalStage7IncidenceSign n t.1 w
      else 0
  have hcard : s.1.card + 1 = t.1.card := by
    have hs := s.property.1
    have ht := t.property.1
    omega
  have hsum := terminalStage7B3_signed_insert_delete_sum n s.1 t.1 hcard
  rw [← Finset.sum_attach] at hsum
  exact hsum

#check terminalStage7B3_signed_insert_delete_sum
#check terminalStage7B3_B1_intermediate_generator_coefficient
#print axioms terminalStage7B3_B1_intermediate_generator_coefficient


/-!
## Historical checkpoint preceding sections BQ–BT

BL–BP supplied integral module cohomology and categorical H¹. Sections
BQ–BT below add the missing signed short-complex comparison, boundary
cases and the unconditional theorem *candidate*. The final claim must be
Lean-kernel checked before B3 can be marked formally complete.
-/

/-!
## BQ. The B1 / ordinary-cardinality differential square

The previous coefficient lemma had a subtraction-indexed codomain.  Here
we use a balanced index equation `d + k = 2*n`; this avoids any casts
between `2*n - (d+1) + 1` and `2*n-d`.  It is the right interface for a
short-complex comparison at three successive degrees.
-/

/-- B1 basis in complementary degree d, reindexed by ordinary face
    cardinality k under the explicit equation d+k=2n. -/
noncomputable def terminalStage7B3_balancedFaceIndexEquiv
    (n d k : ℕ) (h : d + k = 2 * n) :
    terminalStage7DualIndex n d ≃
      terminalStage7B3_intermediateFaceIndex n (mobiusDualComplex n) k where
  toFun s := ⟨s.1, (by
    have hs := s.property.1
    omega), s.property.2⟩
  invFun s := ⟨s.1, (by
    have hs := s.property.1
    omega), s.property.2⟩
  left_inv := by
    intro s
    apply Subtype.ext
    rfl
  right_inv := by
    intro s
    apply Subtype.ext
    rfl

noncomputable def terminalStage7B3_balancedCochainsLinearEquiv
    (n d k : ℕ) (h : d + k = 2 * n) :
    terminalStage7DualCochains n d ≃ₗ[ℤ]
      terminalStage7B3_intermediateCochains n (mobiusDualComplex n) k :=
  Finsupp.domLCongr (terminalStage7B3_balancedFaceIndexEquiv n d k h)

/-- Entrywise equality of the two differential matrices with balanced
    indices.  Both sides are actual, integer-valued incidence coefficients. -/
theorem terminalStage7B3_balanced_generator_coefficient
    (n d k : ℕ) (h : (d + 1) + k = 2 * n)
    (s : terminalStage7DualIndex n (d + 1))
    (t : terminalStage7B3_intermediateFaceIndex n
      (mobiusDualComplex n) (k + 1)) :
    (terminalStage7StandardCofaceGenerator n d s)
      ((terminalStage7B3_balancedFaceIndexEquiv n d (k + 1)
        (by omega)).symm t) =
      terminalStage7B3_intermediateIncidenceCoeff n
        (mobiusDualComplex n) k
        (terminalStage7B3_balancedFaceIndexEquiv n (d + 1) k h s) t := by
  classical
  rw [terminalStage7StandardCofaceGenerator_coeff]
  change (∑ w ∈ (Finset.univ \ s.1).attach,
      if insert w.1 s.1 = t.1 then terminalStage7IncidenceSign n s.1 w.1
      else 0) =
    ∑ w ∈ t.1,
      if t.1.erase w = s.1 then terminalStage7IncidenceSign n t.1 w
      else 0
  have hcard : s.1.card + 1 = t.1.card := by
    have hs := s.property.1
    have ht := t.property.1
    omega
  have hsum := terminalStage7B3_signed_insert_delete_sum n s.1 t.1 hcard
  rw [← Finset.sum_attach] at hsum
  exact hsum

/-- Genuine ℤ-linear commutation of the independently defined B1
    standard coboundary with the ordinary-cardinality intermediate
    coboundary, with NO extra sign or degree hypothesis. -/
theorem terminalStage7B3_balanced_differential_commutes
    (n d k : ℕ) (h : (d + 1) + k = 2 * n) :
    (terminalStage7B3_balancedCochainsLinearEquiv n d (k + 1)
        (by omega)).toLinearMap.comp (terminalStage7StandardCoboundary n d) =
      (terminalStage7B3_intermediateCoboundary n (mobiusDualComplex n) k).comp
        (terminalStage7B3_balancedCochainsLinearEquiv n (d + 1) k h).toLinearMap := by
  classical
  apply Finsupp.lhom_ext
  intro s a
  apply Finsupp.ext
  intro t
  change
    ((terminalStage7B3_balancedCochainsLinearEquiv n d (k + 1)
      (by omega))
      (terminalStage7StandardCoboundary n d (Finsupp.single s a))) t =
    (terminalStage7B3_intermediateCoboundary n (mobiusDualComplex n) k
      ((terminalStage7B3_balancedCochainsLinearEquiv n (d + 1) k h)
        (Finsupp.single s a))) t
  have hcoeff := congrArg (fun z : ℤ => a * z)
    (terminalStage7B3_balanced_generator_coefficient n d k h s t)
  simpa only [terminalStage7B3_balancedCochainsLinearEquiv,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply,
    Finsupp.equivMapDomain_single,
    Finsupp.domLCongr_single, terminalStage7StandardCoboundary_single,
    Finsupp.smul_apply, smul_eq_mul,
    terminalStage7B3_intermediateCoboundary_single_coeff,
    Equiv.symm_apply_apply] using hcoeff

#check terminalStage7B3_balancedFaceIndexEquiv
#check terminalStage7B3_balanced_differential_commutes
#print axioms terminalStage7B3_balanced_differential_commutes


/-!
## BR. Three-term categorical comparison for complementary degrees

At d+k=2n with 1≤d and 1≤k, the triple of dual cochain groups
(D_{d+1} → D_d → D_{d-1}) is isomorphic, as a short complex, to the
ordinary-cardinality triple (C_{k-1} → C_k → C_{k+1}).  The two commuting
squares use exactly the integral coefficient comparison from BQ.
-/

/-- A genuine isomorphism of the B1 and intermediate *three-term*
    `ModuleCat ℤ` short complexes in complementary positive degrees. -/
noncomputable def terminalStage7B3_balancedShortComplexIso
    (n : ℕ) (hn : n ≥ 4) (d k : ℕ)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hdk : d + k = 2 * n) :
    (terminalStage7B3_dualChainComplex n hn).sc d ≅
      (terminalStage7B3_intermediateCochainComplex n
        (mobiusDualComplex n)).sc k := by
  classical
  cases d with
  | zero => omega
  | succ d =>
    cases k with
    | zero => omega
    | succ k =>
      let D := terminalStage7B3_dualChainComplex n hn
      let C := terminalStage7B3_intermediateCochainComplex n (mobiusDualComplex n)
      let e₁ := terminalStage7B3_balancedCochainsLinearEquiv
        n (d + 1 + 1) k (by omega)
      let e₂ := terminalStage7B3_balancedCochainsLinearEquiv
        n (d + 1) (k + 1) hdk
      let e₃ := terminalStage7B3_balancedCochainsLinearEquiv
        n d (k + 1 + 1) (by omega)
      have hdprev : (ComplexShape.down ℕ).prev (d + 1) = d + 1 + 1 := by
        apply ComplexShape.prev_eq'
        simp
      have hdnext : (ComplexShape.down ℕ).next (d + 1) = d := by
        apply ComplexShape.next_eq'
        simp
      have hkprev : (ComplexShape.up ℕ).prev (k + 1) = k := by
        apply ComplexShape.prev_eq'
        simp
      have hknext : (ComplexShape.up ℕ).next (k + 1) = k + 1 + 1 := by
        apply ComplexShape.next_eq'
        simp
      -- Work with explicit-index short complexes: no choice-based prev/next.
      let mid : D.sc' (d + 1 + 1) (d + 1) d ≅ C.sc' k (k + 1) (k + 1 + 1) :=
        CategoryTheory.ShortComplex.isoMk
          e₁.toModuleIso e₂.toModuleIso e₃.toModuleIso
          (by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            change (ModuleCat.Hom.hom (C.d k (k + 1))) (e₁ x) =
              e₂ ((ModuleCat.Hom.hom (D.d (d + 1 + 1) (d + 1))) x)
            rw [terminalStage7B3_intermediateComplex_d_succ n (mobiusDualComplex n) k,
              terminalStage7B3_dualComplex_d_succ n hn (d + 1)]
            exact (LinearMap.congr_fun
              (terminalStage7B3_balanced_differential_commutes
                n (d + 1) k (by omega)) x).symm)
          (by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            change (ModuleCat.Hom.hom (C.d (k + 1) (k + 1 + 1))) (e₂ x) =
              e₃ ((ModuleCat.Hom.hom (D.d (d + 1) d)) x)
            rw [terminalStage7B3_intermediateComplex_d_succ n (mobiusDualComplex n) (k + 1),
              terminalStage7B3_dualComplex_d_succ n hn d]
            exact (LinearMap.congr_fun
              (terminalStage7B3_balanced_differential_commutes
                n d (k + 1) (by omega)) x).symm)
      exact (HomologicalComplex.isoSc' D (d + 1 + 1) (d + 1) d hdprev hdnext) ≪≫ mid ≪≫
        (HomologicalComplex.isoSc' C k (k + 1) (k + 1 + 1) hkprev hknext).symm

/-- The complementary-degree B1/ordinary-cardinality comparison on the
    ACTUAL categorical homology objects, not merely finite matrices. -/
noncomputable def terminalStage7B3_balancedHomologyIso
    (n : ℕ) (hn : n ≥ 4) (d k : ℕ)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hdk : d + k = 2 * n) :
    (terminalStage7B3_dualChainComplex n hn).homology d ≅
      (terminalStage7B3_intermediateCochainComplex n
        (mobiusDualComplex n)).homology k :=
  CategoryTheory.ShortComplex.homologyMapIso
    (terminalStage7B3_balancedShortComplexIso n hn d k hd hk hdk)

/-- The desired top-degree categorical B1 isomorphism, composed all
    the way to the free integral module of non-tree edges. -/
noncomputable def terminalStage7B3_B1_topHomologyIso
    (n : ℕ) (hn : n ≥ 4) :
    (terminalStage7B3_dualChainComplex n hn).homology (2 * n - 2) ≅
      terminalStage7B3_predictedTopModule n hn :=
  (terminalStage7B3_balancedHomologyIso n hn (2 * n - 2) 2
    (by omega) (by omega) (by omega)) ≪≫
      terminalStage7B3_original_intermediate_categoricalHOneIso n hn

/-- Vanishing of B1 categorical homology in every interior complementary
    degree other than the 2-face (edge-cochain) degree. -/
theorem terminalStage7B3_B1_homology_isZero_interior
    (n : ℕ) (hn : n ≥ 4) (d k : ℕ)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hdk : d + k = 2 * n)
    (hnot : d ≠ 2 * n - 2) :
    Limits.IsZero ((terminalStage7B3_dualChainComplex n hn).homology d) := by
  have hknot : k - 1 ≠ 1 := by
    intro heq
    have : k = 2 := by omega
    apply hnot
    omega
  have hzero : Limits.IsZero
      ((terminalStage7B3_intermediateCochainComplex n
        (mobiusDualComplex n)).homology k) := by
    have hkdegree : k - 1 + 1 = k := Nat.sub_add_cancel hk
    simpa only [hkdegree] using
      (terminalStage7B3_original_intermediate_homology_isZero_except_edges
        n hn (k - 1) hknot)
  exact Limits.IsZero.of_iso hzero
    (terminalStage7B3_balancedHomologyIso n hn d k hd hk hdk)

#check terminalStage7B3_balancedShortComplexIso
#check terminalStage7B3_balancedHomologyIso
#check terminalStage7B3_B1_topHomologyIso
#check terminalStage7B3_B1_homology_isZero_interior
#print axioms terminalStage7B3_B1_topHomologyIso



/-!
## BS. Closing ALL endpoint and out-of-range degrees of B1

The balanced three-term complex isomorphism applies in the interior
`1 ≤ d` and `1 ≤ 2*n-d`.  The endpoints are not swept under a hidden
index convention: they are proved separately below.

* d = 0: the B1 dual middle cochain group is literally zero.
* d > 2*n: no face has negative cardinality, so the group is zero.
* d = 2*n: the empty-face B1 differential corresponds to the proven
  injective, augmented empty-face differential of the original dual.
* 1 ≤ d < 2*n: the balanced short-complex iso from BR applies.
-/

/-- Any degree whose B1 cochain group is trivial has zero categorical
    homology, regardless of either neighboring differential. -/
theorem terminalStage7B3_B1_isZero_homology_of_zero_cochains
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (hzero : ∀ c : terminalStage7DualCochains n d, c = 0) :
    Limits.IsZero
      ((terminalStage7B3_dualChainComplex n hn).homology d) := by
  classical
  let C := terminalStage7B3_dualChainComplex n hn
  let : Subsingleton (terminalStage7DualCochains n d) :=
    ⟨by intro x y; rw [hzero x, hzero y]⟩
  have hmiddle : Limits.IsZero (C.sc d).X₂ := by
    change Limits.IsZero (ModuleCat.of ℤ (terminalStage7DualCochains n d))
    exact ModuleCat.isZero_of_subsingleton _
  exact CategoryTheory.ShortComplex.isZero_homology_of_isZero_X₂
    (C.sc d) hmiddle

/-- The first B1 cochain group vanishes for n≥4, hence so does its
    categorical homology in degree zero. -/
theorem terminalStage7B3_B1_homology_isZero_zero
    (n : ℕ) (hn : n ≥ 4) :
    Limits.IsZero
      ((terminalStage7B3_dualChainComplex n hn).homology 0) := by
  apply terminalStage7B3_B1_isZero_homology_of_zero_cochains n hn 0
  exact terminalStage7B3_dualCochains_zero_below n hn 0 (by omega)

/-- High complementary degrees are zero, including degrees outside the
    finite vertex range; no unproved truncation axiom is needed. -/
theorem terminalStage7B3_B1_homology_isZero_above
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) (hd : 2 * n < d) :
    Limits.IsZero
      ((terminalStage7B3_dualChainComplex n hn).homology d) := by
  apply terminalStage7B3_B1_isZero_homology_of_zero_cochains n hn d
  exact terminalStage7B3_dualCochains_zero_above n d hd

/-- The first differential in the standard B1 dual chain complex is
    injective in the empty-face degree.  This uses the REAL augmented
    differential of the initial dual and the proved B1/intermediate
    incidence-matrix comparison. -/
theorem terminalStage7B3_B1_augmentation_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective (terminalStage7StandardCoboundary n (2 * n - 1)) := by
  classical
  let e₀ := terminalStage7B3_balancedCochainsLinearEquiv
    n ((2 * n - 1) + 1) 0 (by omega)
  let e₁ := terminalStage7B3_balancedCochainsLinearEquiv
    n (2 * n - 1) 1 (by omega)
  have hcomm (z : terminalStage7DualCochains n ((2 * n - 1) + 1)) :
      e₁ (terminalStage7StandardCoboundary n (2 * n - 1) z) =
        terminalStage7B3_intermediateCoboundary n
          (mobiusDualComplex n) 0 (e₀ z) := by
    have h := congrArg
      (fun f : terminalStage7DualCochains n ((2 * n - 1) + 1) →ₗ[ℤ]
        terminalStage7B3_intermediateCochains n (mobiusDualComplex n) 1 => f z)
      (terminalStage7B3_balanced_differential_commutes
        n (2 * n - 1) 0 (by omega))
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using h
  intro x y hxy
  apply e₀.injective
  apply terminalStage7B3_original_augmentation_injective n hn
  calc
    terminalStage7B3_intermediateCoboundary n
        (mobiusDualComplex n) 0 (e₀ x) =
      e₁ (terminalStage7StandardCoboundary n (2 * n - 1) x) :=
        (hcomm x).symm
    _ = e₁ (terminalStage7StandardCoboundary n (2 * n - 1) y) := by
      rw [hxy]
    _ = terminalStage7B3_intermediateCoboundary n
        (mobiusDualComplex n) 0 (e₀ y) := hcomm y

/-- The highest B1 complementary degree is the augmented empty-face
    cochain degree.  Its kernel vanishes because the augmentation is
    injective; the categorical homology therefore vanishes. -/
theorem terminalStage7B3_B1_homology_isZero_augmentation
    (n : ℕ) (hn : n ≥ 4) :
    Limits.IsZero
      ((terminalStage7B3_dualChainComplex n hn).homology (2 * n)) := by
  have hdegree : 2 * n = (2 * n - 1) + 1 := by omega
  rw [hdegree]
  classical
  let C := terminalStage7B3_dualChainComplex n hn
  apply (HomologicalComplex.exactAt_iff_isZero_homology C ((2 * n - 1) + 1)).mp
  change (C.sc ((2 * n - 1) + 1)).Exact
  apply (CategoryTheory.ShortComplex.moduleCat_exact_iff_ker_sub_range
    (C.sc ((2 * n - 1) + 1))).mpr
  intro x hx
  have hzero : terminalStage7StandardCoboundary n (2 * n - 1) x = 0 := by
    have hx' := (LinearMap.mem_ker).mp hx
    -- `next` is a choice-based index, not definitionally `Nat.pred`.
    -- Identify its value before applying `ChainComplex.of_d`.
    have hnext : (ComplexShape.down ℕ).next ((2 * n - 1) + 1) =
        2 * n - 1 := by
      apply ComplexShape.next_eq'
      simp
    change (ModuleCat.Hom.hom
      (ChainComplex.of.d (terminalStage7B3_dualModule n)
        (terminalStage7B3_dualModuleBoundary n)
        ((2 * n - 1) + 1)
        ((ComplexShape.down ℕ).next ((2 * n - 1) + 1)))) x = 0 at hx'
    rw [hnext, ChainComplex.of_d] at hx'
    simpa only [ModuleCat.hom_ofHom, terminalStage7B3_dualModuleBoundary] using hx'
  have hx0 : x = 0 :=
    (terminalStage7B3_B1_augmentation_injective n hn) hzero
  rw [hx0]
  exact Submodule.zero_mem _

/-- THE FULL B1 VANISHING THEOREM, including BOTH endpoints and every
    degree outside the finite vertex range.  The only excluded degree
    is exactly the predicted top degree 2*n-2. -/
theorem terminalStage7B3_B1_homology_vanishing
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) (hd : d ≠ 2 * n - 2) :
    Limits.IsZero
      ((terminalStage7B3_dualChainComplex n hn).homology d) := by
  by_cases hzero : d = 0
  · subst d
    exact terminalStage7B3_B1_homology_isZero_zero n hn
  by_cases habove : 2 * n < d
  · exact terminalStage7B3_B1_homology_isZero_above n hn d habove
  by_cases hmax : d = 2 * n
  · subst d
    exact terminalStage7B3_B1_homology_isZero_augmentation n hn
  let k := 2 * n - d
  have hdpos : 1 ≤ d := by omega
  have hkpos : 1 ≤ k := by dsimp [k]; omega
  have hbalanced : d + k = 2 * n := by dsimp [k]; omega
  exact terminalStage7B3_B1_homology_isZero_interior
    n hn d k hdpos hkpos hbalanced hd

/-!
## BT. The complete unconditional B3 computation (build candidate)

No assumptions beyond n≥4 are used.  `vanishing` is established in every
natural-number degree by BS, and `topIso` is obtained from the categorical
B1/intermediate comparison, integral elementary-collapse invariance, and
the computed free module of non-tree edges.

The following declarations MUST still be checked by the actual Lean kernel:
this authoring environment has no Lean/lake executable. A text file
containing the theorem is not proof verification until compilation succeeds.
-/

noncomputable def terminalStage7B3_graphCohomology_proved
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B3_DualCohomologyComputation n hn := {
  vanishing := terminalStage7B3_B1_homology_vanishing n hn
  topIso := terminalStage7B3_B1_topHomologyIso n hn
}

#check terminalStage7B3_B1_augmentation_injective
#check terminalStage7B3_B1_homology_vanishing
#check terminalStage7B3_B1_topHomologyIso
#check terminalStage7B3_graphCohomology_proved
#print axioms terminalStage7B3_graphCohomology_proved

/-- As a corollary, the actual original cut complex has its predicted
    top integral homology module. -/
noncomputable def terminalStage7B3_final_topCutHomologyIso
    (n : ℕ) (hn : n ≥ 4) :
    (terminalStage7B2C_presentChainComplex n hn).homology (2 * n - 3) ≅
      terminalStage7B3_predictedTopModule n hn :=
  by
    have hdegree : 2 * n - 3 + 1 = 2 * n - 2 := by omega
    exact terminalStage7B3_cutHomologyDualIso n hn (2 * n - 3) ≪≫
      (by
        rw [hdegree]
        exact terminalStage7B3_B1_topHomologyIso n hn)

/-- Vanishing of all off-top integral homology groups of the actual
    original cut complex. -/
theorem terminalStage7B3_final_cutHomology_vanishing
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) (hd : d ≠ 2 * n - 3) :
    Limits.IsZero
      ((terminalStage7B2C_presentChainComplex n hn).homology d) :=
  Limits.IsZero.of_iso
    (terminalStage7B3_B1_homology_vanishing n hn (d + 1) (by omega))
    (terminalStage7B3_cutHomologyDualIso n hn d)

#print axioms terminalStage7B3_final_topCutHomologyIso
#print axioms terminalStage7B3_final_cutHomology_vanishing

end MobiusTopology
