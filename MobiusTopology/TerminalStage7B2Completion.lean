import MobiusTopology.TerminalStage7B2RelativeHomology
import MobiusTopology.TerminalStage7GlobalBoundaryPairs
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic

/-!
# Stage 7 B2 — chain-level extension of the verified degreewise exact sequence

This is an extension of `TerminalStage7B2RelativeHomology`, not a
replacement. All complexes and maps use the ORIGINAL face predicate
`mobiusCutComplex`, the usual signed simplicial boundary, and coefficients
in `ℤ`.

The cardinality degree d represents topological simplex degree d-1. In
particular cardinality zero is the AUGMENTATION degree, not a conventional
C_0 group. This indexing must be preserved when connecting the short exact
sequence to reduced homology.

No axioms/sorry/admit are introduced. The next challenge after proving the
chain-level boundary identities is an augmented contraction of the full
simplex, which is logically needed to infer the relative/reduced shift.

This file is a candidate and MUST be checked with the user's version of Lean.

STATUS: The genuine short exact sequence of chain complexes, its long
homology exact sequence, and the explicit cone operator are constructed
below. The unconditional shift still REQUIRES a full proof of the cone
contraction identity and acyclicity of the augmented full simplex; the
conditional homology-shift theorem below makes this dependency visible.
Do not mark the whole of B2 complete until these facts are proved.
-/

namespace MobiusTopology

/-! ### Part 1. Coefficients of the genuinely signed full-simplex boundary. -/

/-- All equality of dependent full-simplex indices reduces to equality of
finite subsets. -/
theorem terminalStage7B2C_fullFacet_index_eq
    (n d : ℕ)
    (s : terminalStage7BFullSimplexIndex n (d + 1))
    (v : Vertex n) (hv : v ∈ s.1)
    (t : terminalStage7BFullSimplexIndex n d)
    (h : s.1.erase v = t.1) :
    terminalStage7B2FullFacet n d s v hv = t := by
  apply Subtype.ext
  exact h

/-- Exact coefficient of the full-simplex boundary of one basis vector.
No quotient, homotopy, or artificial boundary is used here. -/
theorem terminalStage7B2C_full_generator_coeff
    (n d : ℕ)
    (s : terminalStage7BFullSimplexIndex n (d + 1))
    (t : terminalStage7BFullSimplexIndex n d) :
    (terminalStage7B2FullBoundaryGenerator n d s) t =
      ∑ w ∈ s.1.attach,
        if s.1.erase w.1 = t.1 then
          terminalStage7IncidenceSign n s.1 w.1 else 0 := by
  classical
  unfold terminalStage7B2FullBoundaryGenerator
  rw [Finset.sum_apply' t]
  simp only [Finsupp.single_apply]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases heq : s.1.erase w.1 = t.1
  · have hid : terminalStage7B2FullFacet n d s w.1 w.2 = t :=
      terminalStage7B2C_fullFacet_index_eq n d s w.1 w.2 t heq
    simp [hid, heq]
  · have hne : terminalStage7B2FullFacet n d s w.1 w.2 ≠ t := by
      intro hi
      exact heq (congrArg Subtype.val hi)
    simp [hne, heq]

/-- A unit chain maps to the explicit, orientation-correct generator. -/
theorem terminalStage7B2C_full_boundary_single_one
    (n d : ℕ)
    (s : terminalStage7BFullSimplexIndex n (d + 1)) :
    terminalStage7B2FullBoundary n d (Finsupp.single s (1 : ℤ)) =
      terminalStage7B2FullBoundaryGenerator n d s := by
  simp [terminalStage7B2FullBoundary]

/-- Boundary applied to an integer-scaled simplex generator. -/
theorem terminalStage7B2C_full_boundary_single
    (n d : ℕ)
    (s : terminalStage7BFullSimplexIndex n (d + 1)) (a : ℤ) :
    terminalStage7B2FullBoundary n d (Finsupp.single s a) =
      a • terminalStage7B2FullBoundaryGenerator n d s := by
  rw [← Finsupp.smul_single_one s a, map_smul]
  exact congrArg (fun x => a • x)
    (terminalStage7B2C_full_boundary_single_one n d s)

/-- Coefficient formula for an arbitrary finitely supported integral chain. -/
theorem terminalStage7B2C_full_boundary_coeff
    (n d : ℕ)
    (c : terminalStage7BFullSimplexChains n (d + 1))
    (t : terminalStage7BFullSimplexIndex n d) :
    (terminalStage7B2FullBoundary n d c) t =
      ∑ s ∈ c.support, c s *
        (terminalStage7B2FullBoundaryGenerator n d s) t := by
  classical
  simp [terminalStage7B2FullBoundary, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply]
/-! ### Part 2. Actual integral double-deletion cancellation on the full simplex. -/

/-- A first full-simplex deletion followed by the second boundary has
coefficient equal to the explicit ordered-pair deletion sum. -/
theorem terminalStage7B2C_full_second_deletion_coeff
    (n d : ℕ)
    (s : terminalStage7BFullSimplexIndex n (d + 2))
    (t : terminalStage7BFullSimplexIndex n d)
    (w : {v : Vertex n // v ∈ s.1}) :
    (terminalStage7B2FullBoundary n d
      (Finsupp.single (terminalStage7B2FullFacet n (d + 1) s w.1 w.2)
        (terminalStage7IncidenceSign n s.1 w.1))) t =
      ∑ v ∈ (s.1.erase w.1).attach,
        terminalStage7DoubleDeletionTerm n s.1 t.1 (w.1, v.1) := by
  classical
  rw [terminalStage7B2C_full_boundary_single]
  rw [Finsupp.smul_apply, smul_eq_mul]
  rw [terminalStage7B2C_full_generator_coeff]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hne : w.1 ≠ v.1 := by
    intro heq
    exact (Finset.mem_erase.mp v.property).1 heq.symm
  by_cases heq : (s.1.erase w.1).erase v.1 = t.1
  · simp [terminalStage7DoubleDeletionTerm, hne, heq,
      terminalStage7B2FullFacet_val]
  · simp [terminalStage7DoubleDeletionTerm, hne, heq,
      terminalStage7B2FullFacet_val]

/-- The square of the actual full-simplex differential, evaluated on
unit basis generators, is the signed ordered-pair sum. -/
theorem terminalStage7B2C_full_boundary_sq_coeff
    (n d : ℕ)
    (s : terminalStage7BFullSimplexIndex n (d + 2))
    (t : terminalStage7BFullSimplexIndex n d) :
    (terminalStage7B2FullBoundary n d
      (terminalStage7B2FullBoundary n (d + 1)
        (Finsupp.single s (1 : ℤ)))) t =
      ∑ uv ∈ s.1.product s.1,
        terminalStage7DoubleDeletionTerm n s.1 t.1 uv := by
  classical
  rw [terminalStage7B2C_full_boundary_single_one]
  unfold terminalStage7B2FullBoundaryGenerator
  rw [map_sum]
  rw [Finset.sum_apply' t]
  calc
    (∑ w ∈ s.1.attach,
        (terminalStage7B2FullBoundary n d
          (Finsupp.single (terminalStage7B2FullFacet n (d + 1) s w.1 w.2)
            (terminalStage7IncidenceSign n s.1 w.1))) t) =
      (∑ w ∈ s.1.attach,
        ∑ v ∈ (s.1.erase w.1).attach,
          terminalStage7DoubleDeletionTerm n s.1 t.1 (w.1, v.1)) := by
        apply Finset.sum_congr rfl
        intro w hw
        exact terminalStage7B2C_full_second_deletion_coeff n d s t w
    _ = ∑ uv ∈ s.1.product s.1,
        terminalStage7DoubleDeletionTerm n s.1 t.1 uv :=
          terminalStage7_erasedDoubleSum_eq_product n s.1 t.1

/-- **The actual augmented full-simplex boundary squares to zero.**
The coefficient calculation reduces the result to the previously proved
sign-reversing involution on ordered pairs of distinct vertices. -/
theorem terminalStage7B2C_full_boundary_sq_zero
    (n d : ℕ) :
    (terminalStage7B2FullBoundary n d).comp
      (terminalStage7B2FullBoundary n (d + 1)) = 0 := by
  apply Finsupp.lhom_ext
  intro s a
  rw [← Finsupp.smul_single_one s a]
  simp only [LinearMap.comp_apply, map_smul]
  have hs : terminalStage7B2FullBoundary n d
      (terminalStage7B2FullBoundary n (d + 1)
        (Finsupp.single s (1 : ℤ))) = 0 := by
    apply Finsupp.ext
    intro t
    rw [terminalStage7B2C_full_boundary_sq_coeff]
    exact terminalStage7_doubleDeletionSum_eq_zero n s.1 t.1
  simp [hs]

/-! ### Part 3. Convert the ambient chain maps to ModuleCat morphisms. -/

noncomputable abbrev terminalStage7B2C_fullModule (n d : ℕ) : ModuleCat ℤ :=
  ModuleCat.of ℤ (terminalStage7BFullSimplexChains n d)

noncomputable abbrev terminalStage7B2C_presentModule
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) : ModuleCat ℤ :=
  ModuleCat.of ℤ (terminalStage7BPresentChains n hn d)

noncomputable def terminalStage7B2C_fullModuleBoundary (n d : ℕ) :
    terminalStage7B2C_fullModule n (d + 1) ⟶
      terminalStage7B2C_fullModule n d :=
  ModuleCat.ofHom (terminalStage7B2FullBoundary n d)

/-- Square-zero in the category of ℤ-modules, not merely a group map. -/
theorem terminalStage7B2C_fullModuleBoundary_comp_eq_zero
    (n d : ℕ) :
  CategoryTheory.CategoryStruct.comp
      (terminalStage7B2C_fullModuleBoundary n (d + 1))
      (terminalStage7B2C_fullModuleBoundary n d) = 0 := by
  change CategoryTheory.CategoryStruct.comp
    (ModuleCat.ofHom (terminalStage7B2FullBoundary n (d + 1)))
    (ModuleCat.ofHom (terminalStage7B2FullBoundary n d)) = 0
  rw [← ModuleCat.ofHom_comp]
  change ModuleCat.ofHom
    ((terminalStage7B2FullBoundary n d).comp
      (terminalStage7B2FullBoundary n (d + 1))) = 0
  rw [terminalStage7B2C_full_boundary_sq_zero]
  simp

/-- The augmented full simplex, where cardinality 0 is degree zero. -/
noncomputable def terminalStage7B2C_fullChainComplex
    (n : ℕ) : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of
    (terminalStage7B2C_fullModule n)
    (terminalStage7B2C_fullModuleBoundary n)
    (terminalStage7B2C_fullModuleBoundary_comp_eq_zero n)

/-! ### Part 3b. Actual cut-subcomplex boundary and its square. -/

/-- Dependent present-facet indices are equal as soon as the underlying
finite subsets agree. -/
theorem terminalStage7B2C_presentFacet_index_eq
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn (d + 1))
    (v : Vertex n) (hv : v ∈ s.1)
    (t : terminalStage7BPresentIndex n hn d)
    (h : s.1.erase v = t.1) :
    terminalStage7B2PresentFacet n hn d s v hv = t := by
  apply Subtype.ext
  exact h

/-- Exact coefficient formula on the original cut-complex simplices. -/
theorem terminalStage7B2C_present_generator_coeff
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn (d + 1))
    (t : terminalStage7BPresentIndex n hn d) :
    (terminalStage7B2PresentBoundaryGenerator n hn d s) t =
      ∑ w ∈ s.1.attach,
        if s.1.erase w.1 = t.1 then
          terminalStage7IncidenceSign n s.1 w.1 else 0 := by
  classical
  unfold terminalStage7B2PresentBoundaryGenerator
  rw [Finset.sum_apply' t]
  simp only [Finsupp.single_apply]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases heq : s.1.erase w.1 = t.1
  · have hid : terminalStage7B2PresentFacet n hn d s w.1 w.2 = t :=
      terminalStage7B2C_presentFacet_index_eq n hn d s w.1 w.2 t heq
    simp [hid, heq]
  · have hne : terminalStage7B2PresentFacet n hn d s w.1 w.2 ≠ t := by
      intro hi
      exact heq (congrArg Subtype.val hi)
    simp [hne, heq]

/-- Genuine basis-to-generator property for the present-face boundary. -/
theorem terminalStage7B2C_present_boundary_single_one
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn (d + 1)) :
    terminalStage7B2PresentBoundary n hn d (Finsupp.single s (1 : ℤ)) =
      terminalStage7B2PresentBoundaryGenerator n hn d s := by
  simp [terminalStage7B2PresentBoundary]

/-- The boundary of a scaled simplex is its scaled oriented boundary. -/
theorem terminalStage7B2C_present_boundary_single
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn (d + 1)) (a : ℤ) :
    terminalStage7B2PresentBoundary n hn d (Finsupp.single s a) =
      a • terminalStage7B2PresentBoundaryGenerator n hn d s := by
  rw [← Finsupp.smul_single_one s a, map_smul]
  exact congrArg (fun x => a • x)
    (terminalStage7B2C_present_boundary_single_one n hn d s)

/-- Twice deleting vertices in the present complex produces the same
signed sum as in the unrestricted simplex. The downwards-closure proof
has already been incorporated into `terminalStage7B2PresentFacet`. -/
theorem terminalStage7B2C_present_second_deletion_coeff
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn (d + 2))
    (t : terminalStage7BPresentIndex n hn d)
    (w : {v : Vertex n // v ∈ s.1}) :
    (terminalStage7B2PresentBoundary n hn d
      (Finsupp.single
        (terminalStage7B2PresentFacet n hn (d + 1) s w.1 w.2)
        (terminalStage7IncidenceSign n s.1 w.1))) t =
      ∑ v ∈ (s.1.erase w.1).attach,
        terminalStage7DoubleDeletionTerm n s.1 t.1 (w.1, v.1) := by
  classical
  rw [terminalStage7B2C_present_boundary_single]
  rw [Finsupp.smul_apply, smul_eq_mul]
  rw [terminalStage7B2C_present_generator_coeff]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hne : w.1 ≠ v.1 := by
    intro heq
    exact (Finset.mem_erase.mp v.property).1 heq.symm
  by_cases heq : (s.1.erase w.1).erase v.1 = t.1
  · simp [terminalStage7DoubleDeletionTerm, hne, heq,
      terminalStage7B2PresentFacet_val]
  · simp [terminalStage7DoubleDeletionTerm, hne, heq,
      terminalStage7B2PresentFacet_val]

/-- Two-step boundary coefficient in the actual cut complex. -/
theorem terminalStage7B2C_present_boundary_sq_coeff
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn (d + 2))
    (t : terminalStage7BPresentIndex n hn d) :
    (terminalStage7B2PresentBoundary n hn d
      (terminalStage7B2PresentBoundary n hn (d + 1)
        (Finsupp.single s (1 : ℤ)))) t =
      ∑ uv ∈ s.1.product s.1,
        terminalStage7DoubleDeletionTerm n s.1 t.1 uv := by
  classical
  rw [terminalStage7B2C_present_boundary_single_one]
  unfold terminalStage7B2PresentBoundaryGenerator
  rw [map_sum]
  rw [Finset.sum_apply' t]
  calc
    (∑ w ∈ s.1.attach,
        (terminalStage7B2PresentBoundary n hn d
          (Finsupp.single
            (terminalStage7B2PresentFacet n hn (d + 1) s w.1 w.2)
            (terminalStage7IncidenceSign n s.1 w.1))) t) =
      (∑ w ∈ s.1.attach,
        ∑ v ∈ (s.1.erase w.1).attach,
          terminalStage7DoubleDeletionTerm n s.1 t.1 (w.1, v.1)) := by
        apply Finset.sum_congr rfl
        intro w hw
        exact terminalStage7B2C_present_second_deletion_coeff n hn d s t w
    _ = ∑ uv ∈ s.1.product s.1,
        terminalStage7DoubleDeletionTerm n s.1 t.1 uv :=
          terminalStage7_erasedDoubleSum_eq_product n s.1 t.1

/-- **The actual integral simplicial boundary on the cut complex has square
zero**, obtained from the same sign-reversing involution as for the full
simplex (and without using any additional homological hypotheses). -/
theorem terminalStage7B2C_present_boundary_sq_zero
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7B2PresentBoundary n hn d).comp
      (terminalStage7B2PresentBoundary n hn (d + 1)) = 0 := by
  apply Finsupp.lhom_ext
  intro s a
  rw [← Finsupp.smul_single_one s a]
  simp only [LinearMap.comp_apply, map_smul]
  have hs : terminalStage7B2PresentBoundary n hn d
      (terminalStage7B2PresentBoundary n hn (d + 1)
        (Finsupp.single s (1 : ℤ))) = 0 := by
    apply Finsupp.ext
    intro t
    rw [terminalStage7B2C_present_boundary_sq_coeff]
    exact terminalStage7_doubleDeletionSum_eq_zero n s.1 t.1
  simp [hs]

/-- Genuine integer-module boundary of the original cut complex. -/
noncomputable def terminalStage7B2C_presentModuleBoundary
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7B2C_presentModule n hn (d + 1) ⟶
      terminalStage7B2C_presentModule n hn d :=
  ModuleCat.ofHom (terminalStage7B2PresentBoundary n hn d)

/-- Categorical square-zero of the actual cut-complex boundary. -/
theorem terminalStage7B2C_presentModuleBoundary_comp_eq_zero
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    CategoryTheory.CategoryStruct.comp
      (terminalStage7B2C_presentModuleBoundary n hn (d + 1))
      (terminalStage7B2C_presentModuleBoundary n hn d) = 0 := by
  change CategoryTheory.CategoryStruct.comp
      (ModuleCat.ofHom (terminalStage7B2PresentBoundary n hn (d + 1)))
      (ModuleCat.ofHom (terminalStage7B2PresentBoundary n hn d)) = 0
  rw [← ModuleCat.ofHom_comp]
  change ModuleCat.ofHom
    ((terminalStage7B2PresentBoundary n hn d).comp
      (terminalStage7B2PresentBoundary n hn (d + 1))) = 0
  rw [terminalStage7B2C_present_boundary_sq_zero]
  simp

/-- The actual cut-complex augmented simplicial chain complex. -/
noncomputable def terminalStage7B2C_presentChainComplex
    (n : ℕ) (hn : n ≥ 4) : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of
    (terminalStage7B2C_presentModule n hn)
    (terminalStage7B2C_presentModuleBoundary n hn)
    (terminalStage7B2C_presentModuleBoundary_comp_eq_zero n hn)

/-! ### Part 4. More categorical infrastructure. -/

/-- Degreewise inclusion, as an actual categorical morphism. -/
noncomputable def terminalStage7B2C_inclusionModule (n : ℕ) (hn : n ≥ 4)
    (d : ℕ) :
    terminalStage7B2C_presentModule n hn d ⟶
      terminalStage7B2C_fullModule n d :=
  ModuleCat.ofHom (terminalStage7B2Inclusion n hn d)

/-- Degreewise projection, as an actual categorical morphism. -/
noncomputable def terminalStage7B2C_projectionModule (n : ℕ) (hn : n ≥ 4)
    (d : ℕ) :
    terminalStage7B2C_fullModule n d ⟶
      terminalStage7RelativeModule n hn d :=
  ModuleCat.ofHom (terminalStage7B2Projection n hn d)

/-- The degreewise inclusion/projection composite is categorically zero. -/
theorem terminalStage7B2C_projection_comp_inclusion
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    CategoryTheory.CategoryStruct.comp
      (terminalStage7B2C_inclusionModule n hn d)
      (terminalStage7B2C_projectionModule n hn d) = 0 := by
  change CategoryTheory.CategoryStruct.comp
    (ModuleCat.ofHom (terminalStage7B2Inclusion n hn d))
    (ModuleCat.ofHom (terminalStage7B2Projection n hn d)) = 0
  rw [← ModuleCat.ofHom_comp]
  change ModuleCat.ofHom
    ((terminalStage7B2Projection n hn d).comp
      (terminalStage7B2Inclusion n hn d)) = 0
  rw [terminalStage7B2_projection_comp_inclusion]
  simp

/-- Kernel of the quotient equals the range of the subcomplex inclusion,
pointwise over the integer chains. -/
theorem terminalStage7B2C_exact_at_full
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7BFullSimplexChains n d) :
    terminalStage7B2Projection n hn d c = 0 ↔
      c ∈ (terminalStage7B2Inclusion n hn d).range := by
  rw [terminalStage7B2_range_eq_ker]
  rfl

/-- This exactness is uniform over *all degrees*, including degree zero. -/
theorem terminalStage7B2C_degreewise_short_exact_all
    (n : ℕ) (hn : n ≥ 4) :
    ∀ d : ℕ,
      Function.Injective (terminalStage7B2Inclusion n hn d) ∧
      (terminalStage7B2Inclusion n hn d).range =
        (terminalStage7B2Projection n hn d).ker ∧
      Function.Surjective (terminalStage7B2Projection n hn d) := by
  intro d
  exact ⟨terminalStage7B2_inclusion_injective n hn d,
    terminalStage7B2_range_eq_ker n hn d,
    terminalStage7B2_projection_surjective n hn d⟩

/-! ### Part 5. Actual basis-level description of the face/nonface split. -/

/-- Inclusion of a present face into the unfiltered simplex basis. -/
noncomputable def terminalStage7B2C_ofPresentIndex
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn d) :
    terminalStage7BFullSimplexIndex n d :=
  ⟨s.1, s.property.1⟩

/-- Inclusion of a missing face into the unfiltered simplex basis. -/
noncomputable def terminalStage7B2C_ofMissingIndex
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn d) :
    terminalStage7BFullSimplexIndex n d :=
  ⟨s.1, s.property.1⟩

/-- The partition equivalence sends a present unit generator to the
same underlying finite set in the full simplex. -/
theorem terminalStage7B2C_partition_single_present
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn d) (a : ℤ) :
    terminalStage7BAllFacesLinearEquiv n hn d
      (Finsupp.single (Sum.inl s) a) =
    Finsupp.single (terminalStage7B2C_ofPresentIndex n hn d s) a := by
  classical
  simp [terminalStage7BAllFacesLinearEquiv, terminalStage7BAllFacesPartition,
    terminalStage7B2C_ofPresentIndex]

/-- The analogous result for the missing-face summand. -/
theorem terminalStage7B2C_partition_single_missing
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn d) (a : ℤ) :
    terminalStage7BAllFacesLinearEquiv n hn d
      (Finsupp.single (Sum.inr s) a) =
    Finsupp.single (terminalStage7B2C_ofMissingIndex n hn d s) a := by
  classical
  simp [terminalStage7BAllFacesLinearEquiv, terminalStage7BAllFacesPartition,
    terminalStage7B2C_ofMissingIndex]

/-- The genuine inclusion maps a present unit simplex to the identical
unit simplex in the ambient space. -/
theorem terminalStage7B2C_inclusion_single
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn d) (a : ℤ) :
    terminalStage7B2Inclusion n hn d (Finsupp.single s a) =
      Finsupp.single (terminalStage7B2C_ofPresentIndex n hn d s) a := by
  classical
  apply (terminalStage7B2FullChainSplit n hn d).injective
  rw [terminalStage7B2_split_inclusion]
  change (Finsupp.single s a, 0) =
    (Finsupp.sumFinsuppLEquivProdFinsupp ℤ)
      ((terminalStage7BAllFacesLinearEquiv n hn d).symm
        (Finsupp.single (terminalStage7B2C_ofPresentIndex n hn d s) a))
  rw [← terminalStage7B2C_partition_single_present n hn d s a]
  rw [LinearEquiv.symm_apply_apply]
  apply Prod.ext
  · ext t
    rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp]
    by_cases h : t = s
    · subst t
      simp
    · simp [h]
  · ext t
    rw [Finsupp.snd_sumFinsuppLEquivProdFinsupp]
    simp

/-- The chain-group section maps a missing generator to its original
ambient simplex. No chain-map property is claimed for this section. -/
theorem terminalStage7B2C_section_single
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn d) (a : ℤ) :
    terminalStage7B2Section n hn d (Finsupp.single s a) =
      Finsupp.single (terminalStage7B2C_ofMissingIndex n hn d s) a := by
  classical
  apply (terminalStage7B2FullChainSplit n hn d).injective
  rw [terminalStage7B2_split_section]
  change (0, Finsupp.single s a) =
    (Finsupp.sumFinsuppLEquivProdFinsupp ℤ)
      ((terminalStage7BAllFacesLinearEquiv n hn d).symm
        (Finsupp.single (terminalStage7B2C_ofMissingIndex n hn d s) a))
  rw [← terminalStage7B2C_partition_single_missing n hn d s a]
  rw [LinearEquiv.symm_apply_apply]
  apply Prod.ext
  · ext t
    rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp]
    simp
  · ext t
    rw [Finsupp.snd_sumFinsuppLEquivProdFinsupp]
    by_cases h : t = s
    · subst t
      simp
    · simp [h]

/-- The quotient projection annihilates every present generator. -/
theorem terminalStage7B2C_projection_single_present
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn d) (a : ℤ) :
    terminalStage7B2Projection n hn d
      (Finsupp.single (terminalStage7B2C_ofPresentIndex n hn d s) a) = 0 := by
  rw [← terminalStage7B2C_inclusion_single n hn d s a]
  exact terminalStage7B2_projection_inclusion n hn d _

/-- The quotient projection keeps every missing generator unchanged. -/
theorem terminalStage7B2C_projection_single_missing
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn d) (a : ℤ) :
    terminalStage7B2Projection n hn d
      (Finsupp.single (terminalStage7B2C_ofMissingIndex n hn d s) a) =
      Finsupp.single s a := by
  rw [← terminalStage7B2C_section_single n hn d s a]
  exact terminalStage7B2_projection_section n hn d _

/-- When deleting a vertex of a present simplex, the result is a present
simplex. Their full-simplex and restricted indices coincide. -/
theorem terminalStage7B2C_present_facet_index_eq
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn (d + 1))
    (v : Vertex n) (hv : v ∈ s.1) :
    terminalStage7B2C_ofPresentIndex n hn d
      (terminalStage7B2PresentFacet n hn d s v hv) =
    terminalStage7B2FullFacet n d
      (terminalStage7B2C_ofPresentIndex n hn (d + 1) s) v hv := by
  apply Subtype.ext
  rfl

/-- The signed ambient differential agrees, on an actual present
simplex, with inclusion of its restricted signed differential. -/
theorem terminalStage7B2C_inclusion_boundary_single
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn (d + 1)) :
    terminalStage7B2FullBoundary n d
      (terminalStage7B2Inclusion n hn (d + 1)
        (Finsupp.single s (1 : ℤ))) =
    terminalStage7B2Inclusion n hn d
      (terminalStage7B2PresentBoundary n hn d
        (Finsupp.single s (1 : ℤ))) := by
  classical
  rw [terminalStage7B2C_inclusion_single]
  rw [terminalStage7B2C_full_boundary_single_one]
  rw [terminalStage7B2C_present_boundary_single_one]
  unfold terminalStage7B2FullBoundaryGenerator
  unfold terminalStage7B2PresentBoundaryGenerator
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [terminalStage7B2C_inclusion_single]
  rw [terminalStage7B2C_present_facet_index_eq]
  rfl

/-- **The actual simplicial inclusion is a chain map in every degree**.
There is no special case for the empty-face/augmentation degree. -/
theorem terminalStage7B2C_inclusion_boundary
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7B2FullBoundary n d).comp
      (terminalStage7B2Inclusion n hn (d + 1)) =
    (terminalStage7B2Inclusion n hn d).comp
      (terminalStage7B2PresentBoundary n hn d) := by
  apply Finsupp.lhom_ext
  intro s a
  rw [← Finsupp.smul_single_one s a]
  simp only [LinearMap.comp_apply, map_smul]
  exact congrArg (fun x => a • x)
    (terminalStage7B2C_inclusion_boundary_single n hn d s)

/-! ### Part 6. The relative quotient is a CHAIN MAP. -/

/-- A missing facet has the same ambient underlying simplex as the
facet obtained in the full simplex. -/
theorem terminalStage7B2C_missing_facet_index_eq
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1))
    (v : Vertex n) (hv : v ∈ s.1)
    (hm : ¬ (mobiusCutComplex n hn).IsFace
      ((s.1.erase v : Finset (Vertex n)) : Set (Vertex n))) :
    terminalStage7B2C_ofMissingIndex n hn d
      (terminalStage7MissingFacet n hn d s v hv hm) =
    terminalStage7B2FullFacet n d
      (terminalStage7B2C_ofMissingIndex n hn (d + 1) s) v hv := by
  apply Subtype.ext
  rfl

/-- When the facet of a missing simplex belongs to K, it has a
canonical present-face index. -/
noncomputable def terminalStage7B2C_presentFacet_ofMissing
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1))
    (v : Vertex n) (hv : v ∈ s.1)
    (hp : (mobiusCutComplex n hn).IsFace
      ((s.1.erase v : Finset (Vertex n)) : Set (Vertex n))) :
    terminalStage7BPresentIndex n hn d := by
  classical
  refine ⟨s.1.erase v, ?_, hp⟩
  have hc := Finset.card_erase_add_one hv
  rw [s.property.1] at hc
  omega

/-- Every present facet of a missing simplex matches the full facet. -/
theorem terminalStage7B2C_present_missing_facet_index_eq
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1))
    (v : Vertex n) (hv : v ∈ s.1)
    (hp : (mobiusCutComplex n hn).IsFace
      ((s.1.erase v : Finset (Vertex n)) : Set (Vertex n))) :
    terminalStage7B2C_ofPresentIndex n hn d
      (terminalStage7B2C_presentFacet_ofMissing n hn d s v hv hp) =
    terminalStage7B2FullFacet n d
      (terminalStage7B2C_ofMissingIndex n hn (d + 1) s) v hv := by
  apply Subtype.ext
  rfl

/-- The quotient of the ambient boundary of a missing generator is
exactly the independently defined signed RELATIVE boundary. -/
theorem terminalStage7B2C_projection_boundary_missing_single
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn (d + 1)) :
    terminalStage7B2Projection n hn d
      (terminalStage7B2FullBoundary n d
        (Finsupp.single
          (terminalStage7B2C_ofMissingIndex n hn (d + 1) s) (1 : ℤ))) =
    terminalStage7RelativeBoundary n hn d
      (Finsupp.single s (1 : ℤ)) := by
  classical
  rw [terminalStage7B2C_full_boundary_single_one]
  rw [terminalStage7RelativeBoundary_single_one]
  unfold terminalStage7B2FullBoundaryGenerator
  unfold terminalStage7RelativeBoundaryGenerator
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases hm : ¬ (mobiusCutComplex n hn).IsFace
      ((s.1.erase w.1 : Finset (Vertex n)) : Set (Vertex n))
  · simp only [dite_eq_left hm]
    rw [← terminalStage7B2C_missing_facet_index_eq n hn d s w.1 w.2 hm]
    exact terminalStage7B2C_projection_single_missing n hn d
      (terminalStage7MissingFacet n hn d s w.1 w.2 hm)
      (terminalStage7IncidenceSign n s.1 w.1)
  · have hp : (mobiusCutComplex n hn).IsFace
      ((s.1.erase w.1 : Finset (Vertex n)) : Set (Vertex n)) :=
        Classical.not_not.mp hm
    simp only [dite_eq_right hm]
    rw [← terminalStage7B2C_present_missing_facet_index_eq
      n hn d s w.1 w.2 hp]
    exact terminalStage7B2C_projection_single_present n hn d
      (terminalStage7B2C_presentFacet_ofMissing n hn d s w.1 w.2 hp)
      (terminalStage7IncidenceSign n s.1 w.1)

/-- The ambient boundary of a present generator dies under projection. -/
theorem terminalStage7B2C_projection_boundary_present_single
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn (d + 1)) :
    terminalStage7B2Projection n hn d
      (terminalStage7B2FullBoundary n d
        (Finsupp.single
          (terminalStage7B2C_ofPresentIndex n hn (d + 1) s) (1 : ℤ))) =
      0 := by
  rw [← terminalStage7B2C_inclusion_single n hn (d + 1) s 1]
  rw [terminalStage7B2C_inclusion_boundary_single n hn d s]
  exact terminalStage7B2_projection_inclusion n hn d _

/-- Every full face is either present or missing, with a canonical
corresponding index. -/
theorem terminalStage7B2C_full_index_cases
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BFullSimplexIndex n d) :
    (∃ t : terminalStage7BPresentIndex n hn d,
      terminalStage7B2C_ofPresentIndex n hn d t = s) ∨
    (∃ t : terminalStage7MissingCutIndex n hn d,
      terminalStage7B2C_ofMissingIndex n hn d t = s) := by
  classical
  by_cases h : (mobiusCutComplex n hn).IsFace
      (s.1 : Set (Vertex n))
  · left
    exact ⟨⟨s.1, ⟨s.property, h⟩⟩, Subtype.ext rfl⟩
  · right
    exact ⟨⟨s.1, ⟨s.property, h⟩⟩, Subtype.ext rfl⟩

/-- **The actual quotient projection commutes with both signed boundary
maps in every cardinality degree.** This is the nontrivial missing
chain-level ingredient for the long exact homology sequence. -/
theorem terminalStage7B2C_projection_boundary
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7B2Projection n hn d).comp
      (terminalStage7B2FullBoundary n d) =
    (terminalStage7RelativeBoundary n hn d).comp
      (terminalStage7B2Projection n hn (d + 1)) := by
  apply Finsupp.lhom_ext
  intro s a
  rw [← Finsupp.smul_single_one s a]
  simp only [LinearMap.comp_apply, map_smul]
  apply congrArg (fun x => a • x)
  rcases terminalStage7B2C_full_index_cases n hn (d + 1) s with
    ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [← ht]
    rw [terminalStage7B2C_projection_single_present,
      map_zero]
    exact terminalStage7B2C_projection_boundary_present_single n hn d t
  · rw [← ht]
    rw [terminalStage7B2C_projection_single_missing]
    exact terminalStage7B2C_projection_boundary_missing_single n hn d t

/-! ### Part 7. Chain-complex morphisms and the long exact homology sequence. -/

open CategoryTheory

/-- The inclusion is promoted from degreewise maps to a morphism of
honest augmented chain complexes. -/
noncomputable def terminalStage7B2C_inclusionChainMap
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B2C_presentChainComplex n hn ⟶
      terminalStage7B2C_fullChainComplex n :=
  ChainComplex.ofHom
    (fun d => terminalStage7B2C_inclusionModule n hn d)
    (by
      intro d
      -- Evaluate the differentials of the ChainComplex.of constructors first.
      simp only [terminalStage7B2C_presentChainComplex,
        terminalStage7B2C_fullChainComplex, ChainComplex.of_d]
      change ModuleCat.ofHom (terminalStage7B2Inclusion n hn (d + 1)) ≫
          ModuleCat.ofHom (terminalStage7B2FullBoundary n d) =
        ModuleCat.ofHom (terminalStage7B2PresentBoundary n hn d) ≫
          ModuleCat.ofHom (terminalStage7B2Inclusion n hn d)
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
      exact congrArg ModuleCat.ofHom
        (terminalStage7B2C_inclusion_boundary n hn d))

/-- The quotient is promoted to a morphism of augmented chain complexes. -/
noncomputable def terminalStage7B2C_projectionChainMap
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B2C_fullChainComplex n ⟶
      terminalStage7RelativeChainComplex n hn :=
  ChainComplex.ofHom
    (fun d => terminalStage7B2C_projectionModule n hn d)
    (by
      intro d
      -- The projected boundary is also constructed with ChainComplex.of.
      simp only [terminalStage7B2C_fullChainComplex,
        terminalStage7RelativeChainComplex, ChainComplex.of_d]
      change ModuleCat.ofHom (terminalStage7B2Projection n hn (d + 1)) ≫
          ModuleCat.ofHom (terminalStage7RelativeBoundary n hn d) =
        ModuleCat.ofHom (terminalStage7B2FullBoundary n d) ≫
          ModuleCat.ofHom (terminalStage7B2Projection n hn d)
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
      exact congrArg ModuleCat.ofHom
        (terminalStage7B2C_projection_boundary n hn d).symm)

/-- The composition of the two actual chain maps is zero. -/
theorem terminalStage7B2C_chainMaps_comp_zero
    (n : ℕ) (hn : n ≥ 4) :
    terminalStage7B2C_inclusionChainMap n hn ≫
      terminalStage7B2C_projectionChainMap n hn = 0 := by
  apply HomologicalComplex.hom_ext
  intro d
  change ModuleCat.ofHom (terminalStage7B2Inclusion n hn d) ≫
    ModuleCat.ofHom (terminalStage7B2Projection n hn d) = 0
  rw [← ModuleCat.ofHom_comp]
  rw [terminalStage7B2_projection_comp_inclusion]
  simp

/-- The full short complex of AUGMENTED integer simplicial chain
complexes of the pair (Δ^(2n-1), K). -/
noncomputable def terminalStage7B2C_pairShortComplex
    (n : ℕ) (hn : n ≥ 4) :
    ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk
    (terminalStage7B2C_inclusionChainMap n hn)
    (terminalStage7B2C_projectionChainMap n hn)
    (terminalStage7B2C_chainMaps_comp_zero n hn)

/-- Every degreewise short complex is short exact over ℤ. -/
theorem terminalStage7B2C_pair_degreewise_shortExact
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    ((terminalStage7B2C_pairShortComplex n hn).map
       (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) d)).ShortExact := by
  let S := ((terminalStage7B2C_pairShortComplex n hn).map
       (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) d))
  apply CategoryTheory.ShortComplex.ShortExact.mk'
  · apply (CategoryTheory.ShortComplex.moduleCat_exact_iff_range_eq_ker S).2
    exact terminalStage7B2_range_eq_ker n hn d
  · exact (ModuleCat.mono_iff_injective _).2
      (terminalStage7B2_inclusion_injective n hn d)
  · exact (ModuleCat.epi_iff_surjective _).2
      (terminalStage7B2_projection_surjective n hn d)

/-- **The short exact sequence of CHAIN COMPLEXES**, not just the
previously known degreewise exact sequence of modules. -/
theorem terminalStage7B2C_pair_shortExact
    (n : ℕ) (hn : n ≥ 4) :
    (terminalStage7B2C_pairShortComplex n hn).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro d
  exact terminalStage7B2C_pair_degreewise_shortExact n hn d

/-- The genuine connecting morphism in integer homology, constructed by
the snake lemma in Mathlib. The integer d is a *vertex-cardinality*
degree; the resulting map goes from d to d-1. -/
noncomputable def terminalStage7B2C_connecting
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7RelativeChainComplex n hn).homology (d + 1) ⟶
      (terminalStage7B2C_presentChainComplex n hn).homology d :=
  (terminalStage7B2C_pair_shortExact n hn).δ (d + 1) d (by simp)

noncomputable def terminalStage7B2C_longExact_present
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :=
  (terminalStage7B2C_pair_shortExact n hn).homology_exact₁
    (d + 1) d (by simp)

noncomputable def terminalStage7B2C_longExact_full
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :=
  (terminalStage7B2C_pair_shortExact n hn).homology_exact₂ d

noncomputable def terminalStage7B2C_longExact_relative
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :=
  (terminalStage7B2C_pair_shortExact n hn).homology_exact₃ (d + 1) d (by simp)

noncomputable def terminalStage7B2C_homologyShift_of_full_acyclic
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (hi : CategoryTheory.Limits.IsZero
      ((terminalStage7B2C_fullChainComplex n).homology (d + 1)))
    (hj : CategoryTheory.Limits.IsZero
      ((terminalStage7B2C_fullChainComplex n).homology d)) :
    (terminalStage7RelativeChainComplex n hn).homology (d + 1) ≅
      (terminalStage7B2C_presentChainComplex n hn).homology d :=
  (terminalStage7B2C_pair_shortExact n hn).δIso
    (d + 1) d (by simp) hi hj

noncomputable def terminalStage7B2C_coneVertex
    (n : ℕ) (hn : n ≥ 4) : Vertex n :=
  ⟨0, by
    omega⟩

/-- The chosen vertex is the least vertex of the total order. -/
theorem terminalStage7B2C_coneVertex_le
    (n : ℕ) (hn : n ≥ 4) (v : Vertex n) :
    terminalStage7B2C_coneVertex n hn ≤ v := by
  have : NeZero (2 * n) := ⟨by omega⟩
  exact Fin.zero_le v

/-- The order rank of the cone vertex among any finite face is zero. -/
theorem terminalStage7B2C_coneVertex_below_zero
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) :
    terminalStage7Below n s (terminalStage7B2C_coneVertex n hn) = 0 := by
  classical
  unfold terminalStage7Below
  have h : s.filter (fun v =>
      v < terminalStage7B2C_coneVertex n hn) = ∅ := by
    ext v
    simp [not_lt_of_ge (terminalStage7B2C_coneVertex_le n hn v)]
  rw [h]
  simp

/-- Inserting or deleting the cone vertex contributes orientation +1. -/
theorem terminalStage7B2C_coneVertex_incidence_one
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) :
    terminalStage7IncidenceSign n s (terminalStage7B2C_coneVertex n hn) = 1 := by
  simp [terminalStage7IncidenceSign,
    terminalStage7B2C_coneVertex_below_zero]

/-- Inserting the least vertex into a face not containing it gives an
honest full-simplex index in the next cardinality degree. -/
noncomputable def terminalStage7B2C_coneFace
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BFullSimplexIndex n d)
    (h : terminalStage7B2C_coneVertex n hn ∉ s.1) :
    terminalStage7BFullSimplexIndex n (d + 1) := by
  classical
  refine ⟨insert (terminalStage7B2C_coneVertex n hn) s.1, ?_⟩
  have hc := Finset.card_insert_of_notMem h
  rw [s.property] at hc
  omega

/-- Cone over a basis simplex, with zero when the distinguished vertex
is already present. -/
noncomputable def terminalStage7B2C_coneGenerator
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BFullSimplexIndex n d) :
    terminalStage7BFullSimplexChains n (d + 1) := by
  classical
  exact if h : terminalStage7B2C_coneVertex n hn ∈ s.1 then
    0
  else
    Finsupp.single (terminalStage7B2C_coneFace n hn d s h) (1 : ℤ)

/-- A bona fide integer-linear cone on the **augmented** full simplex.
It is an explicit map, not a postulated contraction. -/
noncomputable def terminalStage7B2C_cone
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7BFullSimplexChains n d →ₗ[ℤ]
      terminalStage7BFullSimplexChains n (d + 1) :=
  Finsupp.linearCombination ℤ (terminalStage7B2C_coneGenerator n hn d)

/-- The cone on a basis vector is exactly its generator formula. -/
theorem terminalStage7B2C_cone_single_one
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BFullSimplexIndex n d) :
    terminalStage7B2C_cone n hn d (Finsupp.single s (1 : ℤ)) =
      terminalStage7B2C_coneGenerator n hn d s := by
  simp [terminalStage7B2C_cone]

/-- Coning a simplex containing the cone vertex gives zero. -/
theorem terminalStage7B2C_cone_generator_zero_of_mem
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BFullSimplexIndex n d)
    (h : terminalStage7B2C_coneVertex n hn ∈ s.1) :
    terminalStage7B2C_coneGenerator n hn d s = 0 := by
  simp [terminalStage7B2C_coneGenerator, h]

/-- Coning a simplex without the vertex adds that vertex exactly once. -/
theorem terminalStage7B2C_cone_generator_single_of_notMem
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BFullSimplexIndex n d)
    (h : terminalStage7B2C_coneVertex n hn ∉ s.1) :
    terminalStage7B2C_coneGenerator n hn d s =
      Finsupp.single (terminalStage7B2C_coneFace n hn d s h) (1 : ℤ) := by
  simp [terminalStage7B2C_coneGenerator, h]

/-! ### The orientation identity used by the cone contraction. -/

/-- The distinguished vertex is strictly smaller than any other vertex. -/
theorem terminalStage7B2C_coneVertex_lt_of_ne
    (n : ℕ) (hn : n ≥ 4) (v : Vertex n)
    (hv : v ≠ terminalStage7B2C_coneVertex n hn) :
    terminalStage7B2C_coneVertex n hn < v := by
  exact lt_of_le_of_ne (terminalStage7B2C_coneVertex_le n hn v) hv.symm

/-- A new least vertex increases by exactly one the number of vertices
strictly below every old vertex. -/
theorem terminalStage7B2C_below_insert_coneVertex
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) (v : Vertex n)
    (hcone : terminalStage7B2C_coneVertex n hn ∉ s)
    (hv : v ∈ s) :
    terminalStage7Below n
      (insert (terminalStage7B2C_coneVertex n hn) s) v =
      terminalStage7Below n s v + 1 := by
  classical
  have hne : v ≠ terminalStage7B2C_coneVertex n hn := by
    intro h
    exact hcone (h ▸ hv)
  have hlt := terminalStage7B2C_coneVertex_lt_of_ne n hn v hne
  unfold terminalStage7Below
  rw [Finset.filter_insert]
  simp only [ite_eq_left hlt]
  have hnot : terminalStage7B2C_coneVertex n hn ∉
      s.filter (fun w => w < v) := by
    intro he
    exact hcone (Finset.mem_filter.mp he).1
  rw [Finset.card_insert_of_notMem hnot]

/-- This is the elementary sign cancellation underlying
`∂ h + h ∂ = id`: all old-vertex facets of the cone have the OPPOSITE
orientation to their pre-cone counterparts. -/
theorem terminalStage7B2C_incidence_insert_coneVertex
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) (v : Vertex n)
    (hcone : terminalStage7B2C_coneVertex n hn ∉ s)
    (hv : v ∈ s) :
    terminalStage7IncidenceSign n
      (insert (terminalStage7B2C_coneVertex n hn) s) v =
        -terminalStage7IncidenceSign n s v := by
  unfold terminalStage7IncidenceSign
  rw [terminalStage7B2C_below_insert_coneVertex n hn s v hcone hv]
  rw [pow_succ]
  ring

/-- The new minimal vertex can be removed from a coned simplex to
recover the original simplex (including the empty simplex). -/
theorem terminalStage7B2C_coneFace_erase_coneVertex
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BFullSimplexIndex n d)
    (h : terminalStage7B2C_coneVertex n hn ∉ s.1) :
    (terminalStage7B2C_coneFace n hn d s h).1.erase
      (terminalStage7B2C_coneVertex n hn) = s.1 := by
  change (insert (terminalStage7B2C_coneVertex n hn) s.1).erase
    (terminalStage7B2C_coneVertex n hn) = s.1
  exact Finset.erase_insert h

/-! ### Part 9. Audit of proved chain-level results and precise remaining goal. -/

#check terminalStage7B2C_full_boundary_sq_zero
#print axioms terminalStage7B2C_full_boundary_sq_zero
#check terminalStage7B2C_fullChainComplex
#print axioms terminalStage7B2C_fullChainComplex
#check terminalStage7B2C_degreewise_short_exact_all
#print axioms terminalStage7B2C_degreewise_short_exact_all
#check terminalStage7RelativeChainComplex
#check terminalStage7B2C_inclusion_boundary
#check terminalStage7B2C_projection_boundary
#check terminalStage7B2C_pair_shortExact
#print axioms terminalStage7B2C_pair_shortExact
#check terminalStage7B2C_homologyShift_of_full_acyclic
#print axioms terminalStage7B2C_homologyShift_of_full_acyclic

end MobiusTopology
