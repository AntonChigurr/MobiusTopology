import MobiusTopology.TerminalStage7CompleteAlexanderDuality
import MobiusTopology.TerminalStage7RelativeChainComplex
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Tactic

/-!
# Stage 7 B2 — the integral simplex pair and its relative chains

This module develops the ACTUAL degreewise short exact sequence

    0 → C_d(K; ℤ) → C_d(Δ^(2n−1); ℤ) → C_d(Δ^(2n−1),K; ℤ) → 0

using the existing Möbius-cut-complex face predicate and the previously
proved partition of all finite subsets into faces and nonfaces.

The index `d` counts VERTICES, not topological dimension (`d−1`).
The empty-face term, if present, belongs to the AUGMENTED complex.

Stage B2 has two logically distinct obligations:
 (A) degreewise short exactness, proved below without any hypotheses;
 (B) compatibility with the *ordinary signed simplicial boundary*,
     and the induced long exact sequence in reduced homology.

The last two obligations cannot be bypassed by treating the degreewise
splitting as a splitting of CHAIN COMPLEXES. In general it is not a
splitting of chain complexes: faces of missing simplices may be present.

No new axioms, sorry, or declared hypotheses replacing this missing
chain-level work occur in this module.
-/

namespace MobiusTopology

/-! ## 1. Canonical integral decomposition of the full simplex chains -/

/-- The genuine full-simplex integer chains in vertex-cardinality degree d
split into the present cut-complex faces and the missing faces. -/
noncomputable def terminalStage7B2FullChainSplit
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7BFullSimplexChains n d ≃ₗ[ℤ]
      (terminalStage7BPresentChains n hn d ×
       terminalStage7RelativeChains n hn d) :=
  (terminalStage7BAllFacesLinearEquiv n hn d).symm.trans
    (Finsupp.sumFinsuppLEquivProdFinsupp ℤ)

/-- Inclusion of the present simplices in the actual full-simplex chain group.
The definition is transported through the canonical face/nonface partition. -/
noncomputable def terminalStage7B2Inclusion
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7BPresentChains n hn d →ₗ[ℤ]
      terminalStage7BFullSimplexChains n d :=
  (terminalStage7B2FullChainSplit n hn d).symm.toLinearMap.comp
    (LinearMap.inl ℤ
      (terminalStage7BPresentChains n hn d)
      (terminalStage7RelativeChains n hn d))

/-- Projection onto the actual missing-face relative chains. -/
noncomputable def terminalStage7B2Projection
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7BFullSimplexChains n d →ₗ[ℤ]
      terminalStage7RelativeChains n hn d :=
  (LinearMap.snd ℤ
    (terminalStage7BPresentChains n hn d)
    (terminalStage7RelativeChains n hn d)).comp
      (terminalStage7B2FullChainSplit n hn d).toLinearMap

/-- A linear section of the quotient on the level of chain GROUPS.
It is not claimed to be a chain map. -/
noncomputable def terminalStage7B2Section
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7RelativeChains n hn d →ₗ[ℤ]
      terminalStage7BFullSimplexChains n d :=
  (terminalStage7B2FullChainSplit n hn d).symm.toLinearMap.comp
    (LinearMap.inr ℤ
      (terminalStage7BPresentChains n hn d)
      (terminalStage7RelativeChains n hn d))

/-- A linear retraction of inclusion on the level of chain GROUPS. -/
noncomputable def terminalStage7B2Retraction
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7BFullSimplexChains n d →ₗ[ℤ]
      terminalStage7BPresentChains n hn d :=
  (LinearMap.fst ℤ
    (terminalStage7BPresentChains n hn d)
    (terminalStage7RelativeChains n hn d)).comp
      (terminalStage7B2FullChainSplit n hn d).toLinearMap

/-! ## 2. Exactness in each cardinality degree -/

/-- Applying the canonical splitting to an included chain yields (c, 0). -/
theorem terminalStage7B2_split_inclusion
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7BPresentChains n hn d) :
    terminalStage7B2FullChainSplit n hn d
        (terminalStage7B2Inclusion n hn d c) = (c, 0) := by
  change (terminalStage7B2FullChainSplit n hn d)
    ((terminalStage7B2FullChainSplit n hn d).symm (c, 0)) = _
  exact (terminalStage7B2FullChainSplit n hn d).apply_symm_apply (c, 0)

/-- Applying the canonical splitting to a relative section yields (0, c). -/
theorem terminalStage7B2_split_section
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7RelativeChains n hn d) :
    terminalStage7B2FullChainSplit n hn d
        (terminalStage7B2Section n hn d c) = (0, c) := by
  change (terminalStage7B2FullChainSplit n hn d)
    ((terminalStage7B2FullChainSplit n hn d).symm (0, c)) = _
  exact (terminalStage7B2FullChainSplit n hn d).apply_symm_apply (0, c)

/-- The composite of inclusion and quotient projection is exactly zero. -/
theorem terminalStage7B2_projection_inclusion
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7BPresentChains n hn d) :
    terminalStage7B2Projection n hn d
      (terminalStage7B2Inclusion n hn d c) = 0 := by
  change (terminalStage7B2FullChainSplit n hn d
    (terminalStage7B2Inclusion n hn d c)).2 = 0
  rw [terminalStage7B2_split_inclusion]

/-- The inclusion is injective, with the explicit left inverse given by
retraction to the present-face coordinate. -/
theorem terminalStage7B2_inclusion_injective
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    Function.Injective (terminalStage7B2Inclusion n hn d) := by
  intro a b hab
  have h := congrArg (terminalStage7B2FullChainSplit n hn d) hab
  rw [terminalStage7B2_split_inclusion, terminalStage7B2_split_inclusion] at h
  exact congrArg Prod.fst h

/-- The relative projection is surjective, with its explicit section. -/
theorem terminalStage7B2_projection_surjective
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    Function.Surjective (terminalStage7B2Projection n hn d) := by
  intro c
  refine ⟨terminalStage7B2Section n hn d c, ?_⟩
  change (terminalStage7B2FullChainSplit n hn d
    (terminalStage7B2Section n hn d c)).2 = c
  rw [terminalStage7B2_split_section]

/-- Every chain in the kernel of the quotient projection is uniquely
obtained from a chain carried by K. This is the NONTRIVIAL middle
exactness statement, not just `projection ∘ inclusion = 0`. -/
theorem terminalStage7B2_kernel_iff_inclusion_range
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7BFullSimplexChains n d) :
    terminalStage7B2Projection n hn d c = 0 ↔
      ∃ b : terminalStage7BPresentChains n hn d,
        terminalStage7B2Inclusion n hn d b = c := by
  constructor
  · intro hc
    refine ⟨(terminalStage7B2FullChainSplit n hn d c).1, ?_⟩
    apply (terminalStage7B2FullChainSplit n hn d).injective
    rw [terminalStage7B2_split_inclusion]
    apply Prod.ext
    · rfl
    · change (0 : terminalStage7RelativeChains n hn d) =
          (terminalStage7B2FullChainSplit n hn d c).2
      exact hc.symm
  · rintro ⟨b, rfl⟩
    exact terminalStage7B2_projection_inclusion n hn d b

/-- Actual short exact sequence of INTEGRAL CHAIN GROUPS in every degree.
This does not assert exactness in the category of chain complexes until
the signed boundary compatibility is checked. -/
theorem terminalStage7B2_degreewise_short_exact
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    Function.Injective (terminalStage7B2Inclusion n hn d) ∧
    (∀ c : terminalStage7BFullSimplexChains n d,
      terminalStage7B2Projection n hn d c = 0 ↔
        ∃ b : terminalStage7BPresentChains n hn d,
          terminalStage7B2Inclusion n hn d b = c) ∧
    Function.Surjective (terminalStage7B2Projection n hn d) := by
  exact ⟨terminalStage7B2_inclusion_injective n hn d,
    terminalStage7B2_kernel_iff_inclusion_range n hn d,
    terminalStage7B2_projection_surjective n hn d⟩

/-- The categorical kernel of the relative projection is exactly the
image of inclusion. This follows from the explicit normal-form argument,
not just a generator-counting equality. -/
theorem terminalStage7B2_range_eq_ker
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7B2Inclusion n hn d).range =
      (terminalStage7B2Projection n hn d).ker := by
  ext c
  change (∃ b : terminalStage7BPresentChains n hn d,
    terminalStage7B2Inclusion n hn d b = c) ↔
      terminalStage7B2Projection n hn d c = 0
  exact (terminalStage7B2_kernel_iff_inclusion_range n hn d c).symm

/-- The degreewise composition of the inclusion and quotient maps is
identically zero as a linear map, over the integers. -/
theorem terminalStage7B2_projection_comp_inclusion
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7B2Projection n hn d).comp
      (terminalStage7B2Inclusion n hn d) = 0 := by
  apply LinearMap.ext
  intro c
  exact terminalStage7B2_projection_inclusion n hn d c

/-- The quotient projection has a right inverse on the level of modules.
This is a degreewise fact only, not a splitting of chain complexes. -/
theorem terminalStage7B2_projection_section
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7RelativeChains n hn d) :
    terminalStage7B2Projection n hn d
      (terminalStage7B2Section n hn d c) = c := by
  change (terminalStage7B2FullChainSplit n hn d
    (terminalStage7B2Section n hn d c)).2 = c
  rw [terminalStage7B2_split_section]

/-- Inclusion is split injective at the level of modules. -/
theorem terminalStage7B2_retraction_inclusion
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7BPresentChains n hn d) :
    terminalStage7B2Retraction n hn d
      (terminalStage7B2Inclusion n hn d c) = c := by
  change (terminalStage7B2FullChainSplit n hn d
    (terminalStage7B2Inclusion n hn d c)).1 = c
  rw [terminalStage7B2_split_inclusion]

/-- The two split coordinates reconstruct every full-simplex chain.
This equation is not a homological splitting: the ordinary boundary
may have a nonzero off-diagonal term from missing to present faces. -/
theorem terminalStage7B2_reconstruct
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7BFullSimplexChains n d) :
    terminalStage7B2Inclusion n hn d
      (terminalStage7B2Retraction n hn d c) +
    terminalStage7B2Section n hn d
      (terminalStage7B2Projection n hn d c) = c := by
  apply (terminalStage7B2FullChainSplit n hn d).injective
  rw [map_add, terminalStage7B2_split_inclusion,
    terminalStage7B2_split_section]
  change ((terminalStage7B2FullChainSplit n hn d c).1,
      (0 : terminalStage7RelativeChains n hn d)) +
    ((0 : terminalStage7BPresentChains n hn d),
      (terminalStage7B2FullChainSplit n hn d c).2) =
      terminalStage7B2FullChainSplit n hn d c
  ext <;> simp

/-! ## 3. The relative chains vanish outside the five cardinality degrees -/

/-- The chain group is zero outside the exact range of missing faces. -/
theorem terminalStage7B2_relative_chains_zero_outside
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (hd : d < 2 * n - 4 ∨ 2 * n < d) :
    ∀ c : terminalStage7RelativeChains n hn d, c = 0 := by
  intro c
  exact terminalStage7_relativeChains_eq_zero_outside n hn d hd c

/-- Degreewise quotient projection is zero when every d-element subset
belongs to K; this is a consequence of the ACTUAL high skeleton. -/
theorem terminalStage7B2_projection_zero_low
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (hd : d ≤ 2 * n - 5)
    (c : terminalStage7BFullSimplexChains n d) :
    terminalStage7B2Projection n hn d c = 0 := by
  exact terminalStage7_relativeChains_eq_zero_low n hn d hd _

/-- In the skeletal range the present-face inclusion is a bijection:
there are no missing faces at all in those degrees. -/
theorem terminalStage7B2_inclusion_bijective_low
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (hd : d ≤ 2 * n - 5) :
    Function.Bijective (terminalStage7B2Inclusion n hn d) := by
  refine ⟨terminalStage7B2_inclusion_injective n hn d, ?_⟩
  intro c
  have hz := terminalStage7B2_projection_zero_low n hn d hd c
  exact (terminalStage7B2_kernel_iff_inclusion_range n hn d c).mp hz

/-! ## 4. Ordinary oriented simplicial boundaries on the two chain groups

These are independent of the relative differential. They really delete
one vertex from a finite simplex, with the orientation sign already used
throughout Stage 7. In particular, the ambient boundary is NOT defined
by transporting the relative boundary backwards along a splitting.
-/

/-- A facet of a (d+1)-vertex simplex of the full (2n−1)-simplex. -/
noncomputable def terminalStage7B2FullFacet
    (n d : ℕ)
    (s : terminalStage7BFullSimplexIndex n (d + 1))
    (v : Vertex n) (hv : v ∈ s.1) :
    terminalStage7BFullSimplexIndex n d := by
  classical
  refine ⟨s.1.erase v, ?_⟩
  have hc := Finset.card_erase_add_one hv
  rw [s.property] at hc
  omega

/-- The full-simplex facet really is deletion of the given vertex. -/
theorem terminalStage7B2FullFacet_val
    (n d : ℕ)
    (s : terminalStage7BFullSimplexIndex n (d + 1))
    (v : Vertex n) (hv : v ∈ s.1) :
    (terminalStage7B2FullFacet n d s v hv).1 = s.1.erase v := rfl

/-- Oriented integer boundary of one simplex in the full ambient simplex. -/
noncomputable def terminalStage7B2FullBoundaryGenerator
    (n d : ℕ)
    (s : terminalStage7BFullSimplexIndex n (d + 1)) :
    terminalStage7BFullSimplexChains n d := by
  classical
  exact s.1.attach.sum (fun w =>
    Finsupp.single (terminalStage7B2FullFacet n d s w.1 w.2)
      (terminalStage7IncidenceSign n s.1 w.1))

/-- The actual signed simplicial boundary on ALL d-faces, indexed by
number of vertices. -/
noncomputable def terminalStage7B2FullBoundary
    (n d : ℕ) :
    terminalStage7BFullSimplexChains n (d + 1) →ₗ[ℤ]
      terminalStage7BFullSimplexChains n d :=
  Finsupp.linearCombination ℤ (terminalStage7B2FullBoundaryGenerator n d)

/-- For a face actually belonging to K, removing a vertex produces
another face belonging to K. This uses the *actual* downward-closure
lemma of the Möbius cut complex. -/
noncomputable def terminalStage7B2PresentFacet
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn (d + 1))
    (v : Vertex n) (hv : v ∈ s.1) :
    terminalStage7BPresentIndex n hn d := by
  classical
  refine ⟨s.1.erase v, ?_, ?_⟩
  · have hc := Finset.card_erase_add_one hv
    rw [s.property.1] at hc
    omega
  · have hsub :
        ((s.1.erase v : Finset (Vertex n)) : Set (Vertex n)) ⊆
          (s.1 : Set (Vertex n)) := by
      intro x hx
      exact Finset.erase_subset v s.1 hx
    exact cutFace_downward_closed n (s.1 : Set (Vertex n))
      ((s.1.erase v : Finset (Vertex n)) : Set (Vertex n))
      hsub s.property.2

/-- A facet of a present face is represented by actual deletion. -/
theorem terminalStage7B2PresentFacet_val
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn (d + 1))
    (v : Vertex n) (hv : v ∈ s.1) :
    (terminalStage7B2PresentFacet n hn d s v hv).1 = s.1.erase v := rfl

/-- Oriented boundary of an actual simplex contained in the cut complex. -/
noncomputable def terminalStage7B2PresentBoundaryGenerator
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn (d + 1)) :
    terminalStage7BPresentChains n hn d := by
  classical
  exact s.1.attach.sum (fun w =>
    Finsupp.single (terminalStage7B2PresentFacet n hn d s w.1 w.2)
      (terminalStage7IncidenceSign n s.1 w.1))

/-- The *ordinary* signed simplicial boundary of K, as an integer
linear map. No quotient projection or surrogate is used in its definition. -/
noncomputable def terminalStage7B2PresentBoundary
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7BPresentChains n hn (d + 1) →ₗ[ℤ]
      terminalStage7BPresentChains n hn d :=
  Finsupp.linearCombination ℤ
    (terminalStage7B2PresentBoundaryGenerator n hn d)

/-- The underlying full-simplex facet of an actually present cut simplex
coincides with its facet in the full simplex. -/
theorem terminalStage7B2_full_present_facet_agree
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BPresentIndex n hn (d + 1))
    (v : Vertex n) (hv : v ∈ s.1) :
    (terminalStage7B2FullFacet n d
       ⟨s.1, s.property.1⟩ v hv).1 =
    (terminalStage7B2PresentFacet n hn d s v hv).1 := rfl

/-! ## 4. Separate the pending chain-level obligations from facts proved here

The Mathlib long exact homology sequence `ShortComplex.ShortExact.homology_exact₁/₂/₃`
requires a SHORT EXACT SEQUENCE OF CHAIN COMPLEXES. The degreewise
exactness proved above is necessary but not sufficient for its use.
One must additionally verify:

* square-zero for the ambient and present-face boundaries just defined;
* `d ∘ inclusion = inclusion ∘ d`;
* `d_relative ∘ projection = projection ∘ d`;
* compatibility with augmentations and homological indexing;
* contractibility of the full augmented simplex chain complex.

Those assertions are not supplied as unproved parameters or axioms here.
Therefore the resulting long exact homology sequence, and the desired
isomorphism between relative and shifted reduced absolute homology, are
NOT claimed at the end of this file.
-/

#check terminalStage7B2FullChainSplit
#check terminalStage7B2_degreewise_short_exact
#check terminalStage7B2_range_eq_ker
#check terminalStage7B2_reconstruct
#check terminalStage7B2_projection_zero_low
#check terminalStage7B2FullBoundary
#check terminalStage7B2PresentBoundary
#check terminalStage7RelativeChainComplex
#print axioms terminalStage7B2_degreewise_short_exact
#print axioms terminalStage7B2_range_eq_ker
#print axioms terminalStage7B2_inclusion_bijective_low

end MobiusTopology
