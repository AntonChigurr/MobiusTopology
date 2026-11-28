import MobiusTopology.TerminalStage7B2Completion
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Tactic

/-!
# Stage 7 B2 — explicit contraction and acyclicity of the full simplex

The integral, augmented full-simplex chain complex is contracted by the
least-vertex cone. The resulting exactness is used for the connecting
homology isomorphism of the relative and present-face complexes.
-/

namespace MobiusTopology

private noncomputable def B2D_v (n : ℕ) (hn : n ≥ 4) : Vertex n :=
  terminalStage7B2C_coneVertex n hn

/-! ## 1: Vertex and deletion identities used in the contraction -/

private theorem B2D_insert_erase_other (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) (w : Vertex n)
    (hw : w ∈ s) (h : B2D_v n hn ∉ s) :
    (insert (B2D_v n hn) s).erase w =
      insert (B2D_v n hn) (s.erase w) := by
  classical
  have hne : B2D_v n hn ≠ w := by
    intro he
    exact h (he.symm ▸ hw)
  exact Finset.erase_insert_of_ne hne

private theorem B2D_erase_selected (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) (h : B2D_v n hn ∈ s) :
    insert (B2D_v n hn) (s.erase (B2D_v n hn)) = s := by
  classical
  exact Finset.insert_erase h

private theorem B2D_cone_not_mem_erase (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) (h : B2D_v n hn ∉ s) (w : Vertex n) :
    B2D_v n hn ∉ s.erase w := by
  exact fun hv => h (Finset.erase_subset w s hv)

private theorem B2D_cone_mem_erase_other (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) (h : B2D_v n hn ∈ s) (w : Vertex n)
    (hne : w ≠ B2D_v n hn) :
    B2D_v n hn ∈ s.erase w := by
  exact Finset.mem_erase.mpr ⟨hne.symm, h⟩

/-! ## 2: the exact orientation identities for the chosen vertex -/

private theorem B2D_sign_of_cone_vertex (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) :
    terminalStage7IncidenceSign n s (B2D_v n hn) = 1 := by
  exact terminalStage7B2C_coneVertex_incidence_one n hn s

private theorem B2D_sign_of_other_vertex (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) (w : Vertex n)
    (h : B2D_v n hn ∉ s) (hw : w ∈ s) :
    terminalStage7IncidenceSign n (insert (B2D_v n hn) s) w =
      -terminalStage7IncidenceSign n s w := by
  exact terminalStage7B2C_incidence_insert_coneVertex n hn s w h hw

/-! ## 3: The contraction on the integral simplex basis -/

/-- Convert a sum over the `attach` subtype to an ordinary finite sum.
    The `dite` is important: it prevents dependent rewriting of proofs
    that a deleted vertex belongs to a finite face. -/
private theorem B2D_sum_attach_to_dite
    {α : Type*} [DecidableEq α] {M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : (x : α) → x ∈ s → M) :
    (∑ x ∈ s.attach, f x.1 x.2) =
      ∑ x ∈ s, if hx : x ∈ s then f x hx else 0 := by
  classical
  rw [← Finset.sum_attach s
    (fun x => if hx : x ∈ s then f x hx else 0)]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [dite_eq_left x.2]

/-- The same boundary generator, with no dependent `attach` indices. -/
private theorem B2D_boundary_generator_as_dite
    (n d : ℕ) (s : terminalStage7BFullSimplexIndex n (d + 1)) :
    terminalStage7B2FullBoundaryGenerator n d s =
      ∑ w ∈ s.1,
        if hw : w ∈ s.1 then
          Finsupp.single (terminalStage7B2FullFacet n d s w hw)
            (terminalStage7IncidenceSign n s.1 w)
        else 0 := by
  classical
  unfold terminalStage7B2FullBoundaryGenerator
  exact B2D_sum_attach_to_dite s.1
    (fun w hw => Finsupp.single (terminalStage7B2FullFacet n d s w hw)
      (terminalStage7IncidenceSign n s.1 w))

/-- In degree zero, the sole basis simplex is empty, and its cone has
    boundary the empty simplex. This proves the augmentation case. -/
theorem terminalStage7B2D_contraction_zero
    (n : ℕ) (hn : n ≥ 4) :
    (terminalStage7B2FullBoundary n 0).comp
      (terminalStage7B2C_cone n hn 0) = LinearMap.id := by
  classical
  apply Finsupp.lhom_ext
  intro s a
  have hs : s.1 = ∅ := Finset.card_eq_zero.mp s.property
  have hnmem : B2D_v n hn ∉ s.1 := by simp [hs]
  have hbase :
      terminalStage7B2FullBoundary n 0
        (terminalStage7B2C_cone n hn 0 (Finsupp.single s (1 : ℤ))) =
      Finsupp.single s (1 : ℤ) := by
    rw [terminalStage7B2C_cone_single_one,
      terminalStage7B2C_cone_generator_single_of_notMem n hn 0 s hnmem,
      terminalStage7B2C_full_boundary_single_one]
    apply Finsupp.ext
    intro t
    rw [terminalStage7B2C_full_generator_coeff]
    have ht : t.1 = ∅ := Finset.card_eq_zero.mp t.property
    have heq : t = s := Subtype.ext (ht.trans hs.symm)
    subst t
    have hcone : (terminalStage7B2C_coneFace n hn 0 s hnmem).1 =
        {B2D_v n hn} := by
      change insert (B2D_v n hn) s.1 = _
      simp [hs]
    rw [hcone]
    -- The subtype of the singleton has precisely one element.
    -- Avoid `Finset.sum_attach`, whose rewrite pattern does not match
    -- a dependent integrand automatically.
    let q : {w : Vertex n //
        w ∈ ({B2D_v n hn} : Finset (Vertex n))} :=
      ⟨B2D_v n hn, by simp⟩
    have hattach :
        ({B2D_v n hn} : Finset (Vertex n)).attach = {q} := by
      apply Finset.ext
      intro w
      constructor
      · intro _
        apply Finset.mem_singleton.mpr
        apply Subtype.ext
        exact Finset.mem_singleton.mp w.property
      · intro _
        exact Finset.mem_attach _ _
    rw [hattach]
    simp [q, hs, B2D_sign_of_cone_vertex n hn]
  change terminalStage7B2FullBoundary n 0
    (terminalStage7B2C_cone n hn 0 (Finsupp.single s a)) =
    Finsupp.single s a
  calc
    _ = a • terminalStage7B2FullBoundary n 0
          (terminalStage7B2C_cone n hn 0 (Finsupp.single s (1 : ℤ))) := by
          rw [← Finsupp.smul_single_one s a, map_smul, map_smul]
    _ = a • Finsupp.single s (1 : ℤ) := congrArg (a • ·) hbase
    _ = Finsupp.single s a := Finsupp.smul_single_one s a

/-- The positive-degree contraction on a basis simplex. In particular,
    we avoid rewriting dependent membership proofs in a sum over `attach`;
    all sums are reindexed over ordinary vertices using `B2D_sum_attach_to_dite`. -/
theorem terminalStage7B2D_contraction_basis_succ
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7BFullSimplexIndex n (d + 1)) :
    terminalStage7B2FullBoundary n (d + 1)
        (terminalStage7B2C_cone n hn (d + 1)
          (Finsupp.single s (1 : ℤ))) +
      terminalStage7B2C_cone n hn d
        (terminalStage7B2FullBoundary n d
          (Finsupp.single s (1 : ℤ))) =
      Finsupp.single s (1 : ℤ) := by
  classical
  rw [terminalStage7B2C_cone_single_one,
    terminalStage7B2C_full_boundary_single_one,
    B2D_boundary_generator_as_dite n d s,
    map_sum]
  by_cases hv : B2D_v n hn ∈ s.1
  · rw [terminalStage7B2C_cone_generator_zero_of_mem n hn (d + 1) s hv]
    simp only [map_zero, zero_add]
    rw [Finset.sum_eq_single (B2D_v n hn)]
    · simp only [dite_eq_left hv]
      have hfac : B2D_v n hn ∉
          (terminalStage7B2FullFacet n d s (B2D_v n hn) hv).1 := by
        simp [terminalStage7B2FullFacet_val]
      rw [← Finsupp.smul_single_one
        (terminalStage7B2FullFacet n d s (B2D_v n hn) hv)
        (terminalStage7IncidenceSign n s.1 (B2D_v n hn))]
      rw [map_smul, terminalStage7B2C_cone_single_one,
        terminalStage7B2C_cone_generator_single_of_notMem n hn d _ hfac]
      have hindex : terminalStage7B2C_coneFace n hn d
          (terminalStage7B2FullFacet n d s (B2D_v n hn) hv) hfac = s := by
        apply Subtype.ext
        change insert (B2D_v n hn) (s.1.erase (B2D_v n hn)) = s.1
        exact B2D_erase_selected n hn s.1 hv
      rw [hindex, B2D_sign_of_cone_vertex]
      simp
    · intro w hw hne
      simp only [dite_eq_left hw]
      have hmem : B2D_v n hn ∈
          (terminalStage7B2FullFacet n d s w hw).1 := by
        simp only [terminalStage7B2FullFacet_val]
        exact B2D_cone_mem_erase_other n hn s.1 hv w hne
      rw [← Finsupp.smul_single_one
        (terminalStage7B2FullFacet n d s w hw)
        (terminalStage7IncidenceSign n s.1 w)]
      rw [map_smul, terminalStage7B2C_cone_single_one,
        terminalStage7B2C_cone_generator_zero_of_mem n hn d _ hmem]
      simp
    · intro hne
      exact False.elim (hne hv)
  · rw [terminalStage7B2C_cone_generator_single_of_notMem n hn (d + 1) s hv]
    rw [terminalStage7B2C_full_boundary_single_one]
    let u := terminalStage7B2C_coneFace n hn (d + 1) s hv
    change terminalStage7B2FullBoundaryGenerator n (d + 1) u + _ = _
    rw [B2D_boundary_generator_as_dite n (d + 1) u]
    let v : Vertex n := B2D_v n hn
    let F : Vertex n → terminalStage7BFullSimplexChains n (d + 1) :=
      fun w => if hw : w ∈ insert v s.1 then
        Finsupp.single (terminalStage7B2FullFacet n (d + 1) u w hw)
          (terminalStage7IncidenceSign n u.1 w)
      else 0
    let G : Vertex n → terminalStage7BFullSimplexChains n (d + 1) :=
      fun w => terminalStage7B2C_cone n hn d
        (if hw : w ∈ s.1 then
          Finsupp.single (terminalStage7B2FullFacet n d s w hw)
            (terminalStage7IncidenceSign n s.1 w)
        else 0)
    change (∑ w ∈ insert v s.1, F w) + (∑ w ∈ s.1, G w) =
      Finsupp.single s (1 : ℤ)
    have hv' : v ∉ s.1 := hv
    rw [Finset.sum_insert hv']
    have hmain : F v = Finsupp.single s (1 : ℤ) := by
      change (if hw : v ∈ insert v s.1 then
        Finsupp.single (terminalStage7B2FullFacet n (d + 1) u v hw)
          (terminalStage7IncidenceSign n u.1 v)
        else 0) = _
      simp only [dite_eq_left (Finset.mem_insert_self v s.1)]
      have hf : terminalStage7B2FullFacet n (d + 1) u v
        (Finset.mem_insert_self v s.1) = s := by
        apply Subtype.ext
        change (insert v s.1).erase v = s.1
        exact Finset.erase_insert hv'
      rw [hf]
      change Finsupp.single s (terminalStage7IncidenceSign n u.1 v) = _
      rw [show terminalStage7IncidenceSign n u.1 v = 1 from
        B2D_sign_of_cone_vertex n hn u.1]
    have hcancel : (∑ w ∈ s.1, (F w + G w)) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      have hi : w ∈ insert v s.1 := Finset.mem_insert_of_mem hw
      simp only [F, G, dite_eq_left hi, dite_eq_left hw]
      change Finsupp.single (terminalStage7B2FullFacet n (d + 1) u w hi)
        (terminalStage7IncidenceSign n u.1 w) +
        terminalStage7B2C_cone n hn d
          (Finsupp.single (terminalStage7B2FullFacet n d s w hw)
            (terminalStage7IncidenceSign n s.1 w)) = 0
      have hnot : B2D_v n hn ∉
          (terminalStage7B2FullFacet n d s w hw).1 := by
        simpa [terminalStage7B2FullFacet_val] using
          B2D_cone_not_mem_erase n hn s.1 hv w
      rw [← Finsupp.smul_single_one
        (terminalStage7B2FullFacet n d s w hw)
        (terminalStage7IncidenceSign n s.1 w)]
      rw [map_smul, terminalStage7B2C_cone_single_one,
        terminalStage7B2C_cone_generator_single_of_notMem n hn d _ hnot]
      have heq : terminalStage7B2FullFacet n (d + 1) u w hi =
          terminalStage7B2C_coneFace n hn d
            (terminalStage7B2FullFacet n d s w hw) hnot := by
        apply Subtype.ext
        change (insert v s.1).erase w = insert v (s.1.erase w)
        exact B2D_insert_erase_other n hn s.1 w hw hv
      rw [heq]
      rw [show terminalStage7IncidenceSign n u.1 w =
           -terminalStage7IncidenceSign n s.1 w from
        B2D_sign_of_other_vertex n hn s.1 w hv hw]
      simp
    rw [hmain, add_assoc, ← Finset.sum_add_distrib, hcancel, add_zero]

/-! ## 4: Chain-map extension to arbitrary integer chains -/

theorem terminalStage7B2D_contraction_succ
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7BFullSimplexChains n (d + 1)) :
    terminalStage7B2FullBoundary n (d + 1)
        (terminalStage7B2C_cone n hn (d + 1) c) +
      terminalStage7B2C_cone n hn d
        (terminalStage7B2FullBoundary n d c) = c := by
  classical
  let T : terminalStage7BFullSimplexChains n (d + 1) →ₗ[ℤ]
      terminalStage7BFullSimplexChains n (d + 1) :=
    (terminalStage7B2FullBoundary n (d + 1)).comp
      (terminalStage7B2C_cone n hn (d + 1)) +
    (terminalStage7B2C_cone n hn d).comp
      (terminalStage7B2FullBoundary n d)
  have hlin : T = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro s a
    change T (Finsupp.single s a) = Finsupp.single s a
    have hbase : T (Finsupp.single s (1 : ℤ)) =
        Finsupp.single s (1 : ℤ) := by
      dsimp [T]
      simpa only [LinearMap.add_apply, LinearMap.comp_apply] using
        (terminalStage7B2D_contraction_basis_succ n hn d s)
    calc
      T (Finsupp.single s a) =
          T (a • Finsupp.single s (1 : ℤ)) := by
            rw [Finsupp.smul_single_one]
      _ = a • T (Finsupp.single s (1 : ℤ)) := map_smul _ _ _
      _ = a • Finsupp.single s (1 : ℤ) := by rw [hbase]
      _ = Finsupp.single s a := Finsupp.smul_single_one s a
  exact congrArg (fun f : terminalStage7BFullSimplexChains n (d + 1) →ₗ[ℤ]
    terminalStage7BFullSimplexChains n (d + 1) => f c) hlin

/-! ## 5: Final exactness and vanishing of the full augmented homology -/

/-- The augmented full-simplex boundary is surjective onto the
empty-face degree: the cone supplies a genuine section. -/
theorem terminalStage7B2D_full_boundary_surjective_zero
    (n : ℕ) (hn : n ≥ 4) :
    Function.Surjective (terminalStage7B2FullBoundary n 0) := by
  intro c
  refine ⟨terminalStage7B2C_cone n hn 0 c, ?_⟩
  have h := terminalStage7B2D_contraction_zero n hn
  exact congrArg (fun f : terminalStage7BFullSimplexChains n 0 →ₗ[ℤ]
      terminalStage7BFullSimplexChains n 0 => f c) h

/-- An integral full-simplex chain in positive cardinality degree is a
cycle if and only if it is a boundary. The nontrivial implication is
obtained by applying the explicit cone to a cycle and using the contraction
identity. -/
theorem terminalStage7B2D_full_cycle_iff_boundary
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (c : terminalStage7BFullSimplexChains n (d + 1)) :
    terminalStage7B2FullBoundary n d c = 0 ↔
      ∃ b : terminalStage7BFullSimplexChains n (d + 2),
        terminalStage7B2FullBoundary n (d + 1) b = c := by
  constructor
  · intro hc
    refine ⟨terminalStage7B2C_cone n hn (d + 1) c, ?_⟩
    have h := terminalStage7B2D_contraction_succ n hn d c
    rw [hc, map_zero, add_zero] at h
    exact h
  · rintro ⟨b, rfl⟩
    have hs := terminalStage7B2C_full_boundary_sq_zero n d
    have heq := congrArg (fun f :
      terminalStage7BFullSimplexChains n (d + 2) →ₗ[ℤ]
        terminalStage7BFullSimplexChains n d => f b) hs
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using heq

/-- An augmented simplex has zero homology in degree zero as well: the
singleton corresponding to the distinguished vertex bounds its empty face.
The remaining degrees follow from the explicit cycle/boundary identity. -/
theorem terminalStage7B2D_full_exactAt
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7B2C_fullChainComplex n).ExactAt d := by
  classical
  let K := terminalStage7B2C_fullChainComplex n
  cases d with
  | zero =>
    apply (K.exactAt_iff' 1 0 0 (by simp) (by simp)).2
    apply (CategoryTheory.ShortComplex.moduleCat_exact_iff_range_eq_ker _).2
    -- Work with the underlying linear maps, not the expanded category
    -- structure of `ModuleCat` and its coercions.
    change (terminalStage7B2FullBoundary n 0).range =
      (0 : terminalStage7BFullSimplexChains n 0 →ₗ[ℤ]
           terminalStage7BFullSimplexChains n 0).ker
    apply Submodule.ext
    intro c
    constructor
    · intro _
      simp
    · intro _
      obtain ⟨b, hb⟩ := terminalStage7B2D_full_boundary_surjective_zero n hn c
      exact ⟨b, hb⟩
  | succ d =>
    apply (K.exactAt_iff' (d + 2) (d + 1) d (by simp) (by simp)).2
    apply (CategoryTheory.ShortComplex.moduleCat_exact_iff_range_eq_ker _).2
    -- Prove equality of range and kernel for the genuine linear
    -- differentials first, independently of the categorical presentation.
    have hlinear :
        (terminalStage7B2FullBoundary n (d + 1)).range =
          (terminalStage7B2FullBoundary n d).ker := by
      apply Submodule.ext
      intro c
      change (∃ b, terminalStage7B2FullBoundary n (d + 1) b = c) ↔
        terminalStage7B2FullBoundary n d c = 0
      exact (terminalStage7B2D_full_cycle_iff_boundary n hn d c).symm
    -- Explicitly identify both categorical differentials with the
    -- concrete integral boundary maps. `of_d` requires the source
    -- index to have the syntactic form `j + 1`.
    have hf :
        (terminalStage7B2C_fullChainComplex n).d (d + 2) (d + 1) =
          ModuleCat.ofHom (terminalStage7B2FullBoundary n (d + 1)) := by
      change (ChainComplex.of
          (terminalStage7B2C_fullModule n)
          (terminalStage7B2C_fullModuleBoundary n)
          (terminalStage7B2C_fullModuleBoundary_comp_eq_zero n)).d
          (d + 2) (d + 1) =
        terminalStage7B2C_fullModuleBoundary n (d + 1)
      exact ChainComplex.of_d _ _ _
    have hg :
        (terminalStage7B2C_fullChainComplex n).d (d + 1) d =
          ModuleCat.ofHom (terminalStage7B2FullBoundary n d) := by
      change (ChainComplex.of
          (terminalStage7B2C_fullModule n)
          (terminalStage7B2C_fullModuleBoundary n)
          (terminalStage7B2C_fullModuleBoundary_comp_eq_zero n)).d
          (d + 1) d =
        terminalStage7B2C_fullModuleBoundary n d
      exact ChainComplex.of_d _ _ _
    change (ModuleCat.Hom.hom
        ((terminalStage7B2C_fullChainComplex n).d (d + 2) (d + 1))).range =
      (ModuleCat.Hom.hom
        ((terminalStage7B2C_fullChainComplex n).d (d + 1) d)).ker
    rw [hf, hg]
    change (terminalStage7B2FullBoundary n (d + 1)).range =
      (terminalStage7B2FullBoundary n d).ker
    exact hlinear

/-- Unconditional acyclicity of the full augmented integer simplex. -/
theorem terminalStage7B2D_full_homology_isZero
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    CategoryTheory.Limits.IsZero
      ((terminalStage7B2C_fullChainComplex n).homology d) := by
  exact ((terminalStage7B2C_fullChainComplex n).exactAt_iff_isZero_homology d).1
    (terminalStage7B2D_full_exactAt n hn d)

/-! ## 6: The unconditional isomorphism required to close B2 -/

/-- **The B2 result, without extra acyclicity hypotheses.** The degree
of a chain is the number of vertices; thus the connecting isomorphism
has the indicated +1 cardinality-degree shift. Because the chain
complex is augmented, this computes REDUCED simplicial homology. -/
noncomputable def terminalStage7B2D_unconditional_homology_shift
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7RelativeChainComplex n hn).homology (d + 1) ≅
      (terminalStage7B2C_presentChainComplex n hn).homology d :=
  terminalStage7B2C_homologyShift_of_full_acyclic n hn d
    (terminalStage7B2D_full_homology_isZero n hn (d + 1))
    (terminalStage7B2D_full_homology_isZero n hn d)

#print axioms terminalStage7B2D_contraction_zero
#print axioms terminalStage7B2D_contraction_succ
#print axioms terminalStage7B2D_full_homology_isZero
#print axioms terminalStage7B2D_unconditional_homology_shift

end MobiusTopology
