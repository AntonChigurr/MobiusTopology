import MobiusTopology.TerminalStage7SkeletonStrengthening
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic

/-!
# Stage 7 — the integral chain-basis bridge for combinatorial Alexander duality

This module formalizes the *degreewise* part of combinatorial Alexander
 duality for the ACTUAL Möbius 3-cut complex and its Alexander dual.

The relative chain group of the full simplex modulo the cut complex has
one generator for every missing cut face. Taking complements identifies
these generators with dual-complex faces, and hence with the basis of the
dual cochain group.  We prove this as an actual `ℤ`-linear equivalence
between free modules, in all degrees simultaneously.

We also prove the combinatorial reversal of the face-incidence relation:
inserting a vertex into a missing cut face removes the same vertex from
its complementary dual face. This is the support relation needed to
show that the differential is carried to the coboundary (up to signs).

IMPORTANT: This file does NOT yet prove the compatibility with the SIGNED
simplicial differentials, the resulting (co)homology isomorphism, or the
wedge-of-higher-spheres theorem. These require further arguments.

No sorry, admit, or new axioms. Intended for checking in the user's
existing Lake/Mathlib project; not compiled in the assistant environment.
-/

namespace MobiusTopology

/-! ## 1. Explicit complements in the original finite vertex set. -/

/-- The complement of a finite face, regarded as a subset of vertices,
    agrees with set-theoretic complement. -/
theorem terminalStage7_complement_coe
    (n : ℕ) (s : Finset (Vertex n)) :
    ((Finset.univ \ s : Finset (Vertex n)) : Set (Vertex n)) =
      (s : Set (Vertex n))ᶜ := by
  classical
  ext v
  simp

/-- A face and its complement partition the 2n-element vertex set. -/
theorem terminalStage7_complement_card_add
    (n : ℕ) (s : Finset (Vertex n)) :
    (Finset.univ \ s).card + s.card = 2 * n := by
  classical
  have hle : s.card ≤ 2 * n := by
    have h := Finset.card_le_card (Finset.subset_univ s)
    simpa only [Finset.card_univ, Vertex, Fintype.card_fin] using h
  rw [Finset.card_univ_sdiff]
  simp only [Vertex, Fintype.card_fin]
  omega

/-- Complementation is involutive on the actual vertex finsets. -/
theorem terminalStage7_complement_complement
    (n : ℕ) (s : Finset (Vertex n)) :
    Finset.univ \ (Finset.univ \ s) = s := by
  classical
  ext v
  simp

/-! ## 2. Missing cut faces and existing dual faces, indexed by size. -/

/-- An absent face of the cut complex with *exactly* d vertices.
    These index the basis of relative d-vertex simplex chains. -/
def terminalStage7MissingCutIndex (n : ℕ) (hn : n ≥ 4) (d : ℕ) :=
  {s : Finset (Vertex n) //
    s.card = d ∧
      ¬ (mobiusCutComplex n hn).IsFace (s : Set (Vertex n))}

/-- A dual-complex face with complementary size: its number of vertices
    plus d equals the total number of vertices, 2n. -/
def terminalStage7DualIndex (n : ℕ) (d : ℕ) :=
  {t : Finset (Vertex n) //
    t.card + d = 2 * n ∧
      (mobiusDualComplex n).IsFace (t : Set (Vertex n))}

noncomputable instance terminalStage7MissingCutIndex.instFintype
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    Fintype (terminalStage7MissingCutIndex n hn d) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

noncomputable instance terminalStage7DualIndex.instFintype
    (n : ℕ) (d : ℕ) :
    Fintype (terminalStage7DualIndex n d) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

/-- **Degreewise Alexander-dual generator equivalence**.
    This is an equivalence of the ACTUAL missing cut faces and
    the ACTUAL existing dual faces, not of placeholder predicates. -/
noncomputable def terminalStage7MissingDualEquiv
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    terminalStage7MissingCutIndex n hn d ≃
      terminalStage7DualIndex n d where
  toFun := fun s => by
    classical
    refine ⟨Finset.univ \ s.1, ?_⟩
    constructor
    · have hc := terminalStage7_complement_card_add n s.1
      have hsCard : s.1.card = d := s.property.1
      omega
    · change IsDualFace n
        ((Finset.univ \ s.1 : Finset (Vertex n)) : Set (Vertex n))
      rw [terminalStage7_complement_coe]
      change ¬ IsCutFace n ((s.1 : Set (Vertex n))ᶜ)ᶜ
      simpa [mobiusCutComplex] using s.property.2
  invFun := fun t => by
    classical
    refine ⟨Finset.univ \ t.1, ?_⟩
    constructor
    · have hc := terminalStage7_complement_card_add n t.1
      have htCard : t.1.card + d = 2 * n := t.property.1
      omega
    · change ¬ IsCutFace n
        ((Finset.univ \ t.1 : Finset (Vertex n)) : Set (Vertex n))
      rw [terminalStage7_complement_coe]
      exact t.property.2
  left_inv := by
    intro s
    apply Subtype.ext
    exact terminalStage7_complement_complement n s.1
  right_inv := by
    intro t
    apply Subtype.ext
    exact terminalStage7_complement_complement n t.1

/-! ## 3. Integral free modules and their basis vectors. -/

/-- An ACTUAL `ℤ`-linear equivalence of the degreewise free modules.
    Its source has a basis of absent d-vertex cut faces; its target has a
    basis of dual faces with complementary cardinality. -/
noncomputable def terminalStage7RelativeDualLinearEquiv
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    (terminalStage7MissingCutIndex n hn d →₀ ℤ) ≃ₗ[ℤ]
      (terminalStage7DualIndex n d →₀ ℤ) :=
  Finsupp.domLCongr (terminalStage7MissingDualEquiv n hn d)

/-- In particular, a single relative generator maps to precisely
    the complementary dual generator, with the same coefficient.
    (Signs for the boundary still have to be added separately.) -/
theorem terminalStage7RelativeDualLinearEquiv_single
    (n : ℕ) (hn : n ≥ 4) (d : ℕ)
    (s : terminalStage7MissingCutIndex n hn d) (a : ℤ) :
    terminalStage7RelativeDualLinearEquiv n hn d
      (Finsupp.single s a) =
        Finsupp.single (terminalStage7MissingDualEquiv n hn d s) a := by
  simp [terminalStage7RelativeDualLinearEquiv]

/-- The two finite bases have the same number of generators in every
    cardinality degree, including the empty cases. -/
theorem terminalStage7MissingDual_card_eq
    (n : ℕ) (hn : n ≥ 4) (d : ℕ) :
    Fintype.card (terminalStage7MissingCutIndex n hn d) =
      Fintype.card (terminalStage7DualIndex n d) := by
  classical
  exact Fintype.card_congr (terminalStage7MissingDualEquiv n hn d)

/-! ## 4. Reversal of incidence and face/coface operations. -/

/-- Complement reverses containment of finite subsets. -/
theorem terminalStage7_complement_subset_iff
    (n : ℕ) (s t : Finset (Vertex n)) :
    Finset.univ \ s ⊆ Finset.univ \ t ↔ t ⊆ s := by
  classical
  constructor
  · intro h v hv
    by_contra hvs
    have hcomp : v ∈ Finset.univ \ s :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvs⟩
    have hcomp' := h hcomp
    exact (Finset.mem_sdiff.mp hcomp').2 hv
  · intro h v hv
    have hvs : v ∉ s := (Finset.mem_sdiff.mp hv).2
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun hvt => hvs (h hvt)⟩

/-- Deleting a vertex from the original simplex inserts it into
    the complementary simplex. Holds even when the vertex is absent. -/
theorem terminalStage7_complement_erase
    (n : ℕ) (s : Finset (Vertex n)) (v : Vertex n) :
    Finset.univ \ (s.erase v) =
      insert v (Finset.univ \ s) := by
  classical
  ext x
  by_cases hx : x = v
  · subst x
    simp
  · simp [hx]

/-- Adding a vertex to the original simplex deletes that vertex from
    the complementary simplex. This is the incidence reversal used by
    the Alexander-duality signed differential. -/
theorem terminalStage7_complement_insert
    (n : ℕ) (s : Finset (Vertex n)) (v : Vertex n) :
    Finset.univ \ insert v s =
      (Finset.univ \ s).erase v := by
  classical
  ext x
  by_cases hx : x = v
  · subst x
    simp
  · simp [hx]

/-- Non-faces of the cut complex are upward closed: a larger simplex
    containing a missing face is still missing. -/
theorem terminalStage7_missingCut_upward
    (n : ℕ) (hn : n ≥ 4)
    (s t : Finset (Vertex n))
    (hsub : s ⊆ t)
    (hs : ¬ (mobiusCutComplex n hn).IsFace (s : Set (Vertex n))) :
    ¬ (mobiusCutComplex n hn).IsFace (t : Set (Vertex n)) := by
  intro ht
  apply hs
  have hsubset : (s : Set (Vertex n)) ⊆ (t : Set (Vertex n)) := by
    intro v hv
    exact hsub hv
  exact cutFace_downward_closed n (t : Set (Vertex n))
    (s : Set (Vertex n)) hsubset ht

/-- In particular every coface obtained by inserting a vertex into
    a missing cut face is also missing. -/
theorem terminalStage7_missingCut_insert
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) (v : Vertex n)
    (hs : ¬ (mobiusCutComplex n hn).IsFace (s : Set (Vertex n))) :
    ¬ (mobiusCutComplex n hn).IsFace
      ((insert v s : Finset (Vertex n)) : Set (Vertex n)) := by
  apply terminalStage7_missingCut_upward n hn s (insert v s)
  · intro x hx
    simp [hx]
  · exact hs

/-- Subfaces of actual dual faces are again actual dual faces.
    This is the differential-side partner of the preceding lemma. -/
theorem terminalStage7_dual_erase
    (n : ℕ) (s : Finset (Vertex n)) (v : Vertex n)
    (hs : (mobiusDualComplex n).IsFace (s : Set (Vertex n))) :
    (mobiusDualComplex n).IsFace
      ((s.erase v : Finset (Vertex n)) : Set (Vertex n)) := by
  change IsDualFace n ((s.erase v : Finset (Vertex n)) : Set (Vertex n))
  apply dualFace_downward_closed n (s : Set (Vertex n))
    ((s.erase v : Finset (Vertex n)) : Set (Vertex n))
  · intro x hx
    exact (Finset.mem_erase.mp hx).2
  · exact hs

/-- Key incidence statement: the complementary generator of an
    inserted missing coface is obtained from the dual generator
    by erasing exactly the same vertex. -/
theorem terminalStage7_relative_dual_incidence
    (n : ℕ) (s : Finset (Vertex n)) (v : Vertex n) :
    Finset.univ \ insert v s =
      (Finset.univ \ s).erase v :=
  terminalStage7_complement_insert n s v

/-! ## 5. The precise homological degree shift. -/

/-- An absent cut simplex on k+1 vertices corresponds to a dual
    simplex with 2n-k-1 vertices. Hence its dual dimension is
    2n-k-2, while the cohomological Alexander-duality degree is
    2n-k-3 after the one-degree relative/absolute shift. -/
theorem terminalStage7_missing_face_degree_shift
    (n : ℕ) (hn : n ≥ 4) (k : ℕ)
    (s : terminalStage7MissingCutIndex n hn (k + 1)) :
    (terminalStage7MissingDualEquiv n hn (k + 1) s).1.card =
      2 * n - (k + 1) := by
  have h := (terminalStage7MissingDualEquiv n hn (k + 1) s).property.1
  omega

#check terminalStage7_complement_card_add
#check terminalStage7MissingDualEquiv
#check terminalStage7RelativeDualLinearEquiv
#check terminalStage7RelativeDualLinearEquiv_single
#check terminalStage7MissingDual_card_eq
#check terminalStage7_complement_erase
#check terminalStage7_complement_insert
#check terminalStage7_missingCut_upward
#check terminalStage7_dual_erase
#check terminalStage7_missing_face_degree_shift

#print axioms terminalStage7MissingDualEquiv
#print axioms terminalStage7RelativeDualLinearEquiv
#print axioms terminalStage7_complement_insert
#print axioms terminalStage7_missingCut_insert

end MobiusTopology
