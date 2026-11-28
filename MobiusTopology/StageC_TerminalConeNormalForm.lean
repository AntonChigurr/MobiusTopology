import MobiusTopology.StageC_MobiusFullTwoPhaseCollapse
import MobiusTopology.StageC_GraphNormalForm
import Mathlib.Tactic

/-!
# C5 — exact normal form of a terminal graph-dual complex

This module proves that *if* a terminal complex retains the full low
skeleton and all root-containing faces one level above it, and has no
higher faces, then it is EXACTLY a cone plus its surviving top cells.

No axioms, sorry or admit are used. The assumptions are explicit and must
still be discharged for the concrete result of the two-phase collapse.
The retained cells are selected from the actual final complex; identifying
them with the complements of the non-tree graph edges is a separate theorem.

The file is not yet compiled in the user's pinned Lean/mathlib environment.
-/

namespace MobiusTopology
namespace StageC

/-- An exact size test for faces of the skeleton cone. -/
theorem skeletonConeCore_face_iff_erase
    (n d : ℕ) (a : Vertex n) (s : Finset (Vertex n)) :
    (skeletonConeCore n d a).IsFace (s : Set (Vertex n)) ↔
      (s.erase a).card ≤ d := by
  classical
  constructor
  · rintro ⟨t, ht, hsub⟩
    have hsmall : s.erase a ⊆ t := by
      intro v hv
      have hne : v ≠ a := (Finset.mem_erase.mp hv).1
      have hvs : v ∈ s := (Finset.mem_erase.mp hv).2
      have hlarge : v ∈ Set.insert a (t : Set (Vertex n)) := hsub hvs
      rcases (Set.mem_insert_iff.mp hlarge) with hEq | hvt
      · exact False.elim (hne hEq)
      · exact hvt
    exact (Finset.card_le_card hsmall).trans ht
  · intro hc
    refine ⟨s.erase a, hc, ?_⟩
    intro v hv
    by_cases hva : v = a
    · exact Set.mem_insert_iff.mpr (Or.inl hva)
    · apply Set.mem_insert_iff.mpr
      exact Or.inr (Finset.mem_erase.mpr ⟨hva, hv⟩)

/-- Any elementary collapse preserves every face strictly smaller than
    its deleted lower face. This is used when proving the low-skeleton
    invariant along the two-phase collapse chain. -/
theorem RemovablePair.after_preserves_short_face
    {n : ℕ} {K : CutComplex n} (p : RemovablePair n K)
    (s : Finset (Vertex n))
    (hs : K.IsFace (s : Set (Vertex n)))
    (hsmall : s.card < p.lower.card) :
    p.after.IsFace (s : Set (Vertex n)) := by
  change K.IsFace (s : Set (Vertex n)) ∧
    (s : Set (Vertex n)) ≠ (p.upper : Set (Vertex n)) ∧
    (s : Set (Vertex n)) ≠ (p.lower : Set (Vertex n))
  refine ⟨hs, ?_, ?_⟩
  · intro heq
    have hfin : s = p.upper := by exact_mod_cast heq
    have hc := congrArg Finset.card hfin
    have hsize := p.upper_card
    omega
  · intro heq
    have hfin : s = p.lower := by exact_mod_cast heq
    have hc := congrArg Finset.card hfin
    omega

/-- The maximal root-free faces actually surviving in a given complex. -/
noncomputable def terminalCriticalFaces
    (n d : ℕ) (a : Vertex n) (L : CutComplex n) :
    Finset (Finset (Vertex n)) := by
  classical
  exact Finset.univ.filter (fun F =>
    F.card = d + 1 ∧ a ∉ F ∧ L.IsFace (F : Set (Vertex n)))

theorem mem_terminalCriticalFaces_iff
    (n d : ℕ) (a : Vertex n) (L : CutComplex n)
    (F : Finset (Vertex n)) :
    F ∈ terminalCriticalFaces n d a L ↔
      F.card = d + 1 ∧ a ∉ F ∧
        L.IsFace (F : Set (Vertex n)) := by
  classical
  simp [terminalCriticalFaces]

/-- A fully constructed `ConeCellsNormalForm` using the surviving facets.
    The boundary and cone axioms are proved by `skeletonConeNormalForm`. -/
noncomputable def terminalConeNormalForm
    (n d : ℕ) (a : Vertex n) (L : CutComplex n) :
    ConeCellsNormalForm n :=
  skeletonConeNormalForm n d a (terminalCriticalFaces n d a L)
    (by
      intro F hF
      exact ((mem_terminalCriticalFaces_iff n d a L F).mp hF).1)
    (by
      intro F hF
      exact ((mem_terminalCriticalFaces_iff n d a L F).mp hF).2.1)

/-- **Normal-form theorem.** Under three precise face-size invariants,
    membership in L is exactly membership in the realized cone-plus-cells
    normal form. No graph-edge-count hypothesis enters this theorem. -/
theorem terminal_face_iff_cone_cells
    (n d : ℕ) (a : Vertex n) (L : CutComplex n)
    (hlow : ∀ s : Finset (Vertex n), s.card ≤ d →
      L.IsFace (s : Set (Vertex n)))
    (hroot : ∀ s : Finset (Vertex n), a ∈ s →
      s.card ≤ d + 1 → L.IsFace (s : Set (Vertex n)))
    (hhigh : ∀ s : Finset (Vertex n),
      L.IsFace (s : Set (Vertex n)) → s.card ≤ d + 1)
    (s : Finset (Vertex n)) :
    L.IsFace (s : Set (Vertex n)) ↔
      (terminalConeNormalForm n d a L).complex.IsFace
        (s : Set (Vertex n)) := by
  classical
  rw [ConeCellsNormalForm.face_iff_core_or_critical]
  change L.IsFace (s : Set (Vertex n)) ↔
    (skeletonConeCore n d a).IsFace (s : Set (Vertex n)) ∨
      s ∈ terminalCriticalFaces n d a L
  constructor
  · intro hs
    by_cases ha : a ∈ s
    · left
      apply (skeletonConeCore_face_iff_erase n d a s).2
      have hc : (s.erase a).card + 1 = s.card :=
        Finset.card_erase_add_one ha
      have hh := hhigh s hs
      omega
    · by_cases hsmall : s.card ≤ d
      · left
        apply (skeletonConeCore_face_iff_erase n d a s).2
        have heq : s.erase a = s := by simp [ha]
        simpa [heq] using hsmall
      · right
        apply (mem_terminalCriticalFaces_iff n d a L s).2
        have hh := hhigh s hs
        refine ⟨by omega, ha, hs⟩
  · intro h
    rcases h with hcore | hcrit
    · have hc := (skeletonConeCore_face_iff_erase n d a s).1 hcore
      by_cases ha : a ∈ s
      · have hcount : (s.erase a).card + 1 = s.card :=
          Finset.card_erase_add_one ha
        apply hroot s ha
        omega
      · have heq : s.erase a = s := by simp [ha]
        apply hlow s
        simpa [heq] using hc
    · exact ((mem_terminalCriticalFaces_iff n d a L s).1 hcrit).2.2

/-- Specialization to the intended dimension of the Möbius cut complex.
    The remaining hypotheses are the low-skeleton, root-middle, and
    no-top-faces invariants of the full two-phase chain. -/
theorem mobius_terminal_face_iff_cone_cells
    (n : ℕ) (_hn : 4 ≤ n)
    (L : CutComplex n)
    (a : Vertex n)
    (hlow : ∀ s : Finset (Vertex n), s.card ≤ 2*n-4 →
      L.IsFace (s : Set (Vertex n)))
    (hroot : ∀ s : Finset (Vertex n), a ∈ s →
      s.card ≤ (2*n-4)+1 → L.IsFace (s : Set (Vertex n)))
    (hhigh : ∀ s : Finset (Vertex n),
      L.IsFace (s : Set (Vertex n)) → s.card ≤ (2*n-4)+1)
    (s : Finset (Vertex n)) :
    L.IsFace (s : Set (Vertex n)) ↔
      (terminalConeNormalForm n (2*n-4) a L).complex.IsFace
        (s : Set (Vertex n)) := by
  exact terminal_face_iff_cone_cells n (2*n-4) a L
    hlow hroot hhigh s

end StageC
end MobiusTopology
