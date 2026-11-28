import MobiusTopology.GeometricRealization
import Mathlib.Tactic

/-!
# C5 Part I: elementary collapses and combinatorial Alexander duality

A genuine simplicial free pair can be deleted without violating downward
closure. Taking the complement of the two removed faces adds exactly their
dual faces. The next C5 module must connect this to the already existing
geometric collapse certificates and to the explicit Mobius sequence.

No sorry, admit, or added axioms. Not compiled locally.
-/

namespace MobiusTopology
namespace StageC

/-- An elementary removable pair, specified by its unique-cofaces
    condition. A nonempty lower face ensures the empty simplex survives. -/
structure RemovablePair (n : ℕ) (K : CutComplex n) where
  upper : Finset (Vertex n)
  lower : Finset (Vertex n)
  lower_nonempty : lower.Nonempty
  lower_subset_upper : lower ⊆ upper
  upper_face : K.IsFace (upper : Set (Vertex n))
  upper_card : upper.card = lower.card + 1
  cofaces_only :
    ∀ s : Set (Vertex n), K.IsFace s →
      (lower : Set (Vertex n)) ⊆ s →
      s = (lower : Set (Vertex n)) ∨ s = (upper : Set (Vertex n))

/-- Removing a free pair leaves a genuine simplicial complex. -/
def RemovablePair.after {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) : CutComplex n where
  IsFace := fun s =>
    K.IsFace s ∧
      s ≠ (p.upper : Set (Vertex n)) ∧
      s ≠ (p.lower : Set (Vertex n))
  empty_face := by
    have hupper : (p.upper : Set (Vertex n)).Nonempty := by
      rcases p.lower_nonempty with ⟨v, hv⟩
      exact ⟨v, p.lower_subset_upper hv⟩
    have hlower : (p.lower : Set (Vertex n)).Nonempty := by
      rcases p.lower_nonempty with ⟨v, hv⟩
      exact ⟨v, hv⟩
    refine ⟨K.empty_face, ?_, ?_⟩
    · intro heq
      rcases hupper with ⟨v, hv⟩
      have hfalse : v ∈ (∅ : Set (Vertex n)) := by
        rw [heq]
        exact hv
      exact hfalse
    · intro heq
      rcases hlower with ⟨v, hv⟩
      have hfalse : v ∈ (∅ : Set (Vertex n)) := by
        rw [heq]
        exact hv
      exact hfalse
  downward_closed := by
    intro s t hts hs
    have hno : ¬ (p.lower : Set (Vertex n)) ⊆ s := by
      intro hsubset
      rcases p.cofaces_only s hs.1 hsubset with hlower | hupper
      · exact hs.2.2 hlower
      · exact hs.2.1 hupper
    refine ⟨K.downward_closed s t hts hs.1, ?_, ?_⟩
    · intro hupper
      apply hno
      calc
        (p.lower : Set (Vertex n)) ⊆ (p.upper : Set (Vertex n)) := by
          exact_mod_cast p.lower_subset_upper
        _ = t := hupper.symm
        _ ⊆ s := hts
    · intro hlower
      apply hno
      calc
        (p.lower : Set (Vertex n)) = t := hlower.symm
        _ ⊆ s := hts

/-- The actual pair-removal face predicate. -/
theorem RemovablePair.after_face_iff
    {n : ℕ} {K : CutComplex n} (p : RemovablePair n K)
    (s : Set (Vertex n)) :
    p.after.IsFace s ↔
      (K.IsFace s ∧
        s ≠ (p.upper : Set (Vertex n)) ∧
        s ≠ (p.lower : Set (Vertex n))) := by
  rfl

/-- Membership in the (combinatorial) Alexander dual, expressed directly
    on finite complements. No homological duality is involved. -/
def dualFace (n : ℕ) (K : CutComplex n)
    (s : Finset (Vertex n)) : Prop :=
  ¬ K.IsFace (((Finset.univ \ s : Finset (Vertex n))) : Set (Vertex n))

/-- Deleting the pair (upper, lower) adds exactly the two corresponding
    complementary faces on the Alexander-dual side. -/
theorem RemovablePair.dualFace_after_iff
    {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K) (s : Finset (Vertex n)) :
    dualFace n p.after s ↔
      dualFace n K s ∨
      (((Finset.univ \ s : Finset (Vertex n)) : Set (Vertex n)) =
         (p.upper : Set (Vertex n))) ∨
      (((Finset.univ \ s : Finset (Vertex n)) : Set (Vertex n)) =
         (p.lower : Set (Vertex n))) := by
  dsimp [dualFace, RemovablePair.after]
  tauto

/-- In a finite vertex set, taking complements reverses the operation
    of adjoining one vertex. -/
theorem univ_sdiff_insert_eq_erase
    {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (a : α) :
    Finset.univ \ insert a s = (Finset.univ \ s).erase a := by
  ext v
  by_cases hv : v = a
  · subst v
    simp
  · simp [hv]

/-- If a is not already present, the larger complementary face is obtained
    by adjoining a to the complement of the larger original face. -/
theorem univ_sdiff_eq_insert_sdiff_insert
    {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (a : α) (ha : a ∉ s) :
    Finset.univ \ s = insert a (Finset.univ \ insert a s) := by
  ext v
  by_cases hv : v = a
  · subst v
    simp [ha]
  · simp [hv]

end StageC
end MobiusTopology
