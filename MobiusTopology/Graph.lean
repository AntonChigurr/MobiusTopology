import Mathlib

/-!
# Möbius Ladder Graph
Formal definition and proof modules for M₂ₙ.
-/

namespace MobiusTopology

abbrev Vertex (n : ℕ) := Fin (2 * n)


def Adjacent (n : ℕ) (a b : Vertex n) : Prop :=
  n ≥ 2 ∧
  (b.val = a.val + 1 ∨
   a.val = b.val + 1 ∨
   (a.val = 0 ∧ b.val + 1 = 2 * n) ∨
   (b.val = 0 ∧ a.val + 1 = 2 * n) ∨
   b.val = a.val + n ∨
   a.val = b.val + n)

theorem adjacent_symmetric (n : ℕ) (a b : Vertex n) :
    Adjacent n a b → Adjacent n b a := by
  intro h
  unfold Adjacent at h ⊢
  simpa [or_assoc, or_left_comm, or_comm] using h

theorem adjacent_irrefl (n : ℕ) (a : Vertex n) :
    ¬ Adjacent n a a := by
  intro h
  rcases h with ⟨hn, h⟩
  have ha : a.val < 2 * n := a.isLt
  rcases h with h | h | h | h | h | h <;> omega

/-- The Möbius ladder as a simple graph. -/
def mobiusLadder (n : ℕ) : SimpleGraph (Vertex n) where
  Adj := Adjacent n
  symm := ⟨adjacent_symmetric n⟩
  loopless := ⟨adjacent_irrefl n⟩

#check mobiusLadder

example : (mobiusLadder 4).Adj (0 : Vertex 4) (1 : Vertex 4) := by
  unfold mobiusLadder Adjacent
  decide

example : (mobiusLadder 4).Adj (0 : Vertex 4) (4 : Vertex 4) := by
  unfold mobiusLadder Adjacent
  decide

example : ¬ (mobiusLadder 4).Adj (0 : Vertex 4) (2 : Vertex 4) := by
  unfold mobiusLadder Adjacent
  decide

end MobiusTopology
