import MobiusTopology.Collapses

/-!
# Canonical squares and rotation definitions

Original declarations and proofs from `SquareFamilies.lean`.
-/

namespace MobiusTopology

/-- A vertex indexed modulo 2*n. -/
def squareIndexVertex
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) : Vertex n :=
  ⟨k % (2 * n), Nat.mod_lt k (by omega)⟩

/-- The i-th canonical square in M_(2n). -/
def squareAt
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {squareIndexVertex n hn i.val,
   squareIndexVertex n hn (i.val + 1),
   squareIndexVertex n hn (i.val + n + 1),
   squareIndexVertex n hn (i.val + n)}

/-- The chosen triangular subface of square i. -/
def triangleAt
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {squareIndexVertex n hn i.val,
   squareIndexVertex n hn (i.val + 1),
   squareIndexVertex n hn (i.val + n + 1)}

/-- The chosen triangle is contained in its square. -/
theorem triangleAt_subset_squareAt
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    triangleAt n hn i ⊆ squareAt n hn i := by
  intro x hx
  simp only [triangleAt,
    Finset.mem_insert,
    Finset.mem_singleton] at hx
  simp only [squareAt,
    Finset.mem_insert,
    Finset.mem_singleton]
  tauto

/-- Rotate the vertices of M_(2n) by i positions. -/
def squareRotation
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    Equiv.Perm (Vertex n) :=
  finCycle (squareIndexVertex n hn i.val)

/-- Every cyclic rotation is a bijection. -/
theorem squareRotation_bijective
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    Function.Bijective (squareRotation n hn i) := by
  exact (squareRotation n hn i).bijective

/-- Rotation adds i modulo 2*n. -/
theorem squareRotation_apply
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (v : Vertex n) :
    squareRotation n hn i v =
      v + squareIndexVertex n hn i.val := by
  simpa only [squareRotation] using
    (finCycle_apply
      (squareIndexVertex n hn i.val) v)

/-- The inverse rotation subtracts i modulo 2*n. -/
theorem squareRotation_symm_apply
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (v : Vertex n) :
    (squareRotation n hn i).symm v =
      v - squareIndexVertex n hn i.val := by
  simpa only [squareRotation] using
    (finCycle_symm_apply
      (squareIndexVertex n hn i.val) v)


/-- Rotation preserves both the cycle step
    and the opposite-vertex step. -/
theorem squareRotation_preserves_steps
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (v : Vertex n) :
    (squareRotation n hn i
        (v + (⟨1, by omega⟩ : Vertex n)) =
      squareRotation n hn i v +
        (⟨1, by omega⟩ : Vertex n)) ∧
    (squareRotation n hn i
        (v + (⟨n, by omega⟩ : Vertex n)) =
      squareRotation n hn i v +
        (⟨n, by omega⟩ : Vertex n)) := by
  constructor
  · simp only [squareRotation_apply]
    ac_rfl
  · simp only [squareRotation_apply]
    ac_rfl

end MobiusTopology
