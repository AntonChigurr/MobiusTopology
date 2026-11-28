import MobiusTopology.TriangleCollapseChain

/-!
# Cardinality and arithmetic of collapse indices

Extracted from `SecondStageCollapses.lean` lines 4573-4716.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- There are exactly n - 1 valid
    third-cycle collapse indices. -/
theorem secondStageThirdCycleIndices_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleIndices n).card =
      n - 1 := by
  classical
  let f : Fin (n - 1) → Fin n :=
    fun k => ⟨k.val, by omega⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Fin.ext
    simpa [f] using congrArg Fin.val h
  have hset :
      secondStageThirdCycleIndices n =
        (Finset.univ :
          Finset (Fin (n - 1))).image f := by
    ext i
    rw [mem_secondStageThirdCycleIndices_iff]
    constructor
    · intro hi
      apply Finset.mem_image.mpr
      refine ⟨⟨i.val, by omega⟩,
        Finset.mem_univ _, ?_⟩
      apply Fin.ext
      rfl
    · intro hi
      obtain ⟨j, _, hji⟩ :=
        Finset.mem_image.mp hi
      have hv : j.val = i.val := by
        simpa [f] using congrArg Fin.val hji
      have hjbound : j.val < n - 1 :=
        j.isLt
      omega
  calc
    (secondStageThirdCycleIndices n).card =
        ((Finset.univ :
          Finset (Fin (n - 1))).image f).card := by
            rw [hset]
    _ = (Finset.univ :
          Finset (Fin (n - 1))).card :=
            Finset.card_image_of_injective _ hinj
    _ = n - 1 := by simp

/-- The valid third-cycle indices
    are exactly all indices except
    the final one. -/
theorem secondStageThirdCycleIndices_eq_erase_last
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdCycleIndices n =
      (Finset.univ : Finset (Fin n)).erase
        (⟨n - 1, by omega⟩ : Fin n) := by
  classical
  ext i
  rw [mem_secondStageThirdCycleIndices_iff]
  simp only [
    Finset.mem_erase,
    Finset.mem_univ,
    and_true
  ]
  constructor
  · intro hi heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  · intro hne
    have hiLt : i.val < n := i.isLt
    by_contra hbound
    have hv : i.val = n - 1 := by
      omega
    apply hne
    apply Fin.ext
    exact hv

/-- The last third-stage triangle
    consists of vertices 0, n, n+1. -/
theorem secondStageThirdTriangle_last_eq
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdTriangle n hn
      (⟨n - 1, by omega⟩ : Fin n) =
    ({squareIndexVertex n hn n,
      squareIndexVertex n hn (n + 1),
      squareIndexVertex n hn 0} :
      Finset (Vertex n)) := by
  classical
  let j : Fin n := ⟨n - 1, by omega⟩
  have hbase1 :
      (⟨1, by omega⟩ : Vertex n) =
        squareIndexVertex n hn 1 := by
    apply Fin.ext
    change 1 = 1 % (2 * n)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hbase2 :
      (⟨2, by omega⟩ : Vertex n) =
        squareIndexVertex n hn 2 := by
    apply Fin.ext
    change 2 = 2 % (2 * n)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hR1 :
      squareRotation n hn j
        (⟨1, by omega⟩ : Vertex n) =
      squareIndexVertex n hn n := by
    rw [hbase1]
    rw [squareRotation_index_vertex n hn j 1]
    have hv : j.val + 1 = n := by
      dsimp [j]
      omega
    rw [hv]
  have hR2 :
      squareRotation n hn j
        (⟨2, by omega⟩ : Vertex n) =
      squareIndexVertex n hn (n + 1) := by
    rw [hbase2]
    rw [squareRotation_index_vertex n hn j 2]
    have hv : j.val + 2 = n + 1 := by
      dsimp [j]
      omega
    rw [hv]
  have hRq :
      squareRotation n hn j
        (squareIndexVertex n hn (n + 1)) =
      squareIndexVertex n hn 0 := by
    rw [squareRotation_index_vertex
      n hn j (n + 1)]
    apply Fin.ext
    change
      (j.val + (n + 1)) % (2 * n) =
        0 % (2 * n)
    have hv :
        j.val + (n + 1) = 2 * n := by
      dsimp [j]
      omega
    rw [hv]
    simp
  change
    ({squareRotation n hn j
        (⟨1, by omega⟩ : Vertex n),
      squareRotation n hn j
        (⟨2, by omega⟩ : Vertex n),
      squareRotation n hn j
        (squareIndexVertex n hn (n + 1))} :
        Finset (Vertex n)) = _
  rw [hR1, hR2, hRq]

end MobiusTopology
