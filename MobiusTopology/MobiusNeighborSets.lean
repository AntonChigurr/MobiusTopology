import MobiusTopology.ConnectedTripleGeometry

/-!
# Neighbor sets, cyclic rotations, and degree three

Extracted from the original `SequentialCollapses.lean`.
Original declaration identifiers and proof bodies are unchanged.
-/

namespace MobiusTopology

/-- The finite set of neighbors of a vertex
    in the Mobius ladder. -/
noncomputable def mobiusNeighbors
    (n : ℕ) (v : Vertex n) :
    Finset (Vertex n) := by
  classical
  exact
    (Finset.univ : Finset (Vertex n)).filter
      (fun w => Adjacent n v w)

/-- A vertex belongs to the neighbor set
    iff it is adjacent to the center. -/
theorem mem_mobiusNeighbors_iff
    (n : ℕ)
    (v w : Vertex n) :
    w ∈ mobiusNeighbors n v ↔
      Adjacent n v w := by
  classical
  simp [mobiusNeighbors]

#check mobiusNeighbors
#check mem_mobiusNeighbors_iff

/-- The zero vertex has exactly
    the three expected neighbors. -/
theorem mobiusNeighbors_zero_eq
    (n : ℕ) (hn : n ≥ 4) :
    mobiusNeighbors n
      (⟨0, by omega⟩ : Vertex n) =
    ({(⟨1, by omega⟩ : Vertex n),
      (⟨n, by omega⟩ : Vertex n),
      (⟨2 * n - 1, by omega⟩ : Vertex n)} :
        Finset (Vertex n)) := by
  ext b
  simp only [
    mem_mobiusNeighbors_iff,
    Finset.mem_insert,
    Finset.mem_singleton
  ]
  constructor
  · exact adjacent_zero_cases n hn b
  · intro hb
    rcases hb with h | h | h
    · subst b
      unfold Adjacent
      dsimp
      omega
    · subst b
      unfold Adjacent
      dsimp
      omega
    · subst b
      unfold Adjacent
      dsimp
      omega

#check mobiusNeighbors_zero_eq

/-- Vertex zero has exactly three neighbors
    in the Mobius ladder for n >= 4. -/
theorem mobiusNeighbors_zero_card_three
    (n : ℕ) (hn : n ≥ 4) :
    (mobiusNeighbors n
      (⟨0, by omega⟩ : Vertex n)).card = 3 := by
  rw [mobiusNeighbors_zero_eq n hn]
  have h1n :
      (⟨1, by omega⟩ : Vertex n) ≠
      (⟨n, by omega⟩ : Vertex n) := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have h1last :
      (⟨1, by omega⟩ : Vertex n) ≠
      (⟨2 * n - 1, by omega⟩ : Vertex n) := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hnlast :
      (⟨n, by omega⟩ : Vertex n) ≠
      (⟨2 * n - 1, by omega⟩ : Vertex n) := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  simp [h1n, h1last, hnlast]

#check mobiusNeighbors_zero_card_three


/-- Rotation sends the neighbors of zero
    to the neighbors of the indexed vertex. -/
theorem mobiusNeighbors_rotation_image
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    mobiusNeighbors n
      (⟨i.val, by omega⟩ : Vertex n) =
    (mobiusNeighbors n
      (⟨0, by omega⟩ : Vertex n)).image
        (squareRotation n hn i) := by
  classical
  let R := squareRotation n hn i
  have hzero :
      R (⟨0, by omega⟩ : Vertex n) =
        (⟨i.val, by omega⟩ : Vertex n) :=
    squareRotation_zero_eq_index n hn i
  ext w
  simp only [
    mem_mobiusNeighbors_iff,
    Finset.mem_image
  ]
  constructor
  · intro hw
    refine ⟨R.symm w, ?_,
      R.apply_symm_apply w⟩
    apply (squareRotation_adjacent_iff
      n hn i
      (⟨0, by omega⟩ : Vertex n)
      (R.symm w)).mpr
    change Adjacent n
      (R (⟨0, by omega⟩ : Vertex n))
      (R (R.symm w))
    rw [hzero, R.apply_symm_apply]
    exact hw
  · rintro ⟨u, hu, rfl⟩
    have hr :
        Adjacent n
          (R (⟨0, by omega⟩ : Vertex n))
          (R u) :=
      (squareRotation_adjacent_iff
        n hn i
        (⟨0, by omega⟩ : Vertex n)
        u).mp hu
    rw [hzero] at hr
    exact hr

#check mobiusNeighbors_rotation_image

/-- Every vertex in the first half
    of the Mobius ladder has degree three. -/
theorem mobiusNeighbors_first_half_card_three
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (mobiusNeighbors n
      (⟨i.val, by omega⟩ : Vertex n)).card = 3 := by
  rw [mobiusNeighbors_rotation_image n hn i]
  rw [Finset.card_image_of_injective _
    (squareRotation n hn i).injective]
  exact mobiusNeighbors_zero_card_three n hn

#check mobiusNeighbors_first_half_card_three


/-- Rotation maps the neighbor set
    of any vertex to the neighbor set
    of its rotated image. -/
theorem mobiusNeighbors_rotation_image_general
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (v : Vertex n) :
    mobiusNeighbors n
      ((squareRotation n hn i) v) =
    (mobiusNeighbors n v).image
      (squareRotation n hn i) := by
  classical
  let R := squareRotation n hn i
  ext w
  simp only [
    mem_mobiusNeighbors_iff,
    Finset.mem_image
  ]
  constructor
  · intro hw
    refine ⟨R.symm w, ?_,
      R.apply_symm_apply w⟩
    apply (squareRotation_adjacent_iff
      n hn i v (R.symm w)).mpr
    change Adjacent n
      (R v) (R (R.symm w))
    rw [R.apply_symm_apply]
    exact hw
  · rintro ⟨u, hu, rfl⟩
    change Adjacent n (R v) (R u)
    exact (squareRotation_adjacent_iff
      n hn i v u).mp hu

#check mobiusNeighbors_rotation_image_general

/-- The vertex n is adjacent exactly
    to vertices 0, n-1 and n+1. -/
theorem adjacent_n_iff
    (n : ℕ) (hn : n ≥ 4)
    (b : Vertex n) :
    Adjacent n
      (⟨n, by omega⟩ : Vertex n) b ↔
    b.val = 0 ∨
    b.val = n - 1 ∨
    b.val = n + 1 := by
  have hb : b.val < 2 * n := b.isLt
  unfold Adjacent
  dsimp
  omega

#check adjacent_n_iff

/-- The vertex n has exactly
    the three expected neighbors. -/
theorem mobiusNeighbors_n_eq
    (n : ℕ) (hn : n ≥ 4) :
    mobiusNeighbors n
      (⟨n, by omega⟩ : Vertex n) =
    ({(⟨0, by omega⟩ : Vertex n),
      (⟨n - 1, by omega⟩ : Vertex n),
      (⟨n + 1, by omega⟩ : Vertex n)} :
        Finset (Vertex n)) := by
  ext b
  simp only [
    mem_mobiusNeighbors_iff,
    Finset.mem_insert,
    Finset.mem_singleton
  ]
  constructor
  · intro hb
    rcases (adjacent_n_iff n hn b).mp hb with
      h | h | h
    · left
      apply Fin.ext
      exact h
    · right
      left
      apply Fin.ext
      exact h
    · right
      right
      apply Fin.ext
      exact h
  · intro hb
    apply (adjacent_n_iff n hn b).mpr
    rcases hb with h | h | h
    · left
      have hv := congrArg Fin.val h
      simpa using hv
    · right
      left
      have hv := congrArg Fin.val h
      simpa using hv
    · right
      right
      have hv := congrArg Fin.val h
      simpa using hv

#check mobiusNeighbors_n_eq

/-- Vertex n has exactly three neighbors. -/
theorem mobiusNeighbors_n_card_three
    (n : ℕ) (hn : n ≥ 4) :
    (mobiusNeighbors n
      (⟨n, by omega⟩ : Vertex n)).card = 3 := by
  rw [mobiusNeighbors_n_eq n hn]
  have h0prev :
      (⟨0, by omega⟩ : Vertex n) ≠
      (⟨n - 1, by omega⟩ : Vertex n) := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have h0next :
      (⟨0, by omega⟩ : Vertex n) ≠
      (⟨n + 1, by omega⟩ : Vertex n) := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hprevnext :
      (⟨n - 1, by omega⟩ : Vertex n) ≠
      (⟨n + 1, by omega⟩ : Vertex n) := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  simp [h0prev, h0next, hprevnext]

#check mobiusNeighbors_n_card_three

-- C14.10.16: Rotation of the second half

#check squareRotation_index_vertex

#check squareRotation_offset_iff

#print squareRotation

/-- Rotation by i sends vertex n
    to vertex n + i. -/
theorem squareRotation_n_eq_index
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (squareRotation n hn i)
      (⟨n, by omega⟩ : Vertex n) =
    (⟨n + i.val, by omega⟩ : Vertex n) := by
  have hnbase :
      squareIndexVertex n hn n =
        (⟨n, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change n % (2 * n) = n
    exact Nat.mod_eq_of_lt (by omega)
  have hnplus :
      squareIndexVertex n hn (i.val + n) =
        (⟨n + i.val, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change (i.val + n) % (2 * n) =
      n + i.val
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  calc
    (squareRotation n hn i)
        (⟨n, by omega⟩ : Vertex n) =
      (squareRotation n hn i)
        (squareIndexVertex n hn n) := by
          rw [hnbase]
    _ = squareIndexVertex n hn
          (i.val + n) :=
      squareRotation_index_vertex n hn i n
    _ = (⟨n + i.val, by omega⟩ : Vertex n) :=
      hnplus

#check squareRotation_n_eq_index

/-- Every vertex in the second half
    of the Mobius ladder has degree three. -/
theorem mobiusNeighbors_second_half_card_three
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (mobiusNeighbors n
      (⟨n + i.val, by omega⟩ :
        Vertex n)).card = 3 := by
  rw [← squareRotation_n_eq_index n hn i]
  rw [mobiusNeighbors_rotation_image_general
    n hn i
    (⟨n, by omega⟩ : Vertex n)]
  rw [Finset.card_image_of_injective _
    (squareRotation n hn i).injective]
  exact mobiusNeighbors_n_card_three n hn

#check mobiusNeighbors_second_half_card_three

/-- Every vertex of the Mobius ladder
    has exactly three neighbors. -/
theorem mobiusNeighbors_card_three
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    (mobiusNeighbors n v).card = 3 := by
  by_cases hfirst : v.val < n
  · -- First half: 0 <= v < n
    let i : Fin n := ⟨v.val, hfirst⟩
    have hv :
        v = (⟨i.val, by omega⟩ : Vertex n) := by
      apply Fin.ext
      rfl
    rw [hv]
    exact mobiusNeighbors_first_half_card_three
      n hn i
  · -- Second half: n <= v < 2*n
    have hle : n ≤ v.val := by
      omega
    have hlt : v.val - n < n := by
      have hvlt := v.isLt
      omega
    let i : Fin n := ⟨v.val - n, hlt⟩
    have hv :
        v = (⟨n + i.val, by omega⟩ :
          Vertex n) := by
      apply Fin.ext
      dsimp [i]
      omega
    rw [hv]
    exact mobiusNeighbors_second_half_card_three
      n hn i

#check mobiusNeighbors_card_three

/-- No vertex of the Mobius ladder
    is adjacent to itself. -/
theorem mobiusNeighbors_self_not_mem
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    v ∉ mobiusNeighbors n v := by
  rw [mem_mobiusNeighbors_iff]
  intro h
  unfold Adjacent at h
  omega

#check mobiusNeighbors_self_not_mem

/-- All unordered pairs of neighbors
    of a vertex in the Mobius ladder. -/
noncomputable def mobiusNeighborPairs
    (n : ℕ) (v : Vertex n) :
    Finset (Finset (Vertex n)) :=
  (mobiusNeighbors n v).powersetCard 2

/-- Membership in the neighbor-pair family. -/
theorem mem_mobiusNeighborPairs_iff
    (n : ℕ)
    (v : Vertex n)
    (s : Finset (Vertex n)) :
    s ∈ mobiusNeighborPairs n v ↔
      s.card = 2 ∧
      s ⊆ mobiusNeighbors n v := by
  rw [mobiusNeighborPairs, Finset.mem_powersetCard]
  exact and_comm

#check mobiusNeighborPairs
#check mem_mobiusNeighborPairs_iff

/-- Every vertex has exactly three
    unordered pairs of neighbors. -/
theorem mobiusNeighborPairs_card_three
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    (mobiusNeighborPairs n v).card = 3 := by
  classical
  unfold mobiusNeighborPairs
  rw [Finset.card_powersetCard]
  rw [mobiusNeighbors_card_three n hn v]
  norm_num

#check mobiusNeighborPairs_card_three

end MobiusTopology
