import MobiusTopology.SequentialPairLemmas

/-!
# Indexed Canonical Square Lemmas

Seven declarations extracted verbatim from SequentialCollapses.lean.
Proof bodies were not changed.
-/

namespace MobiusTopology

/-- The zero vertex belongs only to the
    first and last indexed squares. -/
theorem squareAt_zero_mem_iff
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (⟨0, by omega⟩ : Vertex n) ∈
      squareAt n hn i ↔
    i.val = 0 ∨ i.val + 1 = n := by
  have h1 : i.val < 2 * n := by omega
  have h2 : i.val + 1 < 2 * n := by omega
  have h4 : i.val + n < 2 * n := by omega
  simp only [squareAt,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases h with h | h | h | h
    · left
      have hv : 0 = i.val % (2 * n) :=
        congrArg Fin.val h
      rw [Nat.mod_eq_of_lt h1] at hv
      omega
    · have hv : 0 = (i.val + 1) % (2 * n) :=
        congrArg Fin.val h
      rw [Nat.mod_eq_of_lt h2] at hv
      omega
    · right
      have hv : 0 = (i.val + n + 1) % (2 * n) :=
        congrArg Fin.val h
      by_cases hlt : i.val + n + 1 < 2 * n
      · rw [Nat.mod_eq_of_lt hlt] at hv
        omega
      · omega
    · have hv : 0 = (i.val + n) % (2 * n) :=
        congrArg Fin.val h
      rw [Nat.mod_eq_of_lt h4] at hv
      omega
  · intro h
    rcases h with hzero | hlast
    · left
      apply Fin.ext
      change 0 = i.val % (2 * n)
      rw [Nat.mod_eq_of_lt h1]
      omega
    · right
      right
      left
      apply Fin.ext
      change 0 = (i.val + n + 1) % (2 * n)
      have heq : i.val + n + 1 = 2 * n := by
        omega
      rw [heq, Nat.mod_self]

/-- A square equal to the first indexed square
    must have index 0 or n-1. -/
theorem squareAt_eq_zero_candidates
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (heq :
      squareAt n hn i =
      squareAt n hn
        (⟨0, by omega⟩ : Fin n)) :
    i.val = 0 ∨ i.val + 1 = n := by
  let z : Vertex n := ⟨0, by omega⟩
  have hz0 :
      z ∈ squareAt n hn
        (⟨0, by omega⟩ : Fin n) := by
    exact
      (squareAt_zero_mem_iff n hn
        (⟨0, by omega⟩ : Fin n)).2
        (Or.inl rfl)
  have hzi :
      z ∈ squareAt n hn i := by
    rw [heq]
    exact hz0
  exact (squareAt_zero_mem_iff n hn i).1 hzi

/-- The first indexed square has no other
    index representing the same face. -/
theorem squareAt_eq_zero_only
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (heq :
      squareAt n hn i =
      squareAt n hn
        (⟨0, by omega⟩ : Fin n)) :
    i.val = 0 := by
  rcases squareAt_eq_zero_candidates
      n hn i heq with hzero | hlast
  · exact hzero
  · let v : Vertex n := ⟨1, by omega⟩
    have hvzero :
        v ∈ squareAt n hn
          (⟨0, by omega⟩ : Fin n) := by
      simp only [squareAt,
        Finset.mem_insert,
        Finset.mem_singleton]
      right
      left
      apply Fin.ext
      change 1 = (0 + 1) % (2 * n)
      rw [Nat.mod_eq_of_lt
        (by omega : 0 + 1 < 2 * n)]
    have hvi :
        v ∈ squareAt n hn i := by
      rw [heq]
      exact hvzero
    simp only [squareAt,
      Finset.mem_insert,
      Finset.mem_singleton] at hvi
    rcases hvi with h | h | h | h
    · have hv :
          1 = i.val % (2 * n) :=
        congrArg Fin.val h
      rw [Nat.mod_eq_of_lt
        (by omega : i.val < 2 * n)] at hv
      omega
    · have hv :
          1 = (i.val + 1) % (2 * n) :=
        congrArg Fin.val h
      rw [Nat.mod_eq_of_lt
        (by omega : i.val + 1 < 2 * n)] at hv
      omega
    · have hv :
          1 = (i.val + n + 1) % (2 * n) :=
        congrArg Fin.val h
      have he :
          i.val + n + 1 = 2 * n := by
        omega
      rw [he, Nat.mod_self] at hv
      omega
    · have hv :
          1 = (i.val + n) % (2 * n) :=
        congrArg Fin.val h
      rw [Nat.mod_eq_of_lt
        (by omega : i.val + n < 2 * n)] at hv
      omega

/-- Every indexed square is obtained by
    rotating the canonical square Q_0. -/
theorem squareAt_as_rotation_of_zero
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (squareAt n hn
      (⟨0, by omega⟩ : Fin n)).image
        (squareRotation n hn i) =
      squareAt n hn i := by
  have hbase :
      squareAt n hn
        (⟨0, by omega⟩ : Fin n) =
      ({squareIndexVertex n hn 0,
        squareIndexVertex n hn 1,
        squareIndexVertex n hn (n + 1),
        squareIndexVertex n hn n} :
          Finset (Vertex n)) := by
    simp [squareAt]
  rw [hbase]
  exact squareRotation_square_image n hn i

/-- Rotating an indexed square by j positions
    gives square i+j when the sum is below n. -/
theorem squareAt_rotation_add_of_lt
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n)
    (hadd : i.val + j.val < n) :
    (squareAt n hn i).image
      (squareRotation n hn j) =
    squareAt n hn
      (⟨i.val + j.val, hadd⟩ : Fin n) := by
  simp only [
    squareAt,
    Finset.image_insert,
    Finset.image_singleton,
    squareRotation_index_vertex
  ]
  simp only [
    Nat.add_assoc,
    Nat.add_left_comm,
    Nat.add_comm
  ]

/-- Indexed squares are distinct when
    their indices are ordered. -/
theorem squareAt_eq_of_le
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n)
    (hle : i.val ≤ j.val)
    (heq : squareAt n hn i = squareAt n hn j) :
    i = j := by
  by_cases hval : i.val = j.val
  · exact Fin.ext hval
  · have hlt : i.val < j.val := by omega
    let d : Fin n :=
      ⟨j.val - i.val, by omega⟩
    have hsum : d.val + i.val < n := by
      dsimp [d]
      omega
    have hindex :
        (⟨d.val + i.val, hsum⟩ : Fin n) = j := by
      apply Fin.ext
      change d.val + i.val = j.val
      dsimp [d]
      omega
    have hrot0 :
        (squareAt n hn
          (⟨0, by omega⟩ : Fin n)).image
            (squareRotation n hn i) =
        squareAt n hn i :=
      squareAt_as_rotation_of_zero n hn i
    have hrotd :
        (squareAt n hn d).image
          (squareRotation n hn i) =
        squareAt n hn j := by
      simpa only [hindex] using
        (squareAt_rotation_add_of_lt
          n hn d i hsum)
    have himages :
        (squareAt n hn d).image
          (squareRotation n hn i) =
        (squareAt n hn
          (⟨0, by omega⟩ : Fin n)).image
            (squareRotation n hn i) := by
      rw [hrotd, hrot0]
      exact heq.symm
    have hbase :
        squareAt n hn d =
        squareAt n hn
          (⟨0, by omega⟩ : Fin n) :=
      (Finset.image_inj
        (squareRotation n hn i).injective).mp
        himages
    have hd0 : d.val = 0 :=
      squareAt_eq_zero_only n hn d hbase
    have hdiff : j.val - i.val = 0 := by
      simpa [d] using hd0
    omega

/-- The family of canonical indexed squares
    is injective for every n >= 4. -/
theorem squareAt_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (fun i : Fin n => squareAt n hn i) := by
  intro i j heq
  rcases le_total i.val j.val with hij | hji
  · exact squareAt_eq_of_le n hn i j hij heq
  · exact
      (squareAt_eq_of_le n hn j i hji heq.symm).symm

end MobiusTopology
