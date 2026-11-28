import MobiusTopology.SequentialFourCycleZero

/-!
# Rotation-Based Four-Cycle Classification

Seven declarations extracted verbatim from SequentialCollapses.lean.
Proof bodies and statements are unchanged.
-/

namespace MobiusTopology

/-- Classification of four-cycles after rotation. -/
theorem four_cycle_rotated_zero_eq_image
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (b c d : Vertex n)
    (h0b : Adjacent n
      ((squareRotation n hn i)
        (⟨0, by omega⟩ : Vertex n))
      ((squareRotation n hn i) b))
    (hbc : Adjacent n
      ((squareRotation n hn i) b)
      ((squareRotation n hn i) c))
    (hcd : Adjacent n
      ((squareRotation n hn i) c)
      ((squareRotation n hn i) d))
    (h0d : Adjacent n
      ((squareRotation n hn i)
        (⟨0, by omega⟩ : Vertex n))
      ((squareRotation n hn i) d))
    (hbd : b ≠ d)
    (hc0 :
      c ≠ (⟨0, by omega⟩ : Vertex n)) :
    ({(squareRotation n hn i)
        (⟨0, by omega⟩ : Vertex n),
      (squareRotation n hn i) b,
      (squareRotation n hn i) c,
      (squareRotation n hn i) d} :
        Finset (Vertex n)) =
      (squareAt n hn
        (⟨0, by omega⟩ : Fin n)).image
          (squareRotation n hn i) ∨
    ({(squareRotation n hn i)
        (⟨0, by omega⟩ : Vertex n),
      (squareRotation n hn i) b,
      (squareRotation n hn i) c,
      (squareRotation n hn i) d} :
        Finset (Vertex n)) =
      (squareAt n hn
        (⟨n - 1, by omega⟩ : Fin n)).image
          (squareRotation n hn i) := by
  have h0b' :=
    (squareRotation_adjacent_iff n hn i
      (⟨0, by omega⟩ : Vertex n) b).mpr h0b
  have hbc' :=
    (squareRotation_adjacent_iff n hn i
      b c).mpr hbc
  have hcd' :=
    (squareRotation_adjacent_iff n hn i
      c d).mpr hcd
  have h0d' :=
    (squareRotation_adjacent_iff n hn i
      (⟨0, by omega⟩ : Vertex n) d).mpr h0d
  rcases four_cycle_zero_eq_squareAt
      n hn b c d
      h0b' hbc' hcd' h0d' hbd hc0 with
    h | h
  · left
    have himage :=
      congrArg
        (fun t : Finset (Vertex n) =>
          t.image (squareRotation n hn i)) h
    simpa only [
      Finset.image_insert,
      Finset.image_singleton
    ] using himage
  · right
    have himage :=
      congrArg
        (fun t : Finset (Vertex n) =>
          t.image (squareRotation n hn i)) h
    simpa only [
      Finset.image_insert,
      Finset.image_singleton
    ] using himage

/-- Normalize the first rotated square
    to its canonical indexed form. -/
theorem four_cycle_rotated_zero_normalized
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (b c d : Vertex n)
    (h0b : Adjacent n
      ((squareRotation n hn i)
        (⟨0, by omega⟩ : Vertex n))
      ((squareRotation n hn i) b))
    (hbc : Adjacent n
      ((squareRotation n hn i) b)
      ((squareRotation n hn i) c))
    (hcd : Adjacent n
      ((squareRotation n hn i) c)
      ((squareRotation n hn i) d))
    (h0d : Adjacent n
      ((squareRotation n hn i)
        (⟨0, by omega⟩ : Vertex n))
      ((squareRotation n hn i) d))
    (hbd : b ≠ d)
    (hc0 :
      c ≠ (⟨0, by omega⟩ : Vertex n)) :
    ({(squareRotation n hn i)
        (⟨0, by omega⟩ : Vertex n),
      (squareRotation n hn i) b,
      (squareRotation n hn i) c,
      (squareRotation n hn i) d} :
        Finset (Vertex n)) =
      squareAt n hn i ∨
    ({(squareRotation n hn i)
        (⟨0, by omega⟩ : Vertex n),
      (squareRotation n hn i) b,
      (squareRotation n hn i) c,
      (squareRotation n hn i) d} :
        Finset (Vertex n)) =
      (squareAt n hn
        (⟨n - 1, by omega⟩ : Fin n)).image
          (squareRotation n hn i) := by
  rcases four_cycle_rotated_zero_eq_image
      n hn i b c d
      h0b hbc hcd h0d hbd hc0 with h | h
  · left
    exact h.trans
      (squareAt_as_rotation_of_zero n hn i)
  · exact Or.inr h

/-- Vertex indices are periodic modulo 2*n. -/
theorem squareIndexVertex_add_period
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) :
    squareIndexVertex n hn (k + 2 * n) =
      squareIndexVertex n hn k := by
  apply Fin.ext
  change (k + 2 * n) % (2 * n) =
    k % (2 * n)
  simp

/-- Rotating the last square by a positive index
    gives the preceding indexed square. -/
theorem squareAt_last_rotation_pos
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (hi : 0 < i.val) :
    (squareAt n hn
      (⟨n - 1, by omega⟩ : Fin n)).image
        (squareRotation n hn i) =
    squareAt n hn
      (⟨i.val - 1, by omega⟩ : Fin n) := by
  have hA :
      squareIndexVertex n hn (i.val + (n - 1)) =
      squareIndexVertex n hn (i.val - 1 + n) := by
    congr 1
    omega
  have hB :
      squareIndexVertex n hn
        (i.val + (n - 1 + 1)) =
      squareIndexVertex n hn
        (i.val - 1 + n + 1) := by
    congr 1
    omega
  have hC :
      squareIndexVertex n hn
        (i.val + (n - 1 + n + 1)) =
      squareIndexVertex n hn i.val := by
    calc
      squareIndexVertex n hn
          (i.val + (n - 1 + n + 1)) =
        squareIndexVertex n hn
          (i.val + 2 * n) := by
            congr 1
            omega
      _ = squareIndexVertex n hn i.val :=
        squareIndexVertex_add_period n hn i.val
  have hD :
      squareIndexVertex n hn
        (i.val + (n - 1 + n)) =
      squareIndexVertex n hn
        (i.val - 1) := by
    calc
      squareIndexVertex n hn
          (i.val + (n - 1 + n)) =
        squareIndexVertex n hn
          ((i.val - 1) + 2 * n) := by
            congr 1
            omega
      _ = squareIndexVertex n hn (i.val - 1) :=
        squareIndexVertex_add_period n hn (i.val - 1)
  have hstep : i.val - 1 + 1 = i.val := by
    omega
  simp only [
    squareAt,
    Finset.image_insert,
    Finset.image_singleton,
    squareRotation_index_vertex
  ]
  simp only [Nat.add_assoc] at hA hB hC hD ⊢
  simp only [hA, hB, hC, hD, hstep]
  ext v
  simp only [
    Finset.mem_insert,
    Finset.mem_singleton
  ]
  tauto

/-- Rotation by zero preserves the last square. -/
theorem squareAt_last_rotation_zero
    (n : ℕ) (hn : n ≥ 4) :
    (squareAt n hn
      (⟨n - 1, by omega⟩ : Fin n)).image
        (squareRotation n hn
          (⟨0, by omega⟩ : Fin n)) =
    squareAt n hn
      (⟨n - 1, by omega⟩ : Fin n) := by
  simp [squareAt,
    Finset.image_insert,
    Finset.image_singleton,
    squareRotation_index_vertex]

/-- Every rotation of the last square is
    another canonical indexed square. -/
theorem squareAt_last_rotation_exists
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    ∃ j : Fin n,
      (squareAt n hn
        (⟨n - 1, by omega⟩ : Fin n)).image
          (squareRotation n hn i) =
      squareAt n hn j := by
  by_cases hi : i.val = 0
  · have hi0 :
        i = (⟨0, by omega⟩ : Fin n) := by
      apply Fin.ext
      exact hi
    refine ⟨⟨n - 1, by omega⟩, ?_⟩
    rw [hi0]
    exact squareAt_last_rotation_zero n hn
  · have hipos : 0 < i.val := by
      omega
    exact
      ⟨⟨i.val - 1, by omega⟩,
       squareAt_last_rotation_pos
         n hn i hipos⟩

/-- Every rotated simple four-cycle through zero
    is a canonical indexed square. -/
theorem four_cycle_rotated_zero_eq_some_square
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (b c d : Vertex n)
    (h0b : Adjacent n
      ((squareRotation n hn i)
        (⟨0, by omega⟩ : Vertex n))
      ((squareRotation n hn i) b))
    (hbc : Adjacent n
      ((squareRotation n hn i) b)
      ((squareRotation n hn i) c))
    (hcd : Adjacent n
      ((squareRotation n hn i) c)
      ((squareRotation n hn i) d))
    (h0d : Adjacent n
      ((squareRotation n hn i)
        (⟨0, by omega⟩ : Vertex n))
      ((squareRotation n hn i) d))
    (hbd : b ≠ d)
    (hc0 :
      c ≠ (⟨0, by omega⟩ : Vertex n)) :
    ∃ j : Fin n,
      ({(squareRotation n hn i)
          (⟨0, by omega⟩ : Vertex n),
        (squareRotation n hn i) b,
        (squareRotation n hn i) c,
        (squareRotation n hn i) d} :
          Finset (Vertex n)) =
      squareAt n hn j := by
  rcases four_cycle_rotated_zero_normalized
      n hn i b c d
      h0b hbc hcd h0d hbd hc0 with
    h | h
  · exact ⟨i, h⟩
  · obtain ⟨j, hj⟩ :=
      squareAt_last_rotation_exists n hn i
    exact ⟨j, h.trans hj⟩

end MobiusTopology
