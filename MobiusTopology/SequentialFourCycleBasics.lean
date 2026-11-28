import MobiusTopology.SequentialCollapseChain

/-!
# Four-Cycle Patterns and Neighbors of Zero

Seven declarations extracted verbatim from SequentialCollapses.lean.
Statements and proof bodies were not changed.
-/

namespace MobiusTopology

/-- Every four-vertex dual face has
    one of the three four-cycle patterns. -/
theorem dual_four_face_has_cycle_pattern
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n))
    (hs : IsDualFace n (s : Set (Vertex n)))
    (hcard : s.card = 4) :
    ∃ a b c d : Vertex n,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧
      b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      s = {a, b, c, d} ∧
      ((Adjacent n a b ∧
        Adjacent n b c ∧
        Adjacent n c d ∧
        Adjacent n a d) ∨
       (Adjacent n a b ∧
        Adjacent n b d ∧
        Adjacent n c d ∧
        Adjacent n a c) ∨
       (Adjacent n a c ∧
        Adjacent n b c ∧
        Adjacent n b d ∧
        Adjacent n a d)) := by
  obtain ⟨a, b, c, d,
    hab, hac, had, hbc, hbd, hcd, heq⟩ :=
    Finset.card_eq_four.mp hcard
  have hfour :
      IsDualFace n
        ({a, b, c, d} : Set (Vertex n)) := by
    simpa [heq] using hs
  have hcycle :=
    (dual_four_face_iff_cycle_pattern
      n hn a b c d
      hab hac had hbc hbd hcd).mp hfour
  exact ⟨a, b, c, d,
    hab, hac, had, hbc, hbd, hcd,
    heq, hcycle⟩

/-- Every four-vertex dual face can be
    ordered as a single four-cycle. -/
theorem dual_four_face_has_ordered_cycle
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n))
    (hs : IsDualFace n (s : Set (Vertex n)))
    (hcard : s.card = 4) :
    ∃ a b c d : Vertex n,
      s = {a, b, c, d} ∧
      Adjacent n a b ∧
      Adjacent n b c ∧
      Adjacent n c d ∧
      Adjacent n a d := by
  have hsymm :
      ∀ u v : Vertex n,
        Adjacent n u v →
        Adjacent n v u := by
    intro u v huv
    unfold Adjacent at huv ⊢
    tauto
  obtain ⟨a, b, c, d,
    hab, hac, had, hbc, hbd, hcd,
    heq, hcycle⟩ :=
    dual_four_face_has_cycle_pattern
      n hn s hs hcard
  rcases hcycle with h1 | h2 | h3
  · exact ⟨a, b, c, d, heq, h1⟩
  · rcases h2 with
      ⟨hab2, hbd2, hcd2, hac2⟩
    refine ⟨a, b, d, c, ?_,
      hab2, hbd2, hsymm c d hcd2, hac2⟩
    rw [heq]
    ext v
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ]
    tauto
  · rcases h3 with
      ⟨hac3, hbc3, hbd3, had3⟩
    refine ⟨a, c, b, d, ?_,
      hac3, hsymm b c hbc3, hbd3, had3⟩
    rw [heq]
    ext v
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ]
    tauto

/-- The zero vertex has exactly three neighbors
    in the Mobius ladder M_(2n). -/
theorem adjacent_zero_iff
    (n : ℕ) (hn : n ≥ 4)
    (b : Vertex n) :
    Adjacent n
      (⟨0, by omega⟩ : Vertex n) b ↔
      b.val = 1 ∨
      b.val = n ∨
      b.val + 1 = 2 * n := by
  unfold Adjacent
  dsimp
  omega

/-- Every neighbor of vertex zero is one
    of the three explicitly listed vertices. -/
theorem adjacent_zero_cases
    (n : ℕ) (hn : n ≥ 4)
    (b : Vertex n)
    (hb : Adjacent n
      (⟨0, by omega⟩ : Vertex n) b) :
    b = (⟨1, by omega⟩ : Vertex n) ∨
    b = (⟨n, by omega⟩ : Vertex n) ∨
    b = (⟨2 * n - 1, by omega⟩ : Vertex n) := by
  rcases (adjacent_zero_iff n hn b).mp hb with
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
    have hval : b.val = 2 * n - 1 := by
      omega
    apply Fin.ext
    exact hval

/-- The only common neighbor of vertices
    1 and n, other than 0, is n+1. -/
theorem common_neighbor_one_n
    (n : ℕ) (hn : n ≥ 4)
    (c : Vertex n)
    (h1 : Adjacent n
      (⟨1, by omega⟩ : Vertex n) c)
    (hnc : Adjacent n
      (⟨n, by omega⟩ : Vertex n) c)
    (hzero :
      c ≠ (⟨0, by omega⟩ : Vertex n)) :
    c = (⟨n + 1, by omega⟩ : Vertex n) := by
  have hc0 : c.val ≠ 0 := by
    intro hz
    apply hzero
    apply Fin.ext
    exact hz
  apply Fin.ext
  change c.val = n + 1
  unfold Adjacent at h1 hnc
  dsimp at h1 hnc
  omega

/-- The only common neighbor of n and 2*n-1,
    other than zero, is n-1. -/
theorem common_neighbor_n_last
    (n : ℕ) (hn : n ≥ 4)
    (c : Vertex n)
    (hnc : Adjacent n
      (⟨n, by omega⟩ : Vertex n) c)
    (hlast : Adjacent n
      (⟨2 * n - 1, by omega⟩ : Vertex n) c)
    (hzero :
      c ≠ (⟨0, by omega⟩ : Vertex n)) :
    c = (⟨n - 1, by omega⟩ : Vertex n) := by
  have hc0 : c.val ≠ 0 := by
    intro hz
    apply hzero
    apply Fin.ext
    exact hz
  apply Fin.ext
  change c.val = n - 1
  unfold Adjacent at hnc hlast
  dsimp at hnc hlast
  omega

/-- Vertices 1 and 2*n-1 have no common
    neighbor other than zero. -/
theorem common_neighbor_one_last
    (n : ℕ) (hn : n ≥ 4)
    (c : Vertex n)
    (h1 : Adjacent n
      (⟨1, by omega⟩ : Vertex n) c)
    (hlast : Adjacent n
      (⟨2 * n - 1, by omega⟩ : Vertex n) c)
    (hzero :
      c ≠ (⟨0, by omega⟩ : Vertex n)) :
    False := by
  have hc0 : c.val ≠ 0 := by
    intro hz
    apply hzero
    apply Fin.ext
    exact hz
  unfold Adjacent at h1 hlast
  dsimp at h1 hlast
  omega

end MobiusTopology
