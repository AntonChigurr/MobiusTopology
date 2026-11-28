import MobiusTopology.SequentialFourCycleBasics

/-!
# Four-Cycles Through Zero

Six declarations moved verbatim from SequentialCollapses.lean.
Statements and proof bodies have not been edited.
-/

namespace MobiusTopology

/-- Every simple four-cycle through zero
    uses the opposite edge from zero to n. -/
theorem four_cycle_zero_uses_n
    (n : ℕ) (hn : n ≥ 4)
    (b c d : Vertex n)
    (h0b : Adjacent n
      (⟨0, by omega⟩ : Vertex n) b)
    (hbc : Adjacent n b c)
    (hcd : Adjacent n c d)
    (h0d : Adjacent n
      (⟨0, by omega⟩ : Vertex n) d)
    (hbd : b ≠ d)
    (hc0 : c ≠
      (⟨0, by omega⟩ : Vertex n)) :
    b = (⟨n, by omega⟩ : Vertex n) ∨
    d = (⟨n, by omega⟩ : Vertex n) := by
  have hsymm :
      ∀ u v : Vertex n,
        Adjacent n u v →
        Adjacent n v u := by
    intro u v huv
    unfold Adjacent at huv ⊢
    tauto
  rcases adjacent_zero_cases n hn b h0b with
    hb | hb | hb
  · rcases adjacent_zero_cases n hn d h0d with
      hd | hd | hd
    · exact False.elim
        (hbd (hb.trans hd.symm))
    · exact Or.inr hd
    · have h1c :
          Adjacent n
            (⟨1, by omega⟩ : Vertex n) c := by
        simpa only [hb] using hbc
      have hlc :
          Adjacent n
            (⟨2 * n - 1, by omega⟩ :
              Vertex n) c := by
        simpa only [hd] using
          (hsymm c d hcd)
      exact
        (common_neighbor_one_last
          n hn c h1c hlc hc0).elim
  · exact Or.inl hb
  · rcases adjacent_zero_cases n hn d h0d with
      hd | hd | hd
    · have h1c :
          Adjacent n
            (⟨1, by omega⟩ : Vertex n) c := by
        simpa only [hd] using
          (hsymm c d hcd)
      have hlc :
          Adjacent n
            (⟨2 * n - 1, by omega⟩ :
              Vertex n) c := by
        simpa only [hb] using hbc
      exact
        (common_neighbor_one_last
          n hn c h1c hlc hc0).elim
    · exact Or.inr hd
    · exact False.elim
        (hbd (hb.trans hd.symm))

/-- A simple four-cycle starting with 0 -> n
    has exactly two possible continuations. -/
theorem four_cycle_zero_n_cases
    (n : ℕ) (hn : n ≥ 4)
    (c d : Vertex n)
    (hnc : Adjacent n
      (⟨n, by omega⟩ : Vertex n) c)
    (hcd : Adjacent n c d)
    (h0d : Adjacent n
      (⟨0, by omega⟩ : Vertex n) d)
    (hdn :
      d ≠ (⟨n, by omega⟩ : Vertex n))
    (hc0 :
      c ≠ (⟨0, by omega⟩ : Vertex n)) :
    (d = (⟨1, by omega⟩ : Vertex n) ∧
     c = (⟨n + 1, by omega⟩ : Vertex n)) ∨
    (d = (⟨2 * n - 1, by omega⟩ : Vertex n) ∧
     c = (⟨n - 1, by omega⟩ : Vertex n)) := by
  have hdc : Adjacent n d c := by
    unfold Adjacent at hcd ⊢
    tauto
  rcases adjacent_zero_cases n hn d h0d with
    hd | hd | hd
  · left
    constructor
    · exact hd
    · apply common_neighbor_one_n n hn c
      · simpa only [hd] using hdc
      · exact hnc
      · exact hc0
  · exact (hdn hd).elim
  · right
    constructor
    · exact hd
    · apply common_neighbor_n_last n hn c
      · exact hnc
      · simpa only [hd] using hdc
      · exact hc0

/-- Every simple four-cycle through zero has
    one of the two canonical vertex sets. -/
theorem four_cycle_zero_vertex_sets
    (n : ℕ) (hn : n ≥ 4)
    (b c d : Vertex n)
    (h0b : Adjacent n
      (⟨0, by omega⟩ : Vertex n) b)
    (hbc : Adjacent n b c)
    (hcd : Adjacent n c d)
    (h0d : Adjacent n
      (⟨0, by omega⟩ : Vertex n) d)
    (hbd : b ≠ d)
    (hc0 :
      c ≠ (⟨0, by omega⟩ : Vertex n)) :
    ({(⟨0, by omega⟩ : Vertex n), b, c, d} :
      Finset (Vertex n)) =
      {(⟨0, by omega⟩ : Vertex n),
       (⟨n, by omega⟩ : Vertex n),
       (⟨n + 1, by omega⟩ : Vertex n),
       (⟨1, by omega⟩ : Vertex n)} ∨
    ({(⟨0, by omega⟩ : Vertex n), b, c, d} :
      Finset (Vertex n)) =
      {(⟨0, by omega⟩ : Vertex n),
       (⟨n, by omega⟩ : Vertex n),
       (⟨n - 1, by omega⟩ : Vertex n),
       (⟨2 * n - 1, by omega⟩ : Vertex n)} := by
  have hsymm (u v : Vertex n)
      (h : Adjacent n u v) :
      Adjacent n v u := by
    unfold Adjacent at h ⊢
    tauto
  rcases four_cycle_zero_uses_n
      n hn b c d h0b hbc hcd h0d hbd hc0 with
    hbN | hdN
  · have hdne :
        d ≠ (⟨n, by omega⟩ : Vertex n) := by
      intro h
      exact hbd (hbN.trans h.symm)
    have hnc :
        Adjacent n
          (⟨n, by omega⟩ : Vertex n) c := by
      simpa only [hbN] using hbc
    rcases four_cycle_zero_n_cases
        n hn c d hnc hcd h0d hdne hc0 with
      ⟨hd1, hc1⟩ | ⟨hdlast, hclast⟩
    · left
      ext v
      simp only [hbN, hc1, hd1,
        Finset.mem_insert, Finset.mem_singleton]
    · right
      ext v
      simp only [hbN, hclast, hdlast,
        Finset.mem_insert, Finset.mem_singleton]
  · have hbne :
        b ≠ (⟨n, by omega⟩ : Vertex n) := by
      intro h
      exact hbd (h.trans hdN.symm)
    have hnc :
        Adjacent n
          (⟨n, by omega⟩ : Vertex n) c := by
      simpa only [hdN] using
        (hsymm c d hcd)
    have hcb : Adjacent n c b :=
      hsymm b c hbc
    rcases four_cycle_zero_n_cases
        n hn c b hnc hcb h0b hbne hc0 with
      ⟨hb1, hc1⟩ | ⟨hblast, hclast⟩
    · left
      ext v
      simp only [hdN, hb1, hc1,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    · right
      ext v
      simp only [hdN, hblast, hclast,
        Finset.mem_insert, Finset.mem_singleton]
      tauto

/-- The square at index zero has
    the expected four vertices. -/
theorem squareAt_zero_vertices
    (n : ℕ) (hn : n ≥ 4) :
    squareAt n hn
      (⟨0, by omega⟩ : Fin n) =
    ({(⟨0, by omega⟩ : Vertex n),
      (⟨n, by omega⟩ : Vertex n),
      (⟨n + 1, by omega⟩ : Vertex n),
      (⟨1, by omega⟩ : Vertex n)} :
        Finset (Vertex n)) := by
  have h0 :
      squareIndexVertex n hn 0 =
        (⟨0, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have h1 :
      squareIndexVertex n hn 1 =
        (⟨1, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hnV :
      squareIndexVertex n hn n =
        (⟨n, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change n % (2 * n) = n
    exact Nat.mod_eq_of_lt (by omega)
  have hn1 :
      squareIndexVertex n hn (n + 1) =
        (⟨n + 1, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  ext v
  simp [squareAt, h0, h1, hnV, hn1,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Explicit vertices of the last indexed square. -/
theorem squareAt_last_vertices
    (n : ℕ) (hn : n ≥ 4) :
    squareAt n hn
      (⟨n - 1, by omega⟩ : Fin n) =
    ({(⟨0, by omega⟩ : Vertex n),
      (⟨n, by omega⟩ : Vertex n),
      (⟨n - 1, by omega⟩ : Vertex n),
      (⟨2 * n - 1, by omega⟩ : Vertex n)} :
        Finset (Vertex n)) := by
  have h0 :
      squareIndexVertex n hn (n - 1) =
        (⟨n - 1, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change (n - 1) % (2 * n) = n - 1
    exact Nat.mod_eq_of_lt (by omega)
  have h1 :
      squareIndexVertex n hn (n - 1 + 1) =
        (⟨n, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change (n - 1 + 1) % (2 * n) = n
    rw [show n - 1 + 1 = n by omega]
    exact Nat.mod_eq_of_lt (by omega)
  have hn1 :
      squareIndexVertex n hn (n - 1 + n + 1) =
        (⟨0, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change (n - 1 + n + 1) % (2 * n) = 0
    rw [show n - 1 + n + 1 = 2 * n by omega]
    exact Nat.mod_self _
  have hnV :
      squareIndexVertex n hn (n - 1 + n) =
        (⟨2 * n - 1, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change (n - 1 + n) % (2 * n) = 2 * n - 1
    rw [show n - 1 + n = 2 * n - 1 by omega]
    exact Nat.mod_eq_of_lt (by omega)
  ext v
  simp [squareAt, h0, h1, hn1, hnV,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Every simple four-cycle through zero
    is one of the two canonical squares. -/
theorem four_cycle_zero_eq_squareAt
    (n : ℕ) (hn : n ≥ 4)
    (b c d : Vertex n)
    (h0b : Adjacent n
      (⟨0, by omega⟩ : Vertex n) b)
    (hbc : Adjacent n b c)
    (hcd : Adjacent n c d)
    (h0d : Adjacent n
      (⟨0, by omega⟩ : Vertex n) d)
    (hbd : b ≠ d)
    (hc0 :
      c ≠ (⟨0, by omega⟩ : Vertex n)) :
    ({(⟨0, by omega⟩ : Vertex n), b, c, d} :
      Finset (Vertex n)) =
      squareAt n hn
        (⟨0, by omega⟩ : Fin n) ∨
    ({(⟨0, by omega⟩ : Vertex n), b, c, d} :
      Finset (Vertex n)) =
      squareAt n hn
        (⟨n - 1, by omega⟩ : Fin n) := by
  have hcases :=
    four_cycle_zero_vertex_sets
      n hn b c d
      h0b hbc hcd h0d hbd hc0
  simpa only [
    squareAt_zero_vertices,
    squareAt_last_vertices
  ] using hcases

end MobiusTopology
