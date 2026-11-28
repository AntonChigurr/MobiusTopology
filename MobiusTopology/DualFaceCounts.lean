import MobiusTopology.CenteredTriples

/-!
# Pair, triangle, square, and Euler characteristic counts

Extracted from the original `SequentialCollapses.lean`.
Original declaration identifiers and proof bodies are unchanged.
-/

namespace MobiusTopology

/-- All two-vertex faces of the Mobius dual complex. -/
noncomputable def dualPairs (n : ℕ) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    ((Finset.univ : Finset (Vertex n)).powersetCard 2).filter
      (fun s => IsDualFace n (s : Set (Vertex n)))

/-- Every pair of distinct vertices is a dual face. -/
theorem dualPairs_eq_all_pairs (n : ℕ) :
    dualPairs n =
      (Finset.univ : Finset (Vertex n)).powersetCard 2 := by
  classical
  ext s
  constructor
  · intro hs
    exact (Finset.mem_filter.mp hs).1
  · intro hs
    have hcard : s.card = 2 :=
      (Finset.mem_powersetCard.mp hs).2
    obtain ⟨a, b, _, rfl⟩ :=
      Finset.card_eq_two.mp hcard
    exact Finset.mem_filter.mpr
      ⟨hs, by simpa using (pair_is_dual_face n a b)⟩

/-- Number of one-dimensional faces of the dual. -/
theorem dualPairs_card_choose (n : ℕ) :
    (dualPairs n).card = (2 * n).choose 2 := by
  classical
  rw [dualPairs_eq_all_pairs n]
  rw [Finset.card_powersetCard]
  simp [Vertex]

#check dualPairs_eq_all_pairs
#check dualPairs_card_choose

/-- All four-vertex faces of the Mobius dual complex. -/
noncomputable def dualQuads
    (n : ℕ) (_hn : n ≥ 4) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    ((Finset.univ : Finset (Vertex n)).powersetCard 4).filter
      (fun s => IsDualFace n (s : Set (Vertex n)))

/-- Four-vertex dual faces are exactly
    the canonical indexed squares. -/
theorem dualQuads_eq_square_image
    (n : ℕ) (hn : n ≥ 4) :
    dualQuads n hn =
      (Finset.univ : Finset (Fin n)).image
        (fun i => squareAt n hn i) := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨hps, hdual⟩ :=
      Finset.mem_filter.mp hs
    have hcard : s.card = 4 :=
      (Finset.mem_powersetCard.mp hps).2
    obtain ⟨i, hi⟩ :=
      dual_four_face_eq_some_square
        n hn s hdual hcard
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, hi.symm⟩
  · intro hs
    obtain ⟨i, _, rfl⟩ :=
      Finset.mem_image.mp hs
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,
         squareAt_card_four n hn i⟩
    · exact squareAt_is_dual_face n hn i

/-- The Mobius dual complex has exactly
    n four-vertex faces. -/
theorem dualQuads_card_n
    (n : ℕ) (hn : n ≥ 4) :
    (dualQuads n hn).card = n := by
  classical
  rw [dualQuads_eq_square_image n hn]
  rw [Finset.card_image_of_injective
    (Finset.univ : Finset (Fin n))
    (squareAt_injective n hn)]
  simp

#check dualQuads_eq_square_image
#check dualQuads_card_n

/-- Euler characteristic of the Mobius dual complex,
    computed from its face numbers. -/
noncomputable def dualEulerCharacteristic
    (n : ℕ) (hn : n ≥ 4) : ℤ :=
  (Fintype.card (Vertex n) : ℤ)
    - ((dualPairs n).card : ℤ)
    + ((dualTriangles n hn).card : ℤ)
    - ((dualQuads n hn).card : ℤ)

/-- The Euler characteristic is 8n - 2n². -/
theorem dualEulerCharacteristic_eq
    (n : ℕ) (hn : n ≥ 4) :
    dualEulerCharacteristic n hn =
      8 * (n : ℤ) - 2 * (n : ℤ)^2 := by
  have hchooseNat :
      (2 * n).choose 2 = n * (2 * n - 1) := by
    rw [Nat.choose_two_right]
    have hm :
        (2 * n) * (2 * n - 1) =
          2 * (n * (2 * n - 1)) := by
      ring
    rw [hm]
    omega
  have hchooseZ :
      (((2 * n).choose 2 : ℕ) : ℤ) =
        2 * (n : ℤ)^2 - (n : ℤ) := by
    rw [hchooseNat]
    simp only [Nat.cast_mul]
    have hpred :
        (((2 * n - 1 : ℕ) : ℤ)) =
          2 * (n : ℤ) - 1 := by
      omega
    rw [hpred]
    ring
  unfold dualEulerCharacteristic
  rw [dualPairs_card_choose n,
      dualTriangles_card_six_mul n hn,
      dualQuads_card_n n hn]
  simp only [Vertex, Fintype.card_fin]
  rw [hchooseZ]
  push_cast
  ring

#check dualEulerCharacteristic_eq

/-- The numerical cycle-rank formula
    derived from the Euler characteristic. -/
theorem dualEuler_cycle_rank_formula
    (n : ℕ) (hn : n ≥ 4) :
    1 - dualEulerCharacteristic n hn =
      2 * (n : ℤ)^2 - 8 * (n : ℤ) + 1 := by
  rw [dualEulerCharacteristic_eq n hn]
  ring

/-- The expected cycle rank is positive. -/
theorem dualEuler_cycle_rank_positive
    (n : ℕ) (hn : n ≥ 4) :
    0 < 2 * (n : ℤ)^2 - 8 * (n : ℤ) + 1 := by
  have h4 : (4 : ℤ) ≤ (n : ℤ) := by
    exact_mod_cast hn
  have hprod :
      0 ≤ (n : ℤ) * ((n : ℤ) - 4) := by
    apply mul_nonneg
    · omega
    · omega
  nlinarith

#check dualEuler_cycle_rank_formula
#check dualEuler_cycle_rank_positive

/-- All two-vertex faces surviving the
    canonical triangle-tetrahedron collapses. -/
noncomputable def finalStagePairs
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    ((Finset.univ : Finset (Vertex n)).powersetCard 2).filter
      (fun s =>
        (stageComplex n hn n).IsFace
          (s : Set (Vertex n)))

/-- Every original dual edge survives
    the first collapse sequence. -/
theorem finalStagePairs_eq_dualPairs
    (n : ℕ) (hn : n ≥ 4) :
    finalStagePairs n hn = dualPairs n := by
  classical
  ext s
  simp only [
    finalStagePairs,
    dualPairs,
    Finset.mem_filter
  ]
  constructor
  · rintro ⟨hp, hs⟩
    exact ⟨hp,
      ((final_stage_iff n hn _).mp hs).1⟩
  · rintro ⟨hp, hdual⟩
    have hcard : s.card = 2 :=
      (Finset.mem_powersetCard.mp hp).2
    refine ⟨hp,
      (final_stage_iff n hn _).2
        ⟨hdual, ?_⟩⟩
    intro i
    constructor
    · intro heq
      have heq' : s = triangleAt n hn i :=
        Finset.coe_inj.mp heq
      have ht := triangleAt_card_three n hn i
      rw [heq'] at hcard
      omega
    · intro heq
      have heq' : s = squareAt n hn i :=
        Finset.coe_inj.mp heq
      have hq := squareAt_card_four n hn i
      rw [heq'] at hcard
      omega

/-- The first collapse sequence preserves
    all binomial(2n,2) edges. -/
theorem finalStagePairs_card_choose
    (n : ℕ) (hn : n ≥ 4) :
    (finalStagePairs n hn).card =
      (2 * n).choose 2 := by
  rw [finalStagePairs_eq_dualPairs n hn]
  exact dualPairs_card_choose n

#check finalStagePairs_eq_dualPairs
#check finalStagePairs_card_choose

end MobiusTopology
