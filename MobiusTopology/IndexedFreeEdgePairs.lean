import MobiusTopology.IndexedEdgeGeometry

/-!
# Uniqueness, injectivity, and compatibility of free edge pairs

Extracted from `SecondStageCollapses.lean` lines 3483-3858.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- For indices below n - 1, the selected
    edge belongs to exactly one remaining
    triangle of the second-stage complex. -/
theorem secondStageThirdCycleEdge_unique_triangle
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (hi : i.val + 1 < n)
    (u : Finset (Vertex n))
    (hu : u ∈ secondStageFinalTriangles n hn)
    (hsub :
      secondStageThirdCycleEdge n hn i ⊆ u) :
    u = secondStageThirdTriangle n hn i := by
  classical
  let j : Fin n := ⟨i.val + 1, hi⟩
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
  have hrot1 :
      squareRotation n hn i
        (⟨1, by omega⟩ : Vertex n) =
      squareIndexVertex n hn (i.val + 1) := by
    rw [hbase1]
    exact squareRotation_index_vertex n hn i 1
  have hrot2 :
      squareRotation n hn i
        (⟨2, by omega⟩ : Vertex n) =
      squareIndexVertex n hn (i.val + 2) := by
    rw [hbase2]
    exact squareRotation_index_vertex n hn i 2
  have hindex :
      i.val + 2 = j.val + 1 := by
    dsimp [j]
  have hcenters :=
    secondStageThirdCycleEdge_centered_at_endpoint
      n hn i u hu hsub
  rcases hcenters with hc | hc
  · rw [hrot1] at hc
    exact
      secondStageTriangle_at_used_center_eq_third
        n hn i u hu hc
  · rw [hrot2, hindex] at hc
    have huEq :
        u = secondStageThirdTriangle n hn j :=
      secondStageTriangle_at_used_center_eq_third
        n hn j u hu hc
    have hprevious :
        squareRotation n hn i
          (⟨1, by omega⟩ : Vertex n) ∈ u := by
      apply hsub
      simp [secondStageThirdCycleEdge]
    rw [huEq] at hprevious
    exact False.elim
      ((secondStageThirdTriangle_next_avoids_previous
        n hn i hi) hprevious)

/-- Every indexed third triangle below
    the final index admits an elementary
    collapse along its selected edge. -/
theorem secondStageThirdCycleEdge_collapse_pair
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (hi : i.val + 1 < n) :
    IsElementaryCollapsePair n
      (secondStagePathChain n hn n)
      (secondStageThirdCycleEdge n hn i)
      (secondStageThirdTriangle n hn i) := by
  classical
  have hlocal :
      secondStageThirdTriangle n hn i ∈
        secondStageCenteredRemaining n hn
          (squareIndexVertex n hn (i.val + 1)) := by
    rw [secondStageCenteredRemaining_eq_singleton
      n hn i]
    simp
  have hfinal :
      secondStageThirdTriangle n hn i ∈
        secondStageFinalTriangles n hn :=
    ((mem_secondStageCenteredRemaining_iff
      n hn
      (squareIndexVertex n hn (i.val + 1))
      (secondStageThirdTriangle n hn i)).mp
        hlocal).1
  have hremaining :
      secondStageThirdTriangle n hn i ∈
        secondStageRemainingTriangles n hn := by
    rw [← secondStageFinalTriangles_eq_remaining
      n hn]
    exact hfinal
  have hcard :
      (secondStageThirdTriangle n hn i).card =
        3 :=
    ((mem_secondStageRemainingTriangles_iff
      n hn
      (secondStageThirdTriangle n hn i)).mp
        hremaining).1
  apply secondStage_free_edge_of_unique_triangle
    n hn
    (secondStageThirdCycleEdge n hn i)
    (secondStageThirdTriangle n hn i)
    (secondStageThirdCycleEdge_card_two n hn i)
    hcard
    (secondStageThirdTriangle_isFace n hn i)
    (secondStageThirdCycleEdge_subset n hn i)
  intro u hu hsub
  exact secondStageThirdCycleEdge_unique_triangle
    n hn i hi u hu hsub

/-- Distinct indices determine distinct
    third-stage triangles. -/
theorem secondStageThirdTriangle_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStageThirdTriangle n hn) := by
  classical
  intro i j hij
  have hi :
      secondStageThirdTriangle n hn i ∈
        mobiusCenteredTriples n
          (squareIndexVertex n hn
            (i.val + 1)) :=
    secondStageThirdTriangle_centered n hn i
  have hj :
      secondStageThirdTriangle n hn i ∈
        mobiusCenteredTriples n
          (squareIndexVertex n hn
            (j.val + 1)) := by
    rw [hij]
    exact secondStageThirdTriangle_centered
      n hn j
  have hcenters :
      squareIndexVertex n hn (i.val + 1) =
        squareIndexVertex n hn (j.val + 1) :=
    mobiusCenteredTriple_unique_center
      n hn
      (squareIndexVertex n hn (i.val + 1))
      (squareIndexVertex n hn (j.val + 1))
      (secondStageThirdTriangle n hn i)
      hi hj
  exact
    (secondStageCenterIndex_injective n hn)
      hcenters

/-- Distinct indices determine distinct
    selected third-cycle edges. -/
theorem secondStageThirdCycleEdge_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStageThirdCycleEdge n hn) := by
  classical
  let a : Fin n → Vertex n :=
    fun k =>
      squareRotation n hn k
        (⟨1, by omega⟩ : Vertex n)
  let b : Fin n → Vertex n :=
    fun k =>
      squareRotation n hn k
        (⟨2, by omega⟩ : Vertex n)
  have haVal (k : Fin n) :
      (a k).val = k.val + 1 := by
    dsimp [a]
    have hbase :
        (⟨1, by omega⟩ : Vertex n) =
          squareIndexVertex n hn 1 := by
      apply Fin.ext
      change 1 = 1 % (2 * n)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hbase]
    rw [squareRotation_index_vertex n hn k 1]
    change
      (k.val + 1) % (2 * n) = k.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hbVal (k : Fin n) :
      (b k).val = k.val + 2 := by
    dsimp [b]
    have hbase :
        (⟨2, by omega⟩ : Vertex n) =
          squareIndexVertex n hn 2 := by
      apply Fin.ext
      change 2 = 2 % (2 * n)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hbase]
    rw [squareRotation_index_vertex n hn k 2]
    change
      (k.val + 2) % (2 * n) = k.val + 2
    exact Nat.mod_eq_of_lt (by omega)
  intro i j hij
  have hmemA :
      a i ∈ secondStageThirdCycleEdge n hn j := by
    rw [← hij]
    change a i ∈
      ({a i, b i} : Finset (Vertex n))
    simp
  have hmemB :
      b i ∈ secondStageThirdCycleEdge n hn j := by
    rw [← hij]
    change b i ∈
      ({a i, b i} : Finset (Vertex n))
    simp
  have hA :
      a i = a j ∨ a i = b j := by
    change a i ∈
      ({a j, b j} : Finset (Vertex n))
      at hmemA
    simpa only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] using hmemA
  have hB :
      b i = a j ∨ b i = b j := by
    change b i ∈
      ({a j, b j} : Finset (Vertex n))
      at hmemB
    simpa only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] using hmemB
  rcases hA with hAA | hAB
  · have hv := congrArg Fin.val hAA
    rw [haVal i, haVal j] at hv
    apply Fin.ext
    omega
  · rcases hB with hBA | hBB
    · have hv1 := congrArg Fin.val hAB
      have hv2 := congrArg Fin.val hBA
      rw [haVal i, hbVal j] at hv1
      rw [hbVal i, haVal j] at hv2
      apply Fin.ext
      omega
    · have hv := congrArg Fin.val hBB
      rw [hbVal i, hbVal j] at hv
      apply Fin.ext
      omega

/-- Every indexed third triangle
    has exactly three vertices. -/
theorem secondStageThirdTriangle_card_three
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageThirdTriangle n hn i).card = 3 := by
  classical
  have hlocal :
      secondStageThirdTriangle n hn i ∈
        secondStageCenteredRemaining n hn
          (squareIndexVertex n hn (i.val + 1)) := by
    rw [secondStageCenteredRemaining_eq_singleton
      n hn i]
    simp
  have hfinal :
      secondStageThirdTriangle n hn i ∈
        secondStageFinalTriangles n hn :=
    ((mem_secondStageCenteredRemaining_iff
      n hn
      (squareIndexVertex n hn (i.val + 1))
      (secondStageThirdTriangle n hn i)).mp
        hlocal).1
  rw [secondStageFinalTriangles_eq_remaining
    n hn] at hfinal
  exact
    ((mem_secondStageRemainingTriangles_iff
      n hn
      (secondStageThirdTriangle n hn i)).mp
        hfinal).1

/-- Two different indexed elementary pairs
    remain compatible after collapsing
    either one of them first. -/
theorem secondStageThirdCyclePairs_compatible
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n)
    (hi : i.val + 1 < n)
    (hj : j.val + 1 < n)
    (hij : i ≠ j) :
    IsElementaryCollapsePair n
      (collapsedComplex n
        (secondStagePathChain n hn n)
        (secondStageThirdCycleEdge n hn j)
        (secondStageThirdTriangle n hn j)
        (secondStageThirdCycleEdge_collapse_pair
          n hn j hj))
      (secondStageThirdCycleEdge n hn i)
      (secondStageThirdTriangle n hn i) := by
  classical
  have hpairi :
      IsElementaryCollapsePair n
        (secondStagePathChain n hn n)
        (secondStageThirdCycleEdge n hn i)
        (secondStageThirdTriangle n hn i) :=
    secondStageThirdCycleEdge_collapse_pair
      n hn i hi
  have hpairj :
      IsElementaryCollapsePair n
        (secondStagePathChain n hn n)
        (secondStageThirdCycleEdge n hn j)
        (secondStageThirdTriangle n hn j) :=
    secondStageThirdCycleEdge_collapse_pair
      n hn j hj
  have hdistinct :
      secondStageThirdTriangle n hn i ≠
        secondStageThirdTriangle n hn j := by
    intro h
    exact hij
      ((secondStageThirdTriangle_injective
        n hn) h)
  exact
    edge_triangle_pairs_compatible
      n
      (secondStagePathChain n hn n)
      (secondStageThirdCycleEdge n hn i)
      (secondStageThirdTriangle n hn i)
      (secondStageThirdCycleEdge n hn j)
      (secondStageThirdTriangle n hn j)
      hpairi
      hpairj
      (secondStageThirdCycleEdge_card_two
        n hn i)
      (secondStageThirdTriangle_card_three
        n hn i)
      (secondStageThirdCycleEdge_card_two
        n hn j)
      (secondStageThirdTriangle_card_three
        n hn j)
      hdistinct

/-- The selected edge of one indexed
    triangle cannot be contained in
    a different indexed third triangle. -/
theorem secondStageThirdCycleEdge_not_subset_other
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n)
    (hi : i.val + 1 < n)
    (hij : i ≠ j) :
    ¬ secondStageThirdCycleEdge n hn i ⊆
        secondStageThirdTriangle n hn j := by
  classical
  intro hsub
  have hcard :
      (secondStageThirdTriangle n hn j).card = 3 :=
    secondStageThirdTriangle_card_three
      n hn j
  have hface :
      (secondStagePathChain n hn n).IsFace
        ((secondStageThirdTriangle n hn j)
          : Set (Vertex n)) :=
    secondStageThirdTriangle_isFace
      n hn j
  have hfinal :
      secondStageThirdTriangle n hn j ∈
        secondStageFinalTriangles n hn := by
    rw [secondStageFinalTriangles_eq_remaining
      n hn]
    exact
      (mem_secondStageRemainingTriangles_iff
        n hn
        (secondStageThirdTriangle n hn j)).2
        ⟨hcard, hface⟩
  have heq :
      secondStageThirdTriangle n hn j =
        secondStageThirdTriangle n hn i :=
    secondStageThirdCycleEdge_unique_triangle
      n hn i hi
      (secondStageThirdTriangle n hn j)
      hfinal hsub
  have hji : j = i :=
    (secondStageThirdTriangle_injective
      n hn) heq
  exact hij hji.symm

end MobiusTopology
