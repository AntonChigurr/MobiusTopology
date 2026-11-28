import MobiusTopology.CollapseIndexArithmetic

/-!
# The final edge, neighboring vertices, and unique center

Extracted from `SecondStageCollapses.lean` lines 4717-5104.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- Candidate free edge of the last
    remaining indexed third triangle. -/
noncomputable def secondStageLastEdge
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Vertex n) :=
  {squareIndexVertex n hn 0,
   squareIndexVertex n hn (n + 1)}

/-- The candidate edge has two
    distinct vertices. -/
theorem secondStageLastEdge_card_two
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageLastEdge n hn).card = 2 := by
  classical
  have h0 :
      (squareIndexVertex n hn 0).val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hn1 :
      (squareIndexVertex n hn (n + 1)).val =
        n + 1 := by
    change
      (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hne :
      squareIndexVertex n hn 0 ≠
        squareIndexVertex n hn (n + 1) := by
    intro h
    have hv := congrArg Fin.val h
    rw [h0, hn1] at hv
    omega
  simp [secondStageLastEdge, hne]

/-- The candidate edge belongs
    to the last third triangle. -/
theorem secondStageLastEdge_subset
    (n : ℕ) (hn : n ≥ 4) :
    secondStageLastEdge n hn ⊆
      secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n) := by
  classical
  rw [secondStageThirdTriangle_last_eq n hn]
  intro x hx
  simp only [
    secondStageLastEdge,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hx
  rcases hx with rfl | rfl
  · simp
  · simp

/-- The last indexed third triangle
    survives the complete sequence of
    the other third-cycle collapses. -/
theorem secondStageLastTriangle_survives_full_chain
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleAfter n hn
      (secondStageThirdCycleIndices n)
      (by
        intro i hi
        exact hi)).IsFace
      ((secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n))
          : Set (Vertex n)) := by
  classical
  let j : Fin n := ⟨n - 1, by omega⟩
  have hjnot :
      j ∉ secondStageThirdCycleIndices n := by
    intro hj
    have hlt :=
      (mem_secondStageThirdCycleIndices_iff
        n j).mp hj
    dsimp [j] at hlt
    omega
  have hnotRemoved :
      secondStageThirdTriangle n hn j ∉
        secondStageThirdCycleRemoved n hn
          (secondStageThirdCycleIndices n) :=
    (secondStageThirdCycle_pair_not_removed
      n hn
      (secondStageThirdCycleIndices n)
      j hjnot).2
  have hface :
      (secondStagePathChain n hn n).IsFace
        ((secondStageThirdTriangle n hn j)
          : Set (Vertex n)) :=
    secondStageThirdTriangle_isFace n hn j
  exact
    (secondStageThirdCycleAfter_isFace_iff
      n hn
      (secondStageThirdCycleIndices n)
      (by
        intro i hi
        exact hi)
      (secondStageThirdTriangle n hn j)).2
      ⟨hface, hnotRemoved⟩

/-- The candidate edge of the last
    indexed triangle survives the
    complete third-cycle collapse chain. -/
theorem secondStageLastEdge_isFace_full_chain
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleAfter n hn
      (secondStageThirdCycleIndices n)
      (by
        intro i hi
        exact hi)).IsFace
      ((secondStageLastEdge n hn)
        : Set (Vertex n)) := by
  classical
  have htriangle :
      (secondStageThirdCycleAfter n hn
        (secondStageThirdCycleIndices n)
        (by
          intro i hi
          exact hi)).IsFace
        ((secondStageThirdTriangle n hn
          (⟨n - 1, by omega⟩ : Fin n))
          : Set (Vertex n)) :=
    secondStageLastTriangle_survives_full_chain
      n hn
  have hsubset :
      (secondStageLastEdge n hn :
        Set (Vertex n)) ⊆
      (secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n) :
          Set (Vertex n)) := by
    intro x hx
    exact secondStageLastEdge_subset
      n hn hx
  exact
    (secondStageThirdCycleAfter n hn
      (secondStageThirdCycleIndices n)
      (by
        intro i hi
        exact hi)).downward_closed
      (secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n) :
          Set (Vertex n))
      (secondStageLastEdge n hn :
        Set (Vertex n))
      hsubset
      htriangle

/-- Any common neighbor of vertices
    0 and n+1 is either 1 or n. -/
theorem secondStageLastEdge_common_neighbor
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (ha :
      Adjacent n v
        (squareIndexVertex n hn 0))
    (hb :
      Adjacent n v
        (squareIndexVertex n hn (n + 1))) :
    v = squareIndexVertex n hn 1 ∨
    v = squareIndexVertex n hn n := by
  have h0 :
      (squareIndexVertex n hn 0).val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hn1 :
      (squareIndexVertex n hn (n + 1)).val =
        n + 1 := by
    change
      (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  have h1 :
      (squareIndexVertex n hn 1).val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hnval :
      (squareIndexVertex n hn n).val = n := by
    change n % (2 * n) = n
    exact Nat.mod_eq_of_lt (by omega)
  unfold Adjacent at ha hb
  rw [h0] at ha
  rw [hn1] at hb
  have hvbound : v.val < 2 * n := v.isLt
  have hv :
      v.val = 1 ∨ v.val = n := by
    rcases ha with ⟨_, ha⟩
    rcases hb with ⟨_, hb⟩
    omega
  rcases hv with hv | hv
  · left
    apply Fin.ext
    rw [h1]
    exact hv
  · right
    apply Fin.ext
    rw [hnval]
    exact hv

/-- The two endpoints of the last
    candidate edge are not adjacent
    in the Mobius ladder. -/
theorem secondStageLastEdge_nonadjacent
    (n : ℕ) (hn : n ≥ 4) :
    ¬ Adjacent n
      (squareIndexVertex n hn 0)
      (squareIndexVertex n hn (n + 1)) := by
  have h0 :
      (squareIndexVertex n hn 0).val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hn1 :
      (squareIndexVertex n hn (n + 1)).val =
        n + 1 := by
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  intro h
  unfold Adjacent at h
  rw [h0, hn1] at h
  omega

/-- A centered triangle containing the
    last candidate edge can only be
    centered at vertex 1 or vertex n. -/
theorem secondStageLastEdge_center_cases
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (v : Vertex n)
    (hcenter :
      u ∈ mobiusCenteredTriples n v)
    (hsub :
      secondStageLastEdge n hn ⊆ u) :
    v = squareIndexVertex n hn 1 ∨
    v = squareIndexVertex n hn n := by
  classical
  let a : Vertex n :=
    squareIndexVertex n hn 0
  let b : Vertex n :=
    squareIndexVertex n hn (n + 1)
  have hab : a ≠ b := by
    intro h
    have hc :=
      secondStageLastEdge_card_two n hn
    change
      ({a, b} : Finset (Vertex n)).card = 2
      at hc
    rw [h] at hc
    simp at hc
  have ha : a ∈ u := by
    apply hsub
    change a ∈ ({a, b} : Finset (Vertex n))
    simp
  have hb : b ∈ u := by
    apply hsub
    change b ∈ ({a, b} : Finset (Vertex n))
    simp
  have hnonadj : ¬ Adjacent n a b :=
    secondStageLastEdge_nonadjacent n hn
  have hane : a ≠ v := by
    intro hav
    have hbne : b ≠ v := by
      intro hbv
      exact hab (hav.trans hbv.symm)
    have hvb : Adjacent n v b :=
      mobiusCenteredTriple_neighbor_of_mem
        n v b u hcenter hb hbne
    rw [← hav] at hvb
    exact hnonadj hvb
  have hbne : b ≠ v := by
    intro hbv
    have hane' : a ≠ v := by
      intro hav
      exact hab (hav.trans hbv.symm)
    have hva : Adjacent n v a :=
      mobiusCenteredTriple_neighbor_of_mem
        n v a u hcenter ha hane'
    rw [← hbv] at hva
    have hab_adj : Adjacent n a b := by
      unfold Adjacent at hva ⊢
      tauto
    exact hnonadj hab_adj
  have hva : Adjacent n v a :=
    mobiusCenteredTriple_neighbor_of_mem
      n v a u hcenter ha hane
  have hvb : Adjacent n v b :=
    mobiusCenteredTriple_neighbor_of_mem
      n v b u hcenter hb hbne
  exact secondStageLastEdge_common_neighbor
    n hn v hva hvb

/-- The first indexed third triangle
    has vertices 1, 2, and n+1. -/
theorem secondStageThirdTriangle_zero_eq
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdTriangle n hn
      (⟨0, by omega⟩ : Fin n) =
    ({squareIndexVertex n hn 1,
      squareIndexVertex n hn 2,
      squareIndexVertex n hn (n + 1)} :
        Finset (Vertex n)) := by
  classical
  let j : Fin n := ⟨0, by omega⟩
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
      squareIndexVertex n hn 1 := by
    rw [hbase1]
    rw [squareRotation_index_vertex n hn j 1]
  have hR2 :
      squareRotation n hn j
        (⟨2, by omega⟩ : Vertex n) =
      squareIndexVertex n hn 2 := by
    rw [hbase2]
    rw [squareRotation_index_vertex n hn j 2]
  have hRq :
      squareRotation n hn j
        (squareIndexVertex n hn (n + 1)) =
      squareIndexVertex n hn (n + 1) := by
    rw [squareRotation_index_vertex n hn j (n + 1)]
    simp [j]
  change
    ({squareRotation n hn j
        (⟨1, by omega⟩ : Vertex n),
      squareRotation n hn j
        (⟨2, by omega⟩ : Vertex n),
      squareRotation n hn j
        (squareIndexVertex n hn (n + 1))} :
        Finset (Vertex n)) = _
  rw [hR1, hR2, hRq]

/-- The last candidate edge is not
    contained in the first indexed
    third-stage triangle. -/
theorem secondStageLastEdge_not_subset_zero
    (n : ℕ) (hn : n ≥ 4) :
    ¬ secondStageLastEdge n hn ⊆
      secondStageThirdTriangle n hn
        (⟨0, by omega⟩ : Fin n) := by
  classical
  have h0 :
      (squareIndexVertex n hn 0).val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have h1 :
      (squareIndexVertex n hn 1).val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h2 :
      (squareIndexVertex n hn 2).val = 2 := by
    change 2 % (2 * n) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have hn1 :
      (squareIndexVertex n hn (n + 1)).val =
        n + 1 := by
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  intro hsub
  have hmem :
      squareIndexVertex n hn 0 ∈
        secondStageThirdTriangle n hn
          (⟨0, by omega⟩ : Fin n) := by
    apply hsub
    simp [secondStageLastEdge]
  rw [secondStageThirdTriangle_zero_eq
    n hn] at hmem
  simp only [
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hmem
  rcases hmem with h | h | h
  · have hv := congrArg Fin.val h
    rw [h0, h1] at hv
    omega
  · have hv := congrArg Fin.val h
    rw [h0, h2] at hv
    omega
  · have hv := congrArg Fin.val h
    rw [h0, hn1] at hv
    omega

end MobiusTopology
