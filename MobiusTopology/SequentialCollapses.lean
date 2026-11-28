import MobiusTopology.SequentialThreeVertexPaths

/-!
# Sequential Elementary Collapses

Faces remaining after removing the first k
canonical triangle-square pairs.
-/

namespace MobiusTopology

#check final_stage_card_le_three
#check final_stage_no_four
#check dual_four_face_eq_some_square
#check four_cycle_eq_some_square
#check first_half_vertex_has_index
#check four_cycle_meets_first_half
#check four_cycle_first_half_eq_some_square
#check squareRotation_zero_eq_index
#check four_cycle_rotated_zero_eq_some_square
#check squareAt_last_rotation_exists
#check squareAt_last_rotation_zero
#check squareAt_last_rotation_pos
#check squareIndexVertex_add_period
#check four_cycle_rotated_zero_normalized
#check four_cycle_rotated_zero_eq_image
#check four_cycle_zero_eq_squareAt
#check squareAt_last_vertices
#check squareAt_zero_vertices
#check four_cycle_zero_vertex_sets
#check four_cycle_zero_n_cases
#check four_cycle_zero_uses_n
#check common_neighbor_one_last
#check common_neighbor_n_last
#check common_neighbor_one_n
#check adjacent_zero_cases
#check adjacent_zero_iff
#check dual_four_face_has_ordered_cycle
#check dual_four_face_has_cycle_pattern
#check final_stage_no_four_of_classification
#check final_stage_no_canonical_pairs
#check final_stage_iff
#check stage_collapse_chain
#check OneStepCollapse
#check stage_one_step_collapse
#check stage_zero_eq_dual
#check stage_succ_eq_collapsed
#check stage_succ_iff_collapsed
#check stage_pair_is_collapse_pair
#check squareAt_injective
#check squareAt_eq_of_le
#check squareAt_rotation_add_of_lt
#check squareAt_as_rotation_of_zero
#check squareAt_eq_zero_only
#check squareAt_eq_zero_candidates
#check squareAt_zero_mem_iff
#check triangleAt_injective_of_squareAt_injective
#check triangleAt_eq_implies_squareAt_eq
#check triangleAt_ne_squareAt
#check triangleAt_card_eq
#check stage_pair_collapse_of_distinct
#check stage_pair_collapse_of_survives
#check stageComplex
#check stage_empty_face
#check stage_downward_closed
#check stage_succ_iff
#check stage_antitone
#check IsFaceAfterStage
#check stage_zero_iff
#check dual_face_card_le_four
#check dual_four_face_iff_cycle_pattern
#check final_stage_no_canonical_pairs
#check final_stage_iff
#check adjacent_iff_offsets
#check squareRotation_adjacent_iff
#check squareRotation_offset_iff
#print Adjacent


-- AUDIT A1: Kernel axiom dependencies

#print axioms stage_one_step_collapse
#print axioms stage_collapse_chain
#print axioms four_cycle_eq_some_square
#print axioms dual_four_face_eq_some_square
#print axioms final_stage_no_four
#print axioms final_stage_card_le_three

-- AUDIT A3: Elementary collapse definitions

#print IsElementaryCollapsePair
#print collapsedComplex
#print OneStepCollapse

#print collapsedComplex
#print OneStepCollapse


-- AUDIT A4.1: Mathematical definitions

#print IsCutFace

#print IsDualFace

#print mobiusDualComplex

-- AUDIT A4.2: Disconnected triple definition

#print IsDisconnectedTriple


-- AUDIT A4.3: Four-vertex face classification

#check dual_four_face_iff_cycle_pattern

#check dual_four_face_has_ordered_cycle

#check four_cycle_eq_some_square

#check dual_four_face_eq_some_square

#print axioms dual_four_face_iff_cycle_pattern

-- AUDIT A5.1: Boundary case n = 4

example
    (s : Finset (Vertex 4))
    (hs : IsDualFace 4
      (s : Set (Vertex 4)))
    (hcard : s.card = 4) :
    ∃ i : Fin 4,
      s = squareAt 4 (by omega) i := by
  exact dual_four_face_eq_some_square
    4 (by omega) s hs hcard

example
    (s : Finset (Vertex 4))
    (hs :
      (stageComplex 4 (by omega) 4).IsFace
        (s : Set (Vertex 4))) :
    s.card ≤ 3 := by
  exact final_stage_card_le_three
    4 (by omega) s hs

-- C14.1: Inspect surviving triangle families

#check triangleAt
#check triangleAt_subset_squareAt
#check final_stage_iff
#check final_stage_card_le_three
#print IsFaceAfterStage

-- C14.2: Cardinalities of canonical faces

#print triangleAt
#print squareAt
#check triangleAt_squareAt_card_step

-- C14.2.1: Evaluate canonical face sizes

#eval (triangleAt 4 (by omega)
  (⟨0, by omega⟩ : Fin 4)).card

#eval (squareAt 4 (by omega)
  (⟨0, by omega⟩ : Fin 4)).card

#check dualTriangles_card_eq_surviving_add

#check dualTriangles_eq_surviving_union_canonical
#check mem_dualTriangles_iff
#check indexed_triangle_is_dual_face

-- C14.10.1: Tools for counting connected triples

#check dualFace_iff_no_disconnected_triple

#check adjacent_iff_offsets

#check adjacent_zero_cases

#check squareRotation_adjacent_iff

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

/-- Three-vertex sets formed by a center
    and an unordered pair of its neighbors. -/
noncomputable def mobiusCenteredTriples
    (n : ℕ) (v : Vertex n) :
    Finset (Finset (Vertex n)) :=
  (mobiusNeighborPairs n v).image
    (fun s => insert v s)

/-- A centered triple consists of the center
    and a pair of its neighbors. -/
theorem mem_mobiusCenteredTriples_iff
    (n : ℕ)
    (v : Vertex n)
    (t : Finset (Vertex n)) :
    t ∈ mobiusCenteredTriples n v ↔
      ∃ s : Finset (Vertex n),
        s ∈ mobiusNeighborPairs n v ∧
        t = insert v s := by
  classical
  simp only [
    mobiusCenteredTriples,
    Finset.mem_image
  ]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩

#check mobiusCenteredTriples
#check mem_mobiusCenteredTriples_iff

/-- Adding the center is injective
    on unordered pairs of its neighbors. -/
theorem mobius_center_insert_injective
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (s t : Finset (Vertex n))
    (hs : s ∈ mobiusNeighborPairs n v)
    (ht : t ∈ mobiusNeighborPairs n v)
    (heq : insert v s = insert v t) :
    s = t := by
  classical
  have hvs : v ∉ s := by
    intro hv
    have hsub :=
      ((mem_mobiusNeighborPairs_iff n v s).mp hs).2
    exact (mobiusNeighbors_self_not_mem n hn v)
      (hsub hv)
  have hvt : v ∉ t := by
    intro hv
    have hsub :=
      ((mem_mobiusNeighborPairs_iff n v t).mp ht).2
    exact (mobiusNeighbors_self_not_mem n hn v)
      (hsub hv)
  ext x
  by_cases hx : x = v
  · subst x
    simp [hvs, hvt]
  · have hmem :=
      congrArg
        (fun u : Finset (Vertex n) => x ∈ u)
        heq
    simpa [Finset.mem_insert, hx] using hmem

#check mobius_center_insert_injective

/-- Every center determines exactly
    three distinct centered triples. -/
theorem mobiusCenteredTriples_card_three
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    (mobiusCenteredTriples n v).card = 3 := by
  classical
  have hinj :
      Set.InjOn
        (fun s : Finset (Vertex n) => insert v s)
        (↑(mobiusNeighborPairs n v) :
          Set (Finset (Vertex n))) := by
    intro s hs t ht heq
    exact mobius_center_insert_injective
      n hn v s t hs ht heq
  unfold mobiusCenteredTriples
  rw [Finset.card_image_of_injOn hinj]
  exact mobiusNeighborPairs_card_three n hn v

#check mobiusCenteredTriples_card_three

/-- All centered triples over every
    vertex of the Mobius ladder. -/
noncomputable def allMobiusCenteredTriples
    (n : ℕ) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    (Finset.univ : Finset (Vertex n)).biUnion
      (fun v => mobiusCenteredTriples n v)

/-- Membership in the union of all
    centered triple families. -/
theorem mem_allMobiusCenteredTriples_iff
    (n : ℕ)
    (t : Finset (Vertex n)) :
    t ∈ allMobiusCenteredTriples n ↔
      ∃ v : Vertex n,
        t ∈ mobiusCenteredTriples n v := by
  classical
  simp [allMobiusCenteredTriples]

#check allMobiusCenteredTriples
#check mem_allMobiusCenteredTriples_iff

/-- Every centered triple has
    exactly three distinct vertices. -/
theorem mobiusCenteredTriple_card_three
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (t : Finset (Vertex n))
    (ht : t ∈ mobiusCenteredTriples n v) :
    t.card = 3 := by
  classical
  obtain ⟨s, hs, rfl⟩ :=
    (mem_mobiusCenteredTriples_iff n v t).mp ht
  have hpair :=
    (mem_mobiusNeighborPairs_iff n v s).mp hs
  have hv : v ∉ s := by
    intro h
    exact (mobiusNeighbors_self_not_mem n hn v)
      (hpair.2 h)
  rw [Finset.card_insert_of_notMem hv]
  rw [hpair.1]

#check mobiusCenteredTriple_card_three

#check mem_mobiusCenteredTriples_iff
#check mem_mobiusNeighborPairs_iff
#check dualFace_iff_no_disconnected_triple
#check not_disconnected_triple_iff_two_edges
#check mobiusCenteredTriple_card_three

/-- Every centered triple is a face
    of the Mobius Alexander dual. -/
theorem mobiusCenteredTriple_is_dual_face
    (n : ℕ) (_hn : n ≥ 4)
    (v : Vertex n)
    (t : Finset (Vertex n))
    (ht : t ∈ mobiusCenteredTriples n v) :
    IsDualFace n (t : Set (Vertex n)) := by
  classical
  obtain ⟨s, hs, rfl⟩ :=
    (mem_mobiusCenteredTriples_iff n v t).mp ht
  obtain ⟨hcard, hsub⟩ :=
    (mem_mobiusNeighborPairs_iff n v s).mp hs
  obtain ⟨a, b, hab, rfl⟩ :=
    Finset.card_eq_two.mp hcard
  have hva : Adjacent n v a := by
    apply (mem_mobiusNeighbors_iff n v a).mp
    exact hsub (by simp)
  have hvb : Adjacent n v b := by
    apply (mem_mobiusNeighbors_iff n v b).mp
    exact hsub (by simp)
  have hav : Adjacent n a v := by
    unfold Adjacent at hva ⊢
    tauto
  have hbv : Adjacent n b v := by
    unfold Adjacent at hvb ⊢
    tauto
  change IsDualFace n (({v, a, b} : Finset (Vertex n)) : Set (Vertex n))
  apply (dualFace_iff_no_disconnected_triple n
    (({v, a, b} : Finset (Vertex n)) : Set (Vertex n))).2
  intro x y z hdisc hmem
  obtain ⟨hx, hy, hz⟩ := hmem
  simp only [
    Finset.mem_coe,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hx hy hz
  rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    simp_all [IsDisconnectedTriple]

#check mobiusCenteredTriple_is_dual_face

/-- Every centered triple belongs to
    the family of dual three-vertex faces. -/
theorem allMobiusCenteredTriples_subset_dualTriangles
    (n : ℕ) (hn : n ≥ 4) :
    allMobiusCenteredTriples n ⊆
      dualTriangles n hn := by
  intro t ht
  obtain ⟨v, hv⟩ :=
    (mem_allMobiusCenteredTriples_iff n t).mp ht
  apply (mem_dualTriangles_iff n hn t).2
  constructor
  · exact mobiusCenteredTriple_card_three
      n hn v t hv
  · exact mobiusCenteredTriple_is_dual_face
      n hn v t hv

#check allMobiusCenteredTriples_subset_dualTriangles

/-- Every dual three-vertex face
    is a centered triple. -/
theorem dualTriangles_subset_allMobiusCenteredTriples
    (n : ℕ) (hn : n ≥ 4) :
    dualTriangles n hn ⊆
      allMobiusCenteredTriples n := by
  classical
  have hsymm (x y : Vertex n)
      (h : Adjacent n x y) :
      Adjacent n y x := by
    unfold Adjacent at h ⊢
    tauto
  have hcenter
      (v x z : Vertex n)
      (hxz : x ≠ z)
      (hvx : Adjacent n v x)
      (hvz : Adjacent n v z) :
      ({v, x, z} : Finset (Vertex n)) ∈
        allMobiusCenteredTriples n := by
    apply (mem_allMobiusCenteredTriples_iff n _).2
    refine ⟨v, ?_⟩
    apply (mem_mobiusCenteredTriples_iff n v _).2
    refine ⟨{x, z}, ?_, rfl⟩
    apply (mem_mobiusNeighborPairs_iff n v _).2
    constructor
    · exact Finset.card_pair hxz
    · intro w hw
      simp only [
        Finset.mem_insert,
        Finset.mem_singleton
      ] at hw
      rcases hw with hw | hw
      · simpa [hw] using (mem_mobiusNeighbors_iff n v x).2 hvx
      · simpa [hw] using (mem_mobiusNeighbors_iff n v z).2 hvz
  intro t ht
  obtain ⟨hcard, hdual⟩ :=
    (mem_dualTriangles_iff n hn t).mp ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
    Finset.card_eq_three.mp hcard
  rcases dual_three_has_two_edges
      n a b c hab hbc hac (by simpa using hdual) with
    h | h | h
  · exact hcenter a b c hbc h.1 h.2
  · have hmem :
        ({b, a, c} : Finset (Vertex n)) ∈
          allMobiusCenteredTriples n :=
      hcenter b a c hac
        (hsymm a b h.1) h.2
    have heq :
        ({a, b, c} : Finset (Vertex n)) =
        ({b, a, c} : Finset (Vertex n)) := by
      ext w
      simp only [
        Finset.mem_insert,
        Finset.mem_singleton
      ]
      tauto
    rw [heq]
    exact hmem
  · have hmem :
        ({c, a, b} : Finset (Vertex n)) ∈
          allMobiusCenteredTriples n :=
      hcenter c a b hab
        (hsymm a c h.1)
        (hsymm b c h.2)
    have heq :
        ({a, b, c} : Finset (Vertex n)) =
        ({c, a, b} : Finset (Vertex n)) := by
      ext w
      simp only [
        Finset.mem_insert,
        Finset.mem_singleton
      ]
      tauto
    rw [heq]
    exact hmem

#check dualTriangles_subset_allMobiusCenteredTriples

/-- All dual three-vertex faces are
    exactly the centered triples. -/
theorem dualTriangles_eq_allMobiusCenteredTriples
    (n : ℕ) (hn : n ≥ 4) :
    dualTriangles n hn =
      allMobiusCenteredTriples n := by
  apply Finset.Subset.antisymm
  · exact dualTriangles_subset_allMobiusCenteredTriples
      n hn
  · exact allMobiusCenteredTriples_subset_dualTriangles
      n hn

#check dualTriangles_eq_allMobiusCenteredTriples

/-- Every non-central vertex of a centered
    triple is adjacent to its center. -/
theorem mobiusCenteredTriple_neighbor_of_mem
    (n : ℕ)
    (v w : Vertex n)
    (t : Finset (Vertex n))
    (ht : t ∈ mobiusCenteredTriples n v)
    (hw : w ∈ t)
    (hne : w ≠ v) :
    Adjacent n v w := by
  obtain ⟨s, hs, rfl⟩ :=
    (mem_mobiusCenteredTriples_iff n v t).mp ht
  have hsw : w ∈ s := by
    rcases Finset.mem_insert.mp hw with heq | hmem
    · exact False.elim (hne heq)
    · exact hmem
  have hsub :=
    ((mem_mobiusNeighborPairs_iff n v s).mp hs).2
  exact (mem_mobiusNeighbors_iff n v w).mp
    (hsub hsw)

#check mobiusCenteredTriple_neighbor_of_mem

/-- A centered triple has a unique center. -/
theorem mobiusCenteredTriple_unique_center
    (n : ℕ) (hn : n ≥ 4)
    (v w : Vertex n)
    (t : Finset (Vertex n))
    (hv : t ∈ mobiusCenteredTriples n v)
    (hw : t ∈ mobiusCenteredTriples n w) :
    v = w := by
  classical
  by_contra hne
  obtain ⟨s, hs, ht⟩ :=
    (mem_mobiusCenteredTriples_iff n v t).mp hv
  obtain ⟨hcard, hsub⟩ :=
    (mem_mobiusNeighborPairs_iff n v s).mp hs
  obtain ⟨a, b, hab, hpair⟩ :=
    Finset.card_eq_two.mp hcard
  have haS : a ∈ s := by
    rw [hpair]
    simp
  have hbS : b ∈ s := by
    rw [hpair]
    simp
  have hva : Adjacent n v a :=
    (mem_mobiusNeighbors_iff n v a).mp
      (hsub haS)
  have hvb : Adjacent n v b :=
    (mem_mobiusNeighbors_iff n v b).mp
      (hsub hbS)
  obtain ⟨r, hr, hrt⟩ :=
    (mem_mobiusCenteredTriples_iff n w t).mp hw
  have hwmem : w ∈ t := by
    rw [hrt]
    exact Finset.mem_insert_self w r
  have hcases : w = v ∨ w = a ∨ w = b := by
    rw [ht, hpair] at hwmem
    simpa only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] using hwmem
  rcases hcases with heq | heq | heq
  · exact hne heq.symm
  · subst w
    have hba : Adjacent n a b :=
      mobiusCenteredTriple_neighbor_of_mem
        n a b t hw
        (by rw [ht, hpair]; simp)
        hab.symm
    have hbv : Adjacent n b v := by
      unfold Adjacent at hvb ⊢
      tauto
    exact mobius_no_three_cycles
      n hn v a b hva hba hbv
  · subst w
    have hba : Adjacent n b a :=
      mobiusCenteredTriple_neighbor_of_mem
        n b a t hw
        (by rw [ht, hpair]; simp)
        hab
    have hav : Adjacent n a v := by
      unfold Adjacent at hva ⊢
      tauto
    exact mobius_no_three_cycles
      n hn v b a hvb hba hav

#check mobiusCenteredTriple_unique_center

/-- Centered triple families with distinct
    centers are pairwise disjoint. -/
theorem mobiusCenteredTriples_disjoint_of_ne
    (n : ℕ) (hn : n ≥ 4)
    (v w : Vertex n)
    (hvw : v ≠ w) :
    Disjoint
      (mobiusCenteredTriples n v)
      (mobiusCenteredTriples n w) := by
  apply Finset.disjoint_left.mpr
  intro t htv htw
  have heq :=
    mobiusCenteredTriple_unique_center
      n hn v w t htv htw
  exact hvw heq

#check mobiusCenteredTriples_disjoint_of_ne

/-- The Mobius dual complex has exactly
    6n three-vertex faces. -/
theorem dualTriangles_card_six_mul
    (n : ℕ) (hn : n ≥ 4) :
    (dualTriangles n hn).card = 6 * n := by
  classical
  rw [dualTriangles_eq_allMobiusCenteredTriples n hn]
  have hdisj :
      ((Finset.univ : Finset (Vertex n)) :
        Set (Vertex n)).PairwiseDisjoint
          (fun v => mobiusCenteredTriples n v) := by
    intro v _ w _ hne
    exact mobiusCenteredTriples_disjoint_of_ne
      n hn v w hne
  unfold allMobiusCenteredTriples
  rw [Finset.card_biUnion hdisj]
  simp_rw [mobiusCenteredTriples_card_three n hn]
  simp [Vertex]; omega

#check dualTriangles_card_six_mul

/-- The final collapsed Mobius dual complex
    has exactly 5n three-vertex faces. -/
theorem survivingTriangles_card_five_mul
    (n : ℕ) (hn : n ≥ 4) :
    (survivingTriangles n hn).card = 5 * n := by
  have hcount :=
    dualTriangles_card_eq_surviving_add n hn
  rw [dualTriangles_card_six_mul n hn] at hcount
  omega

#check survivingTriangles_card_five_mul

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
