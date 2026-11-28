import MobiusTopology.IndexedTriangleGeometry

/-!
# Geometry and triangle families at unused centers

Extracted from `SecondStageCollapses.lean` lines 2601-2933.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- Every center outside 1,...,n
    retains all three centered triples. -/
theorem secondStageHighCenter_card_three
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (hv : v.val = 0 ∨ n < v.val) :
    (secondStageCenteredRemaining n hn v).card =
      3 := by
  apply secondStageCenteredRemaining_card_three
    n hn v
  exact
    (secondStageUnusedCenters_mem_iff
      n hn v).2 hv

/-- A centered triple is exactly a center
    together with two distinct neighbors. -/
theorem centeredTriple_iff_two_neighbors
    (n : ℕ)
    (v : Vertex n)
    (u : Finset (Vertex n)) :
    u ∈ mobiusCenteredTriples n v ↔
      ∃ a b : Vertex n,
        a ≠ b ∧
        Adjacent n v a ∧
        Adjacent n v b ∧
        u = ({a, b, v} :
          Finset (Vertex n)) := by
  classical
  constructor
  · intro hu
    obtain ⟨s, hs, huEq⟩ :=
      (mem_mobiusCenteredTriples_iff
        n v u).mp hu
    have hpair :=
      (mem_mobiusNeighborPairs_iff
        n v s).mp hs
    have hcard : s.card = 2 := hpair.1
    have hsub := hpair.2
    obtain ⟨a, b, hab, hsEq⟩ :=
      Finset.card_eq_two.mp hcard
    have ha : a ∈ s := by
      rw [hsEq]
      simp
    have hb : b ∈ s := by
      rw [hsEq]
      simp
    have hva : Adjacent n v a :=
      (mem_mobiusNeighbors_iff n v a).mp
        (hsub ha)
    have hvb : Adjacent n v b :=
      (mem_mobiusNeighbors_iff n v b).mp
        (hsub hb)
    refine ⟨a, b, hab, hva, hvb, ?_⟩
    rw [huEq, hsEq]
    ext x
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ]
    tauto
  · rintro ⟨a, b, hab, hva, hvb, rfl⟩
    exact centeredTriple_of_two_neighbors
      n v a b hab hva hvb

/-- A triangle remains at an unaffected
    center iff it consists of that center
    and two distinct adjacent vertices. -/
theorem secondStageUnusedTriangle_iff
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (hv : v ∉ secondStageUsedCenters n hn)
    (u : Finset (Vertex n)) :
    u ∈ secondStageCenteredRemaining n hn v ↔
      ∃ a b : Vertex n,
        a ≠ b ∧
        Adjacent n v a ∧
        Adjacent n v b ∧
        u = ({a, b, v} :
          Finset (Vertex n)) := by
  rw [secondStageCenteredRemaining_unused_eq
    n hn v hv]
  exact centeredTriple_iff_two_neighbors n v u

/-- The three neighbors of a vertex
    in the second half of the Mobius ladder,
    expressed as rotations of the
    three neighbors of vertex n. -/
theorem secondStageSecondHalf_neighbors
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    mobiusNeighbors n
      (⟨n + i.val, by omega⟩ : Vertex n) =
      ({squareRotation n hn i
          (⟨0, by omega⟩ : Vertex n),
        squareRotation n hn i
          (⟨n - 1, by omega⟩ : Vertex n),
        squareRotation n hn i
          (⟨n + 1, by omega⟩ : Vertex n)}
        : Finset (Vertex n)) := by
  classical
  rw [← squareRotation_n_eq_index n hn i]
  rw [mobiusNeighbors_rotation_image_general
    n hn i
    (⟨n, by omega⟩ : Vertex n)]
  rw [mobiusNeighbors_n_eq n hn]
  simp only [
    Finset.image_insert,
    Finset.image_singleton
  ]

/-- Vertex zero is an unused center. -/
theorem secondStageZero_unused
    (n : ℕ) (hn : n ≥ 4) :
    (⟨0, by omega⟩ : Vertex n) ∉
      secondStageUsedCenters n hn := by
  exact
    (secondStageUnusedCenters_mem_iff
      n hn
      (⟨0, by omega⟩ : Vertex n)).2
      (Or.inl rfl)

/-- Every center n+i with i positive
    belongs to the unused group. -/
theorem secondStageSecondHalf_unused
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (hi : 0 < i.val) :
    (⟨n + i.val, by omega⟩ : Vertex n) ∉
      secondStageUsedCenters n hn := by
  apply
    (secondStageUnusedCenters_mem_iff
      n hn
      (⟨n + i.val, by omega⟩ : Vertex n)).2
  right
  change n < n + i.val
  omega

/-- If a vertex has exactly three distinct
    neighbors a, b, c, its centered family
    consists of exactly three triangles. -/
theorem centeredTriples_eq_three_of_neighbors
    (n : ℕ)
    (v a b c : Vertex n)
    (hneighbors :
      mobiusNeighbors n v =
        ({a, b, c} : Finset (Vertex n)))
    (hab : a ≠ b)
    (hac : a ≠ c)
    (hbc : b ≠ c) :
    mobiusCenteredTriples n v =
      ({{a, b, v}, {a, c, v}, {b, c, v}} :
        Finset (Finset (Vertex n))) := by
  classical
  have hva : Adjacent n v a := by
    apply (mem_mobiusNeighbors_iff n v a).mp
    rw [hneighbors]
    simp
  have hvb : Adjacent n v b := by
    apply (mem_mobiusNeighbors_iff n v b).mp
    rw [hneighbors]
    simp
  have hvc : Adjacent n v c := by
    apply (mem_mobiusNeighbors_iff n v c).mp
    rw [hneighbors]
    simp
  ext u
  rw [centeredTriple_iff_two_neighbors n v u]
  constructor
  · rintro ⟨x, y, hxy, hvx, hvy, rfl⟩
    have hx :
        x = a ∨ x = b ∨ x = c := by
      have hm :
          x ∈ mobiusNeighbors n v :=
        (mem_mobiusNeighbors_iff n v x).2 hvx
      rw [hneighbors] at hm
      simpa only [
        Finset.mem_insert,
        Finset.mem_singleton
      ] using hm
    have hy :
        y = a ∨ y = b ∨ y = c := by
      have hm :
          y ∈ mobiusNeighbors n v :=
        (mem_mobiusNeighbors_iff n v y).2 hvy
      rw [hneighbors] at hm
      simpa only [
        Finset.mem_insert,
        Finset.mem_singleton
      ] using hm
    rcases hx with rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl <;>
      simp_all [
        Finset.insert_comm
      ]
  · intro hu
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hu
    rcases hu with h | h | h
    · subst u
      exact ⟨a, b, hab, hva, hvb, rfl⟩
    · subst u
      exact ⟨a, c, hac, hva, hvc, rfl⟩
    · subst u
      exact ⟨b, c, hbc, hvb, hvc, rfl⟩

/-- The three remaining triangles
    centered at vertex zero. -/
theorem secondStageZero_remaining_triangles
    (n : ℕ) (hn : n ≥ 4) :
    secondStageCenteredRemaining n hn
      (⟨0, by omega⟩ : Vertex n) =
      ({{(⟨1, by omega⟩ : Vertex n),
         (⟨n, by omega⟩ : Vertex n),
         (⟨0, by omega⟩ : Vertex n)},
        {(⟨1, by omega⟩ : Vertex n),
         (⟨2 * n - 1, by omega⟩ : Vertex n),
         (⟨0, by omega⟩ : Vertex n)},
        {(⟨n, by omega⟩ : Vertex n),
         (⟨2 * n - 1, by omega⟩ : Vertex n),
         (⟨0, by omega⟩ : Vertex n)}} :
        Finset (Finset (Vertex n))) := by
  classical
  let v : Vertex n := ⟨0, by omega⟩
  let a : Vertex n := ⟨1, by omega⟩
  let b : Vertex n := ⟨n, by omega⟩
  let c : Vertex n := ⟨2 * n - 1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change (1 : ℕ) = n at hv
    omega
  have hac : a ≠ c := by
    intro h
    have hv := congrArg Fin.val h
    change (1 : ℕ) = 2 * n - 1 at hv
    omega
  have hbc : b ≠ c := by
    intro h
    have hv := congrArg Fin.val h
    change n = 2 * n - 1 at hv
    omega
  have hneighbors :
      mobiusNeighbors n v =
        ({a, b, c} : Finset (Vertex n)) := by
    exact mobiusNeighbors_zero_eq n hn
  have hvunused :
      v ∉ secondStageUsedCenters n hn :=
    secondStageZero_unused n hn
  rw [secondStageCenteredRemaining_unused_eq
    n hn v hvunused]
  exact centeredTriples_eq_three_of_neighbors
    n v a b c
    hneighbors hab hac hbc

/-- The three remaining triangles at every
    unused center in the second half
    of the Mobius ladder. -/
theorem secondStageSecondHalf_remaining_triangles
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (hi : 0 < i.val) :
    secondStageCenteredRemaining n hn
      (⟨n + i.val, by omega⟩ : Vertex n) =
      ({{squareRotation n hn i
            (⟨0, by omega⟩ : Vertex n),
         squareRotation n hn i
            (⟨n - 1, by omega⟩ : Vertex n),
         (⟨n + i.val, by omega⟩ : Vertex n)},
        {squareRotation n hn i
            (⟨0, by omega⟩ : Vertex n),
         squareRotation n hn i
            (⟨n + 1, by omega⟩ : Vertex n),
         (⟨n + i.val, by omega⟩ : Vertex n)},
        {squareRotation n hn i
            (⟨n - 1, by omega⟩ : Vertex n),
         squareRotation n hn i
            (⟨n + 1, by omega⟩ : Vertex n),
         (⟨n + i.val, by omega⟩ : Vertex n)}} :
        Finset (Finset (Vertex n))) := by
  classical
  let R := squareRotation n hn i
  let v : Vertex n :=
    ⟨n + i.val, by omega⟩
  let a : Vertex n :=
    R (⟨0, by omega⟩ : Vertex n)
  let b : Vertex n :=
    R (⟨n - 1, by omega⟩ : Vertex n)
  let c : Vertex n :=
    R (⟨n + 1, by omega⟩ : Vertex n)
  have hab : a ≠ b := by
    intro h
    have hbase :
        (⟨0, by omega⟩ : Vertex n) =
          (⟨n - 1, by omega⟩ : Vertex n) :=
      R.injective h
    have hv : (0 : Nat) = n - 1 := by
      simpa using congrArg Fin.val hbase
    omega
  have hac : a ≠ c := by
    intro h
    have hbase :
        (⟨0, by omega⟩ : Vertex n) =
          (⟨n + 1, by omega⟩ : Vertex n) :=
      R.injective h
    have hv : (0 : Nat) = n + 1 := by
      simpa using congrArg Fin.val hbase
    omega
  have hbc : b ≠ c := by
    intro h
    have hbase :
        (⟨n - 1, by omega⟩ : Vertex n) =
          (⟨n + 1, by omega⟩ : Vertex n) :=
      R.injective h
    have hv : n - 1 = n + 1 := by
      simpa using congrArg Fin.val hbase
    omega
  have hneighbors :
      mobiusNeighbors n v =
        ({a, b, c} : Finset (Vertex n)) := by
    exact secondStageSecondHalf_neighbors n hn i
  have hvunused :
      v ∉ secondStageUsedCenters n hn :=
    secondStageSecondHalf_unused n hn i hi
  change
    secondStageCenteredRemaining n hn v =
      ({{a, b, v}, {a, c, v}, {b, c, v}} :
        Finset (Finset (Vertex n)))
  rw [secondStageCenteredRemaining_unused_eq
    n hn v hvunused]
  exact centeredTriples_eq_three_of_neighbors
    n v a b c
    hneighbors hab hac hbc

end MobiusTopology
