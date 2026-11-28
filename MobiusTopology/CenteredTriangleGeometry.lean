import MobiusTopology.PathTriangleCounting

/-!
# Centered triples and disjointness of selected triangles

Extracted from `SecondStageCollapses.lean` lines 1785-1970.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- Two distinct neighbors of a vertex
    determine a centered triple. -/
theorem centeredTriple_of_two_neighbors
    (n : ℕ)
    (v : Vertex n)
    (a : Vertex n)
    (b : Vertex n)
    (hab : a ≠ b)
    (hva : Adjacent n v a)
    (hvb : Adjacent n v b) :
    ({a, b, v} : Finset (Vertex n)) ∈
      mobiusCenteredTriples n v := by
  classical
  apply (mem_mobiusCenteredTriples_iff n v _).2
  refine ⟨{a, b}, ?_, ?_⟩
  · apply (mem_mobiusNeighborPairs_iff n v _).2
    constructor
    · simp [hab]
    · intro x hx
      simp only [Finset.mem_insert,
        Finset.mem_singleton] at hx
      rcases hx with hxa | hxb
      · rw [hxa]
        exact (mem_mobiusNeighbors_iff n v a).2 hva
      · rw [hxb]
        exact (mem_mobiusNeighbors_iff n v b).2 hvb
  · ext x
    simp only [Finset.mem_insert,
      Finset.mem_singleton]
    tauto

/-- Every indexed path triangle
    belongs to the centered family
    of its rotated middle vertex. -/
theorem secondStagePathTriangle_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStagePathTriangle n hn i ∈
      mobiusCenteredTriples n
        (squareRotation n hn i
          (⟨1, by omega⟩ : Vertex n)) := by
  classical
  let R := squareRotation n hn i
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨2, by omega⟩
  let c : Vertex n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a, b] at hv
    omega
  have hRab : R a ≠ R b := by
    intro h
    exact hab (R.injective h)
  have hca : Adjacent n c a := by
    unfold Adjacent
    dsimp [c, a]
    omega
  have hcb : Adjacent n c b := by
    unfold Adjacent
    dsimp [c, b]
    omega
  have hRca : Adjacent n (R c) (R a) :=
    (squareRotation_adjacent_iff n hn i c a).mp hca
  have hRcb : Adjacent n (R c) (R b) :=
    (squareRotation_adjacent_iff n hn i c b).mp hcb
  change
    ({R a, R b, R c} : Finset (Vertex n)) ∈
      mobiusCenteredTriples n (R c)
  exact centeredTriple_of_two_neighbors
    n (R c) (R a) (R b)
    hRab hRca hRcb


/-- Each canonical triangle is centered
    at the vertex indexed by i + 1. -/
theorem triangleAt_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    triangleAt n hn i ∈
      mobiusCenteredTriples n
        (squareIndexVertex n hn (i.val + 1)) := by
  classical
  let R := squareRotation n hn i
  let a : Vertex n := squareIndexVertex n hn 0
  let b : Vertex n := squareIndexVertex n hn (n + 1)
  let c : Vertex n := squareIndexVertex n hn 1
  have haVal : a.val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hbVal : b.val = n + 1 := by
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hcVal : c.val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    omega
  have hca : Adjacent n c a := by
    unfold Adjacent
    omega
  have hcb : Adjacent n c b := by
    unfold Adjacent
    omega
  have hRab : R a ≠ R b := by
    intro h
    exact hab (R.injective h)
  have hRca : Adjacent n (R c) (R a) :=
    (squareRotation_adjacent_iff n hn i c a).mp hca
  have hRcb : Adjacent n (R c) (R b) :=
    (squareRotation_adjacent_iff n hn i c b).mp hcb
  have ht :
      triangleAt n hn i =
        ({R a, R b, R c} : Finset (Vertex n)) := by
    rw [← squareRotation_triangle_image n hn i]
    change
      ({a, c, b} : Finset (Vertex n)).image R =
        ({R a, R b, R c} : Finset (Vertex n))
    simp only [
      Finset.image_insert,
      Finset.image_singleton
    ]
    ext x
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ]
    tauto
  have hc :
      R c =
        squareIndexVertex n hn (i.val + 1) := by
    simpa [R, c] using
      squareRotation_index_vertex n hn i 1
  rw [ht, ← hc]
  exact centeredTriple_of_two_neighbors
    n (R c) (R a) (R b)
    hRab hRca hRcb

/-- Canonical triangles and the removed
    path triangles are disjoint families. -/
theorem canonicalTriangles_disjoint_secondStageRemovedTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Disjoint
      (canonicalTriangles n hn)
      (secondStageRemovedTriangles n hn) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hcanon hremoved
  have hsurv :
      u ∈ survivingTriangles n hn :=
    secondStageRemovedTriangles_subset_surviving
      n hn hremoved
  exact
    (Finset.disjoint_left.mp
      (survivingTriangles_disjoint_canonicalTriangles
        n hn)) hsurv hcanon

/-- A canonical triangle never equals
    an indexed removed path triangle. -/
theorem triangleAt_ne_secondStagePathTriangle
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n) :
    triangleAt n hn i ≠
      secondStagePathTriangle n hn j := by
  classical
  intro h
  have hc :
      triangleAt n hn i ∈
        canonicalTriangles n hn := by
    unfold canonicalTriangles
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, rfl⟩
  have hr :
      triangleAt n hn i ∈
        secondStageRemovedTriangles n hn := by
    rw [h]
    unfold secondStageRemovedTriangles
    exact Finset.mem_image.mpr
      ⟨j, Finset.mem_univ j, rfl⟩
  exact
    (Finset.disjoint_left.mp
      (canonicalTriangles_disjoint_secondStageRemovedTriangles
        n hn)) hc hr

end MobiusTopology
