import MobiusTopology.FreeFaceCriteria

/-!
# Rotated paths and common-neighbor geometry

Extracted from `SecondStageCollapses.lean` lines 146-400.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- In a dual triangle, the third vertex
    connects a nonadjacent pair. -/
theorem dual_three_nonedge_common_neighbor
    (n : ℕ) (hn : n ≥ 4)
    (a b c : Vertex n)
    (hab : a ≠ b)
    (hbc : b ≠ c)
    (hac : a ≠ c)
    (hdual :
      IsDualFace n
        ({a, b, c} : Set (Vertex n)))
    (hnot : ¬ Adjacent n a b) :
    Adjacent n a c ∧ Adjacent n b c := by
  rcases dual_three_exactly_two_edges
      n hn a b c hab hbc hac hdual with
    h | h | h
  · exact (hnot h.1).elim
  · exact (hnot h.1).elim
  · exact ⟨h.1, h.2.1⟩

/-- The unique third vertex of a dual triangle
    containing the nonedge {0, 2} is 1. -/
theorem dual_three_zero_two_unique_center
    (n : ℕ) (hn : n ≥ 4)
    (x : Vertex n)
    (hx0 : x ≠ (⟨0, by omega⟩ : Vertex n))
    (hx2 : x ≠ (⟨2, by omega⟩ : Vertex n))
    (hdual :
      IsDualFace n
        ({(⟨0, by omega⟩ : Vertex n),
          (⟨2, by omega⟩ : Vertex n), x}
          : Set (Vertex n))) :
    x = (⟨1, by omega⟩ : Vertex n) := by
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨2, by omega⟩
  change IsDualFace n ({a, b, x} : Set (Vertex n))
    at hdual
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a, b] at hv
    omega
  have hax : a ≠ x := Ne.symm hx0
  have hbx : b ≠ x := Ne.symm hx2
  have hnot : ¬ Adjacent n a b := by
    intro h
    unfold Adjacent at h
    dsimp [a, b] at h
    omega
  have hcommon :=
    dual_three_nonedge_common_neighbor
      n hn a b x hab hbx hax hdual hnot
  exact path_endpoints_common_neighbor
    n hn x hcommon.1 hcommon.2

/-- The rotated endpoints of a length-two path
    have a unique common neighbor. -/
theorem rotated_path_endpoints_common_neighbor
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (x : Vertex n)
    (h0 :
      Adjacent n
        (squareRotation n hn i
          (⟨0, by omega⟩ : Vertex n)) x)
    (h2 :
      Adjacent n
        (squareRotation n hn i
          (⟨2, by omega⟩ : Vertex n)) x) :
    x = squareRotation n hn i
      (⟨1, by omega⟩ : Vertex n) := by
  let R := squareRotation n hn i
  have h0' :
      Adjacent n
        (⟨0, by omega⟩ : Vertex n)
        (R.symm x) := by
    apply (squareRotation_adjacent_iff
      n hn i
      (⟨0, by omega⟩ : Vertex n)
      (R.symm x)).mpr
    change Adjacent n
      (R (⟨0, by omega⟩ : Vertex n))
      (R (R.symm x))
    simpa only [R.apply_symm_apply] using h0
  have h2' :
      Adjacent n
        (⟨2, by omega⟩ : Vertex n)
        (R.symm x) := by
    apply (squareRotation_adjacent_iff
      n hn i
      (⟨2, by omega⟩ : Vertex n)
      (R.symm x)).mpr
    change Adjacent n
      (R (⟨2, by omega⟩ : Vertex n))
      (R (R.symm x))
    simpa only [R.apply_symm_apply] using h2
  have hx :
      R.symm x =
        (⟨1, by omega⟩ : Vertex n) :=
    path_endpoints_common_neighbor
      n hn (R.symm x) h0' h2'
  calc
    x = R (R.symm x) :=
      (R.apply_symm_apply x).symm
    _ = R (⟨1, by omega⟩ : Vertex n) :=
      congrArg R hx

/-- A rotated path has a unique center
    whenever its three vertices form
    a dual triangle. -/
theorem rotated_dual_three_unique_center
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (x : Vertex n)
    (hx0 :
      x ≠ squareRotation n hn i
        (⟨0, by omega⟩ : Vertex n))
    (hx2 :
      x ≠ squareRotation n hn i
        (⟨2, by omega⟩ : Vertex n))
    (hdual :
      IsDualFace n
        ({squareRotation n hn i
            (⟨0, by omega⟩ : Vertex n),
          squareRotation n hn i
            (⟨2, by omega⟩ : Vertex n),
          x} : Set (Vertex n))) :
    x = squareRotation n hn i
      (⟨1, by omega⟩ : Vertex n) := by
  let R := squareRotation n hn i
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨2, by omega⟩
  have hab : R a ≠ R b := by
    intro h
    have hbase : a = b := R.injective h
    have hv := congrArg Fin.val hbase
    dsimp [a, b] at hv
    omega
  have hnot : ¬ Adjacent n (R a) (R b) := by
    intro h
    have hbase : Adjacent n a b :=
      (squareRotation_adjacent_iff
        n hn i a b).mpr h
    unfold Adjacent at hbase
    dsimp [a, b] at hbase
    omega
  have hcommon :
      Adjacent n (R a) x ∧
      Adjacent n (R b) x :=
    dual_three_nonedge_common_neighbor
      n hn (R a) (R b) x
      hab (Ne.symm hx2) (Ne.symm hx0)
      hdual hnot
  exact rotated_path_endpoints_common_neighbor
    n hn i x hcommon.1 hcommon.2

/-- A surviving triangle containing the
    rotated endpoints 0 and 2 is unique. -/
theorem rotated_surviving_triangle_unique
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (u : Finset (Vertex n))
    (hu : u ∈ survivingTriangles n hn)
    (ha :
      squareRotation n hn i
        (⟨0, by omega⟩ : Vertex n) ∈ u)
    (hb :
      squareRotation n hn i
        (⟨2, by omega⟩ : Vertex n) ∈ u) :
    u =
      {squareRotation n hn i
         (⟨0, by omega⟩ : Vertex n),
       squareRotation n hn i
         (⟨2, by omega⟩ : Vertex n),
       squareRotation n hn i
         (⟨1, by omega⟩ : Vertex n)} := by
  classical
  let R := squareRotation n hn i
  let a : Vertex n :=
    R (⟨0, by omega⟩ : Vertex n)
  let b : Vertex n :=
    R (⟨2, by omega⟩ : Vertex n)
  change a ∈ u at ha
  change b ∈ u at hb
  have hab : a ≠ b := by
    intro h
    have hbase :
        (⟨0, by omega⟩ : Vertex n) =
          (⟨2, by omega⟩ : Vertex n) :=
      R.injective h
    have hv : (0 : Nat) = (2 : Nat) := by
      simpa using congrArg Fin.val hbase
    contradiction
  have hcard : u.card = 3 :=
    ((mem_survivingTriangles_iff n hn u).mp hu).1
  have hthird :
      ∃ x ∈ u, x ≠ a ∧ x ≠ b := by
    by_contra hnone
    have hsub :
        u ⊆ ({a, b} : Finset (Vertex n)) := by
      intro x hx
      have hx' : x = a ∨ x = b := by
        by_cases hxa : x = a
        · exact Or.inl hxa
        · right
          by_contra hxb
          exact hnone ⟨x, hx, hxa, hxb⟩
      simpa only [Finset.mem_insert,
        Finset.mem_singleton] using hx'
    have hle := Finset.card_le_card hsub
    have hpair :
        ({a, b} : Finset (Vertex n)).card = 2 := by
      simp [hab]
    omega
  obtain ⟨x, hx, hxa, hxb⟩ := hthird
  have htrip :
      ({a, b, x} : Finset (Vertex n)).card = 3 := by
    simp [hab, Ne.symm hxa, Ne.symm hxb]
  have hsub :
      ({a, b, x} : Finset (Vertex n)) ⊆ u := by
    intro y hy
    simp only [Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hx
  have heq : u = {a, b, x} :=
    (Finset.eq_of_subset_of_card_le
      hsub (by omega)).symm
  have hface :
      (stageComplex n hn n).IsFace
        (u : Set (Vertex n)) :=
    ((mem_survivingTriangles_iff n hn u).mp hu).2
  have hdual_u :
      IsDualFace n (u : Set (Vertex n)) :=
    ((final_stage_iff n hn _).mp hface).1
  have hseteq :
      (u : Set (Vertex n)) =
        ({a, b, x} : Set (Vertex n)) :=
    by
      simpa using congrArg (fun s : Finset (Vertex n) =>
        (s : Set (Vertex n))) heq
  have hdual :
      IsDualFace n
        ({a, b, x} : Set (Vertex n)) := by
    rw [← hseteq]
    exact hdual_u
  have hcenter :
      x = R (⟨1, by omega⟩ : Vertex n) :=
    rotated_dual_three_unique_center
      n hn i x hxa hxb hdual
  calc
    u = {a, b, x} := heq
    _ = {a, b, R (⟨1, by omega⟩ : Vertex n)} := by
      rw [hcenter]

end MobiusTopology
