import MobiusTopology.CenteredTriangleCounting

/-!
# Third-cycle triangle candidates and center classification

Extracted from `SecondStageCollapses.lean` lines 2316-2600.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- The third centered triangle at the
    indexed center i + 1. -/
noncomputable def secondStageThirdTriangle
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {squareRotation n hn i
      (⟨1, by omega⟩ : Vertex n),
   squareRotation n hn i
      (⟨2, by omega⟩ : Vertex n),
   squareRotation n hn i
      (squareIndexVertex n hn (n + 1))}

/-- The third indexed triangle belongs
    to the centered family at i + 1. -/
theorem secondStageThirdTriangle_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageThirdTriangle n hn i ∈
      mobiusCenteredTriples n
        (squareIndexVertex n hn (i.val + 1)) := by
  classical
  let R := squareRotation n hn i
  let a : Vertex n := ⟨2, by omega⟩
  let b : Vertex n :=
    squareIndexVertex n hn (n + 1)
  let c : Vertex n := ⟨1, by omega⟩
  have haVal : a.val = 2 := by
    rfl
  have hbVal : b.val = n + 1 := by
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hcVal : c.val = 1 := by
    rfl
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
  have hcIndex :
      R c =
        squareIndexVertex n hn (i.val + 1) := by
    have h1 :
        c = squareIndexVertex n hn 1 := by
      apply Fin.ext
      change 1 = 1 % (2 * n)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [h1]
    exact squareRotation_index_vertex n hn i 1
  have hthird :
      ({R a, R b, R c} :
        Finset (Vertex n)) ∈
          mobiusCenteredTriples n (R c) :=
    centeredTriple_of_two_neighbors
      n (R c) (R a) (R b)
      hRab hRca hRcb
  have hset :
      secondStageThirdTriangle n hn i =
        ({R a, R b, R c} :
          Finset (Vertex n)) := by
    ext x
    change
      x ∈ ({R c, R a, R b} :
        Finset (Vertex n)) ↔
      x ∈ ({R a, R b, R c} :
        Finset (Vertex n))
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ]
    tauto
  rw [hset, ← hcIndex]
  exact hthird

/-- The third triangle differs from the
    canonical triangle at the same index. -/
theorem secondStageThirdTriangle_ne_canonical
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageThirdTriangle n hn i ≠
      triangleAt n hn i := by
  classical
  let R := squareRotation n hn i
  let p : Vertex n := ⟨2, by omega⟩
  let q : Vertex n :=
    squareIndexVertex n hn (n + 1)
  have hq : q.val = n + 1 := by
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hpVal : p.val = 2 := rfl
  have h0Val : (squareIndexVertex n hn 0).val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have h1Val : (squareIndexVertex n hn 1).val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  intro heq
  have hmem :
      R p ∈ triangleAt n hn i := by
    rw [← heq]
    change
      R p ∈
        ({R (⟨1, by omega⟩ : Vertex n),
          R p, R q} : Finset (Vertex n))
    simp
  rw [← squareRotation_triangle_image n hn i]
    at hmem
  obtain ⟨y, hy, hRy⟩ :=
    Finset.mem_image.mp hmem
  have hyp : y = p := R.injective hRy
  subst y
  simp only [
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hy
  rcases hy with h | h | h
  · have hv := congrArg Fin.val h
    rw [hpVal, h0Val] at hv
    omega
  · have hv := congrArg Fin.val h
    rw [hpVal, h1Val] at hv
    omega
  · have hv := congrArg Fin.val h
    rw [hpVal, hq] at hv
    omega

/-- The third triangle differs from the
    removed path triangle at the same index. -/
theorem secondStageThirdTriangle_ne_path
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageThirdTriangle n hn i ≠
      secondStagePathTriangle n hn i := by
  classical
  let R := squareRotation n hn i
  let q : Vertex n :=
    squareIndexVertex n hn (n + 1)
  have hq : q.val = n + 1 := by
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  intro heq
  have hmem :
      R q ∈ secondStagePathTriangle n hn i := by
    rw [← heq]
    change
      R q ∈
        ({R (⟨1, by omega⟩ : Vertex n),
          R (⟨2, by omega⟩ : Vertex n),
          R q} : Finset (Vertex n))
    simp
  change
    R q ∈
      ({R (⟨0, by omega⟩ : Vertex n),
        R (⟨2, by omega⟩ : Vertex n),
        R (⟨1, by omega⟩ : Vertex n)}
        : Finset (Vertex n)) at hmem
  simp only [
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hmem
  rcases hmem with h | h | h
  · have hv := congrArg Fin.val (R.injective h)
    rw [hq] at hv
    simp only at hv
    omega
  · have hv := congrArg Fin.val (R.injective h)
    rw [hq] at hv
    simp only at hv
    omega
  · have hv := congrArg Fin.val (R.injective h)
    rw [hq] at hv
    simp only at hv
    omega

/-- The third indexed triangle is
    the unique remaining triangle
    at its center. -/
theorem secondStageCenteredRemaining_eq_singleton
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageCenteredRemaining n hn
        (squareIndexVertex n hn (i.val + 1)) =
      {secondStageThirdTriangle n hn i} := by
  classical
  have hneCanon :=
    secondStageThirdTriangle_ne_canonical
      n hn i
  have hnePath :=
    secondStageThirdTriangle_ne_path
      n hn i
  have hmem :
      secondStageThirdTriangle n hn i ∈
        secondStageCenteredRemaining n hn
          (squareIndexVertex n hn (i.val + 1)) := by
    rw [secondStageCenteredRemaining_used_eq
      n hn i]
    apply Finset.mem_sdiff.mpr
    constructor
    · exact secondStageThirdTriangle_centered
        n hn i
    · intro hremoved
      simp only [
        Finset.mem_insert,
        Finset.mem_singleton
      ] at hremoved
      rcases hremoved with h | h
      · exact hneCanon h
      · exact hnePath h
  have hcard :=
    secondStageCenteredRemaining_card_one
      n hn i
  obtain ⟨u, hu⟩ :=
    Finset.card_eq_one.mp hcard
  have hU :
      secondStageThirdTriangle n hn i ∈
        ({u} : Finset (Finset (Vertex n))) := by
    rw [← hu]
    exact hmem
  have heq :
      secondStageThirdTriangle n hn i = u := by
    simpa only [Finset.mem_singleton] using hU
  rw [← heq] at hu
  exact hu

/-- A center is used exactly when its
    vertex index belongs to 1,...,n. -/
theorem secondStageUsedCenters_mem_iff
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    v ∈ secondStageUsedCenters n hn ↔
      1 ≤ v.val ∧ v.val ≤ n := by
  classical
  constructor
  · intro hv
    unfold secondStageUsedCenters at hv
    obtain ⟨i, _, rfl⟩ :=
      Finset.mem_image.mp hv
    have hval :
        (squareIndexVertex n hn
          (i.val + 1)).val = i.val + 1 := by
      change
        (i.val + 1) % (2 * n) = i.val + 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [hval]
    omega
  · rintro ⟨hv1, hvn⟩
    have hk : v.val - 1 < n := by
      omega
    let i : Fin n := ⟨v.val - 1, hk⟩
    have hi : i.val + 1 = v.val := by
      dsimp [i]
      omega
    have heq :
        squareIndexVertex n hn
          (i.val + 1) = v := by
      apply Fin.ext
      change
        (i.val + 1) % (2 * n) = v.val
      rw [hi]
      exact Nat.mod_eq_of_lt (by omega)
    unfold secondStageUsedCenters
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, heq⟩

/-- The unused centers are vertex zero
    and all vertices with index above n. -/
theorem secondStageUnusedCenters_mem_iff
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    v ∉ secondStageUsedCenters n hn ↔
      v.val = 0 ∨ n < v.val := by
  rw [secondStageUsedCenters_mem_iff n hn v]
  omega

end MobiusTopology
