import MobiusTopology.IndexedTriangleFaces

/-!
# Selected edges and their geometry in the dual complex

Extracted from `SecondStageCollapses.lean` lines 2993-3482.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- Candidate edge for the third triangle
    at indices strictly below n - 1. -/
noncomputable def secondStageThirdCycleEdge
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {squareRotation n hn i
      (⟨1, by omega⟩ : Vertex n),
   squareRotation n hn i
      (⟨2, by omega⟩ : Vertex n)}

/-- The candidate edge has exactly
    two distinct vertices. -/
theorem secondStageThirdCycleEdge_card_two
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageThirdCycleEdge n hn i).card = 2 := by
  classical
  let R := squareRotation n hn i
  have h12 :
      (⟨1, by omega⟩ : Vertex n) ≠
      (⟨2, by omega⟩ : Vertex n) := by
    intro h
    have hv : (1 : ℕ) = 2 := by
      simpa using congrArg Fin.val h
    omega
  have hR :
      R (⟨1, by omega⟩ : Vertex n) ≠
      R (⟨2, by omega⟩ : Vertex n) := by
    intro h
    exact h12 (R.injective h)
  change
    ({R (⟨1, by omega⟩ : Vertex n),
      R (⟨2, by omega⟩ : Vertex n)}
      : Finset (Vertex n)).card = 2
  simp [hR]

/-- The candidate edge is contained
    in the corresponding third triangle. -/
theorem secondStageThirdCycleEdge_subset
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageThirdCycleEdge n hn i ⊆
      secondStageThirdTriangle n hn i := by
  classical
  intro x hx
  simp only [
    secondStageThirdCycleEdge,
    secondStageThirdTriangle,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hx ⊢
  tauto

/-- A two-vertex edge contained in exactly
    one triangle of the current complex
    determines an elementary collapse pair. -/
theorem secondStage_free_edge_of_unique_triangle
    (n : ℕ) (hn : n ≥ 4)
    (e t : Finset (Vertex n))
    (he : e.card = 2)
    (ht : t.card = 3)
    (htface :
      (secondStagePathChain n hn n).IsFace
        (t : Set (Vertex n)))
    (hesub : e ⊆ t)
    (hunique :
      ∀ u ∈ secondStageFinalTriangles n hn,
        e ⊆ u → u = t) :
    IsElementaryCollapsePair n
      (secondStagePathChain n hn n) e t := by
  classical
  have hne : e ≠ t := by
    intro h
    have hc := congrArg Finset.card h
    omega
  have hproper : e ⊂ t :=
    ssubset_of_subset_of_ne hesub hne
  have hfacee :
      (secondStagePathChain n hn n).IsFace
        (e : Set (Vertex n)) :=
    (secondStagePathChain n hn n).downward_closed
      (t : Set (Vertex n))
      (e : Set (Vertex n))
      (by
        intro x hx
        exact hesub hx)
      htface
  refine
    ⟨hfacee, htface,
      Finset.card_pos.mp (by omega),
      hproper, (by omega), ?_⟩
  intro ρ hρ hρe
  by_cases hρeq :
      ρ = (e : Set (Vertex n))
  · exact Or.inl hρeq
  · right
    let u : Finset (Vertex n) :=
      Finset.univ.filter (fun x => x ∈ ρ)
    have hu_set :
        (u : Set (Vertex n)) = ρ := by
      ext x
      simp [u]
    have hρu :
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)) := by
      rw [hu_set]
      exact hρ
    have heu : e ⊆ u := by
      intro x hx
      have hxρ : x ∈ ρ := hρe hx
      simp [u, hxρ]
    have hle : u.card ≤ 3 :=
      secondStagePathChain_card_le_three
        n hn u hρu
    have hge : 2 ≤ u.card := by
      have hc := Finset.card_le_card heu
      omega
    have hu3 : u.card = 3 := by
      by_contra hnot
      have h2 : u.card = 2 := by
        omega
      have heq : e = u :=
        Finset.eq_of_subset_of_card_le
          heu (by omega)
      apply hρeq
      calc
        ρ = (u : Set (Vertex n)) :=
          hu_set.symm
        _ = (e : Set (Vertex n)) := by
          rw [← heq]
    have hu_mem :
        u ∈ secondStageFinalTriangles n hn := by
      rw [secondStageFinalTriangles_eq_remaining
        n hn]
      exact
        (mem_secondStageRemainingTriangles_iff
          n hn u).2
          ⟨hu3, hρu⟩
    have hu_t : u = t :=
      hunique u hu_mem heu
    calc
      ρ = (u : Set (Vertex n)) :=
        hu_set.symm
      _ = (t : Set (Vertex n)) :=
        congrArg
          (fun s : Finset (Vertex n) =>
            (s : Set (Vertex n))) hu_t

/-- The selected edge of every third
    indexed triangle is a face of the
    current second-stage complex. -/
theorem secondStageThirdCycleEdge_isFace
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStagePathChain n hn n).IsFace
      ((secondStageThirdCycleEdge n hn i)
        : Set (Vertex n)) := by
  classical
  have htriangle :
      (secondStagePathChain n hn n).IsFace
        ((secondStageThirdTriangle n hn i)
          : Set (Vertex n)) :=
    secondStageThirdTriangle_isFace n hn i
  have hsubset :
      (secondStageThirdCycleEdge n hn i :
        Set (Vertex n)) ⊆
      (secondStageThirdTriangle n hn i :
        Set (Vertex n)) := by
    intro x hx
    exact secondStageThirdCycleEdge_subset
      n hn i hx
  exact
    (secondStagePathChain n hn n).downward_closed
      (secondStageThirdTriangle n hn i :
        Set (Vertex n))
      (secondStageThirdCycleEdge n hn i :
        Set (Vertex n))
      hsubset
      htriangle

/-- Every remaining triangle with an
    indexed used center is the unique
    third triangle at that center. -/
theorem secondStageTriangle_at_used_center_eq_third
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (u : Finset (Vertex n))
    (hu : u ∈ secondStageFinalTriangles n hn)
    (hcenter :
      u ∈ mobiusCenteredTriples n
        (squareIndexVertex n hn (i.val + 1))) :
    u = secondStageThirdTriangle n hn i := by
  classical
  have hmem :
      u ∈ secondStageCenteredRemaining n hn
        (squareIndexVertex n hn (i.val + 1)) :=
    (mem_secondStageCenteredRemaining_iff
      n hn
      (squareIndexVertex n hn (i.val + 1))
      u).2 ⟨hu, hcenter⟩
  rw [secondStageCenteredRemaining_eq_singleton
    n hn i] at hmem
  simpa only [Finset.mem_singleton] using hmem

/-- Both endpoints of the candidate edge
    belong to the used-center family
    when the index is below n - 1. -/
theorem secondStageThirdCycleEdge_endpoints_used
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (hi : i.val + 1 < n) :
    ∀ v ∈ secondStageThirdCycleEdge n hn i,
      v ∈ secondStageUsedCenters n hn := by
  classical
  have hrot1 :
      squareRotation n hn i
        (⟨1, by omega⟩ : Vertex n) =
      squareIndexVertex n hn (i.val + 1) := by
    have hbase :
        (⟨1, by omega⟩ : Vertex n) =
          squareIndexVertex n hn 1 := by
      apply Fin.ext
      change 1 = 1 % (2 * n)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hbase]
    exact squareRotation_index_vertex n hn i 1
  have hrot2 :
      squareRotation n hn i
        (⟨2, by omega⟩ : Vertex n) =
      squareIndexVertex n hn (i.val + 2) := by
    have hbase :
        (⟨2, by omega⟩ : Vertex n) =
          squareIndexVertex n hn 2 := by
      apply Fin.ext
      change 2 = 2 % (2 * n)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hbase]
    exact squareRotation_index_vertex n hn i 2
  have hv1 :
      (squareIndexVertex n hn
        (i.val + 1)).val = i.val + 1 := by
    change
      (i.val + 1) % (2 * n) = i.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hv2 :
      (squareIndexVertex n hn
        (i.val + 2)).val = i.val + 2 := by
    change
      (i.val + 2) % (2 * n) = i.val + 2
    exact Nat.mod_eq_of_lt (by omega)
  have hused1 :
      squareIndexVertex n hn (i.val + 1) ∈
        secondStageUsedCenters n hn := by
    apply
      (secondStageUsedCenters_mem_iff
        n hn _).2
    rw [hv1]
    omega
  have hused2 :
      squareIndexVertex n hn (i.val + 2) ∈
        secondStageUsedCenters n hn := by
    apply
      (secondStageUsedCenters_mem_iff
        n hn _).2
    rw [hv2]
    omega
  intro v hv
  simp only [
    secondStageThirdCycleEdge,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hv
  rcases hv with h | h
  · rw [h, hrot1]
    exact hused1
  · rw [h, hrot2]
    exact hused2

/-- The two endpoints of the selected
    third-cycle edge are adjacent
    in the Mobius ladder. -/
theorem secondStageThirdCycleEdge_adjacent
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    Adjacent n
      (squareRotation n hn i
        (⟨1, by omega⟩ : Vertex n))
      (squareRotation n hn i
        (⟨2, by omega⟩ : Vertex n)) := by
  have hbase :
      Adjacent n
        (⟨1, by omega⟩ : Vertex n)
        (⟨2, by omega⟩ : Vertex n) := by
    unfold Adjacent
    norm_num; omega
  exact
    (squareRotation_adjacent_iff
      n hn i
      (⟨1, by omega⟩ : Vertex n)
      (⟨2, by omega⟩ : Vertex n)).mp
      hbase


/-- If a centered triangle contains the
    selected adjacent edge, its center
    must be one of the edge endpoints. -/
theorem secondStageThirdCycleEdge_center_endpoint
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (u : Finset (Vertex n))
    (v : Vertex n)
    (hcenter :
      u ∈ mobiusCenteredTriples n v)
    (hsubset :
      secondStageThirdCycleEdge n hn i ⊆ u) :
    v = squareRotation n hn i
          (⟨1, by omega⟩ : Vertex n) ∨
    v = squareRotation n hn i
          (⟨2, by omega⟩ : Vertex n) := by
  classical
  let a : Vertex n :=
    squareRotation n hn i
      (⟨1, by omega⟩ : Vertex n)
  let b : Vertex n :=
    squareRotation n hn i
      (⟨2, by omega⟩ : Vertex n)
  have hab : Adjacent n a b :=
    secondStageThirdCycleEdge_adjacent n hn i
  have ha : a ∈ u := by
    apply hsubset
    change a ∈ ({a, b} : Finset (Vertex n))
    simp
  have hb : b ∈ u := by
    apply hsubset
    change b ∈ ({a, b} : Finset (Vertex n))
    simp
  by_cases hva_eq : v = a
  · exact Or.inl hva_eq
  by_cases hvb_eq : v = b
  · exact Or.inr hvb_eq
  have hva : Adjacent n v a :=
    mobiusCenteredTriple_neighbor_of_mem
      n v a u hcenter ha (Ne.symm hva_eq)
  have hvb : Adjacent n v b :=
    mobiusCenteredTriple_neighbor_of_mem
      n v b u hcenter hb (Ne.symm hvb_eq)
  have hbv : Adjacent n b v := by
    unfold Adjacent at hvb ⊢
    tauto
  exact False.elim
    (mobius_no_three_cycles
      n hn a b v hab hbv hva)

/-- Every remaining triangle containing
    the selected edge is centered at
    one of its two endpoints. -/
theorem secondStageThirdCycleEdge_centered_at_endpoint
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (u : Finset (Vertex n))
    (hu : u ∈ secondStageFinalTriangles n hn)
    (hsub :
      secondStageThirdCycleEdge n hn i ⊆ u) :
    u ∈ mobiusCenteredTriples n
      (squareRotation n hn i
        (⟨1, by omega⟩ : Vertex n)) ∨
    u ∈ mobiusCenteredTriples n
      (squareRotation n hn i
        (⟨2, by omega⟩ : Vertex n)) := by
  classical
  obtain ⟨v, hv⟩ :=
    secondStageFinalTriangles_has_center
      n hn u hu
  have hcenter :=
    secondStageThirdCycleEdge_center_endpoint
      n hn i u v hv hsub
  rcases hcenter with h | h
  · left
    rw [← h]
    exact hv
  · right
    rw [← h]
    exact hv

/-- The next indexed third triangle does
    not contain the previous indexed center. -/
theorem secondStageThirdTriangle_next_avoids_previous
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (hi : i.val + 1 < n) :
    squareRotation n hn i
        (⟨1, by omega⟩ : Vertex n) ∉
      secondStageThirdTriangle n hn
        (⟨i.val + 1, hi⟩ : Fin n) := by
  classical
  let j : Fin n := ⟨i.val + 1, hi⟩
  let p : Vertex n :=
    squareRotation n hn i
      (⟨1, by omega⟩ : Vertex n)
  let a : Vertex n :=
    squareRotation n hn j
      (⟨1, by omega⟩ : Vertex n)
  let b : Vertex n :=
    squareRotation n hn j
      (⟨2, by omega⟩ : Vertex n)
  let c : Vertex n :=
    squareRotation n hn j
      (squareIndexVertex n hn (n + 1))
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
  have hp :
      p.val = i.val + 1 := by
    change
      (squareRotation n hn i
        (⟨1, by omega⟩ : Vertex n)).val =
          i.val + 1
    rw [hbase1]
    rw [squareRotation_index_vertex n hn i 1]
    change
      (i.val + 1) % (2 * n) = i.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  have ha :
      a.val = j.val + 1 := by
    change
      (squareRotation n hn j
        (⟨1, by omega⟩ : Vertex n)).val =
          j.val + 1
    rw [hbase1]
    rw [squareRotation_index_vertex n hn j 1]
    change
      (j.val + 1) % (2 * n) = j.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hb :
      b.val = j.val + 2 := by
    change
      (squareRotation n hn j
        (⟨2, by omega⟩ : Vertex n)).val =
          j.val + 2
    rw [hbase2]
    rw [squareRotation_index_vertex n hn j 2]
    change
      (j.val + 2) % (2 * n) = j.val + 2
    exact Nat.mod_eq_of_lt (by omega)
  have hc :
      c.val = (j.val + (n + 1)) % (2 * n) := by
    change
      (squareRotation n hn j
        (squareIndexVertex n hn (n + 1))).val =
          (j.val + (n + 1)) % (2 * n)
    rw [squareRotation_index_vertex n hn j (n + 1)]
    rfl
  intro hmem
  change p ∈ ({a, b, c} :
    Finset (Vertex n)) at hmem
  simp only [
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hmem
  rcases hmem with h | h | h
  · have hv := congrArg Fin.val h
    rw [hp, ha] at hv
    dsimp [j] at hv
    omega
  · have hv := congrArg Fin.val h
    rw [hp, hb] at hv
    dsimp [j] at hv
    omega
  · have hv := congrArg Fin.val h
    rw [hp, hc] at hv
    dsimp [j] at hv
    by_cases hlt :
        i.val + 1 + (n + 1) < 2 * n
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · have heq :
          i.val + 1 + (n + 1) = 2 * n := by
        omega
      rw [heq, Nat.mod_self] at hv
      omega

end MobiusTopology
