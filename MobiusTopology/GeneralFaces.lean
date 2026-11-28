import MobiusTopology.EightVertexExamples
namespace MobiusTopology

/-- The path {0,1,2} is a dual face for every n >= 4. -/
theorem path_triple_is_dual_face_general
    (n : ℕ) (hn : n ≥ 4) :
    IsDualFace n
      ({(⟨0, by omega⟩ : Vertex n),
        (⟨1, by omega⟩ : Vertex n),
        (⟨2, by omega⟩ : Vertex n)}
        : Set (Vertex n)) := by
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨2, by omega⟩
  change IsDualFace n ({a, b, c} : Set (Vertex n))
  have eab : Adjacent n a b := by
    dsimp [Adjacent, a, b]
    omega
  have ebc : Adjacent n b c := by
    dsimp [Adjacent, b, c]
    omega
  have eba : Adjacent n b a :=
    adjacent_symmetric n a b eab
  have ecb : Adjacent n c b :=
    adjacent_symmetric n b c ebc
  apply (dualFace_iff_no_disconnected_triple n _).mpr
  intro x y z htrip hxyz
  obtain ⟨hx, hy, hz⟩ := hxyz
  simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    simp_all [IsDisconnectedTriple]


/-- The only common neighbor of 0 and 2 is 1. -/
theorem path_endpoints_common_neighbor
    (n : ℕ) (hn : n ≥ 4)
    (x : Vertex n)
    (h0x : Adjacent n
      (⟨0, by omega⟩ : Vertex n) x)
    (h2x : Adjacent n
      (⟨2, by omega⟩ : Vertex n) x) :
    x = (⟨1, by omega⟩ : Vertex n) := by
  apply Fin.ext
  change x.val = 1
  unfold Adjacent at h0x h2x
  dsimp at h0x h2x
  omega


/-- The path {0,1,2} cannot be extended for n >= 4. -/
theorem path_triple_no_fourth_general
    (n : ℕ) (hn : n ≥ 4)
    (x : Vertex n)
    (hx0 : x ≠ (⟨0, by omega⟩ : Vertex n))
    (hx1 : x ≠ (⟨1, by omega⟩ : Vertex n))
    (hx2 : x ≠ (⟨2, by omega⟩ : Vertex n)) :
    ¬ IsDualFace n
      ({(⟨0, by omega⟩ : Vertex n),
        (⟨1, by omega⟩ : Vertex n),
        (⟨2, by omega⟩ : Vertex n), x}
        : Set (Vertex n)) := by
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨2, by omega⟩
  change ¬ IsDualFace n ({a, b, c, x} : Set (Vertex n))
  intro hface
  have h01 : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a, b] at hv
    omega
  have h02 : a ≠ c := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a, c] at hv
    omega
  have h12 : b ≠ c := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [b, c] at hv
    omega
  have h0x : a ≠ x := Ne.symm hx0
  have h1x : b ≠ x := Ne.symm hx1
  have h2x : c ≠ x := Ne.symm hx2
  have hp :=
    (dual_four_face_iff_cycle_pattern n hn
      a b c x h01 h02 h0x h12 h1x h2x).mp hface
  have h02no : ¬ Adjacent n a c := by
    intro h
    dsimp [Adjacent, a, c] at h
    omega
  rcases hp with
      ⟨_, _, e2x, e0x⟩
    | ⟨_, _, _, e02⟩
    | ⟨e02, _, _, _⟩
  · have hxb : x = b :=
      path_endpoints_common_neighbor n hn x e0x e2x
    exact hx1 hxb
  · exact h02no e02
  · exact h02no e02

/-- The path {0,1,2} is maximal for every n >= 4. -/
theorem path_triple_maximal_general
    (n : ℕ) (hn : n ≥ 4) :
    IsDualFace n
      ({(⟨0, by omega⟩ : Vertex n),
        (⟨1, by omega⟩ : Vertex n),
        (⟨2, by omega⟩ : Vertex n)}
        : Set (Vertex n)) ∧
    ∀ t : Set (Vertex n),
      IsDualFace n t →
      ({(⟨0, by omega⟩ : Vertex n),
        (⟨1, by omega⟩ : Vertex n),
        (⟨2, by omega⟩ : Vertex n)}
        : Set (Vertex n)) ⊆ t →
      t = ({(⟨0, by omega⟩ : Vertex n),
            (⟨1, by omega⟩ : Vertex n),
            (⟨2, by omega⟩ : Vertex n)}
            : Set (Vertex n)) := by
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨2, by omega⟩
  change IsDualFace n ({a, b, c} : Set (Vertex n)) ∧
    ∀ t : Set (Vertex n),
      IsDualFace n t →
      ({a, b, c} : Set (Vertex n)) ⊆ t →
      t = ({a, b, c} : Set (Vertex n))
  constructor
  · exact path_triple_is_dual_face_general n hn
  · intro t ht hsub
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hnot
      have hx0 : x ≠ a := by
        intro h
        apply hnot
        simp [h]
      have hx1 : x ≠ b := by
        intro h
        apply hnot
        simp [h]
      have hx2 : x ≠ c := by
        intro h
        apply hnot
        simp [h]
      have hsub4 :
          ({a, b, c, x} : Set (Vertex n)) ⊆ t := by
        intro y hy
        simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hsub (by simp)
        · exact hsub (by simp)
        · exact hsub (by simp)
        · exact hx
      have hfour :
          IsDualFace n
            ({a, b, c, x} : Set (Vertex n)) :=
        dualFace_downward_closed n t _ hsub4 ht
      exact path_triple_no_fourth_general
        n hn x hx0 hx1 hx2 hfour
    · exact hsub

/-- The canonical path has exactly three vertices. -/
theorem path_triple_card_three_general
    (n : ℕ) (hn : n ≥ 4) :
    ({(⟨0, by omega⟩ : Vertex n),
      (⟨1, by omega⟩ : Vertex n),
      (⟨2, by omega⟩ : Vertex n)}
      : Finset (Vertex n)).card = 3 := by
  classical
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨2, by omega⟩
  change ({a, b, c} : Finset (Vertex n)).card = 3
  apply Finset.card_triple_eq_three_iff.mpr
  constructor
  · intro h
    have hv := congrArg Fin.val h
    dsimp [a, b] at hv
    omega
  constructor
  · intro h
    have hv := congrArg Fin.val h
    dsimp [a, c] at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    dsimp [b, c] at hv
    omega

/-- For every n >= 4, D_n has maximal faces of
    different cardinalities. -/
theorem Dn_not_pure_witness
    (n : ℕ) (hn : n ≥ 4) :
    ∃ s t : Finset (Vertex n),
      s.card = 3 ∧
      t.card = 4 ∧
      IsDualFace n (s : Set (Vertex n)) ∧
      IsDualFace n (t : Set (Vertex n)) ∧
      (∀ u : Finset (Vertex n),
        s ⊆ u →
        IsDualFace n (u : Set (Vertex n)) →
        u = s) ∧
      (∀ u : Finset (Vertex n),
        t ⊆ u →
        IsDualFace n (u : Set (Vertex n)) →
        u = t) := by
  classical
  let s : Finset (Vertex n) :=
    {⟨0, by omega⟩,
     ⟨1, by omega⟩,
     ⟨2, by omega⟩}
  obtain ⟨t, ht, htcard⟩ :=
    (dual_max_face_card_four n hn).1
  have hscard : s.card = 3 := by
    simpa only [s] using
      path_triple_card_three_general n hn
  have hs :
      IsDualFace n (s : Set (Vertex n)) := by
    simpa only [s, Finset.coe_insert,
      Finset.coe_singleton] using
      (path_triple_maximal_general n hn).1
  have hsmax :
      ∀ u : Finset (Vertex n),
        s ⊆ u →
        IsDualFace n (u : Set (Vertex n)) →
        u = s := by
    intro u hsu hu
    have hsub :
        (s : Set (Vertex n)) ⊆
        (u : Set (Vertex n)) := by
      intro x hx
      exact hsu hx
    have hsub' :
        ({(⟨0, by omega⟩ : Vertex n),
          (⟨1, by omega⟩ : Vertex n),
          (⟨2, by omega⟩ : Vertex n)}
          : Set (Vertex n)) ⊆
        (u : Set (Vertex n)) := by
      simpa only [s, Finset.coe_insert,
        Finset.coe_singleton] using hsub
    have heq :
        (u : Set (Vertex n)) =
        (s : Set (Vertex n)) := by
      have h :=
        (path_triple_maximal_general n hn).2
          (u : Set (Vertex n)) hu hsub'
      simpa only [s, Finset.coe_insert,
        Finset.coe_singleton] using h
    exact Finset.coe_injective heq
  have htmax :
      ∀ u : Finset (Vertex n),
        t ⊆ u →
        IsDualFace n (u : Set (Vertex n)) →
        u = t :=
    (dual_four_face_maximal n hn t ht htcard).2
  exact ⟨s, t, hscard, htcard,
    hs, ht, hsmax, htmax⟩


end MobiusTopology
