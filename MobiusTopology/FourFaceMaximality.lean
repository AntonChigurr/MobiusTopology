import MobiusTopology.FourFaceClassification

/-!
# Maximal dual faces and dimension bounds

Original declarations and proofs from `FourFaces.lean`.
-/

namespace MobiusTopology

/-- Every four-cycle in a Mobius ladder is induced. -/
theorem four_cycle_no_diagonals
    (n : ℕ) (hn : n ≥ 4)
    (a b c d : Vertex n)
    (eab : Adjacent n a b)
    (ebc : Adjacent n b c)
    (ecd : Adjacent n c d)
    (_eda : Adjacent n d a) :
    ¬ Adjacent n a c ∧
    ¬ Adjacent n b d := by
  constructor
  · intro eac
    exact mobius_triangle_free n hn a b c
      ⟨eab, ebc,
       adjacent_symmetric n a c eac⟩
  · intro ebd
    exact mobius_triangle_free n hn b c d
      ⟨ebc, ecd,
       adjacent_symmetric n b d ebd⟩

/-- A four-cycle cannot be extended to a five-vertex dual face. -/
theorem four_cycle_no_fifth_dual_face
    (n : ℕ) (hn : n ≥ 4)
    (a b c d e : Vertex n)
    (hac : a ≠ c) (hbd : b ≠ d)
    (hae : a ≠ e) (hbe : b ≠ e)
    (hce : c ≠ e) (hde : d ≠ e)
    (eab : Adjacent n a b)
    (ebc : Adjacent n b c)
    (ecd : Adjacent n c d)
    (eda : Adjacent n d a) :
    ¬ IsDualFace n
      ({a, b, c, d, e} : Set (Vertex n)) := by
  intro hface
  have h_ace :
      IsDualFace n ({a, c, e} : Set (Vertex n)) := by
    apply dualFace_downward_closed n
      ({a, b, c, d, e} : Set (Vertex n))
      ({a, c, e} : Set (Vertex n))
    · intro v hv
      simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at hv ⊢
      tauto
    · exact hface
  have h_bde :
      IsDualFace n ({b, d, e} : Set (Vertex n)) := by
    apply dualFace_downward_closed n
      ({a, b, c, d, e} : Set (Vertex n))
      ({b, d, e} : Set (Vertex n))
    · intro v hv
      simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at hv ⊢
      tauto
    · exact hface
  have hdiag :=
    four_cycle_no_diagonals n hn a b c d
      eab ebc ecd eda
  have h₁ :=
    dual_triple_edge_condition n a c e
      hac hce hae h_ace
  have h₂ :=
    dual_triple_edge_condition n b d e
      hbd hde hbe h_bde
  have hae_edge : Adjacent n a e :=
    h₁.1.resolve_left hdiag.1
  have hbe_edge : Adjacent n b e :=
    h₂.1.resolve_left hdiag.2
  exact mobius_triangle_free n hn a b e
    ⟨eab, hbe_edge,
      adjacent_symmetric n a e hae_edge⟩


/-- No five distinct vertices form a dual face for n >= 4. -/
theorem dual_five_not_face
    (n : ℕ) (hn : n ≥ 4)
    (a b c d e : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) :
    ¬ IsDualFace n
      ({a, b, c, d, e} : Set (Vertex n)) := by
  intro hfive
  have hfour :
      IsDualFace n ({a, b, c, d} : Set (Vertex n)) := by
    apply dualFace_downward_closed n
      ({a, b, c, d, e} : Set (Vertex n))
      ({a, b, c, d} : Set (Vertex n))
    · intro x hx
      simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢
      tauto
    · exact hfive
  have hp :=
    (dual_four_face_iff_cycle_pattern n hn
      a b c d hab hac had hbc hbd hcd).mp hfour
  rcases hp with
      ⟨eab, ebc, ecd, ead⟩
    | ⟨eab, ebd, ecd, eac⟩
    | ⟨eac, ebc, ebd, ead⟩
  · exact
      (four_cycle_no_fifth_dual_face n hn a b c d e
        hac hbd hae hbe hce hde
        eab ebc ecd
        (adjacent_symmetric n a d ead)) hfive
  · have hperm :
        IsDualFace n
          ({a, b, d, c, e} : Set (Vertex n)) := by
      have hs :
          ({a, b, d, c, e} : Set (Vertex n)) =
          ({a, b, c, d, e} : Set (Vertex n)) := by
        ext x
        simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff]
        tauto
      rw [hs]
      exact hfive
    exact
      (four_cycle_no_fifth_dual_face n hn a b d c e
        had hbc hae hbe hde hce
        eab ebd
        (adjacent_symmetric n c d ecd)
        (adjacent_symmetric n a c eac)) hperm
  · have hperm :
        IsDualFace n
          ({a, c, b, d, e} : Set (Vertex n)) := by
      have hs :
          ({a, c, b, d, e} : Set (Vertex n)) =
          ({a, b, c, d, e} : Set (Vertex n)) := by
        ext x
        simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff]
        tauto
      rw [hs]
      exact hfive
    exact
      (four_cycle_no_fifth_dual_face n hn a c b d e
        hab hcd hae hce hbe hde
        eac
        (adjacent_symmetric n b c ebc)
        ebd
        (adjacent_symmetric n a d ead)) hperm


/-- No dual face contains five distinct vertices. -/
theorem dual_face_no_five_members
    (n : ℕ) (hn : n ≥ 4)
    (s : Set (Vertex n))
    (hface : IsDualFace n s)
    (a b c d e : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e)
    (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hd : d ∈ s)
    (he : e ∈ s) :
    False := by
  have hsub :
      ({a, b, c, d, e} : Set (Vertex n)) ⊆ s := by
    intro x hx
    simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
  have hfive :
      IsDualFace n
        ({a, b, c, d, e} : Set (Vertex n)) :=
    dualFace_downward_closed n s _ hsub hface
  exact (dual_five_not_face n hn a b c d e
    hab hac had hae hbc hbd hbe hcd hce hde) hfive


/-- Every dual face has at most four vertices. -/
theorem dual_face_card_le_four
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n))
    (hs : IsDualFace n (s : Set (Vertex n))) :
    s.card ≤ 4 := by
  classical
  by_contra hle
  have hge : 5 ≤ s.card := by omega
  obtain ⟨t, hts, hcard⟩ :=
    Finset.exists_subset_card_eq hge
  let f : Fin 5 → {x : Vertex n // x ∈ t} :=
    (Finset.equivFinOfCardEq hcard).symm
  have hmem (i : Fin 5) :
      (f i).val ∈ s :=
    hts (f i).property
  have hne (i j : Fin 5) (hij : i ≠ j) :
      (f i).val ≠ (f j).val := by
    intro heq
    apply hij
    apply (Finset.equivFinOfCardEq hcard).symm.injective
    exact Subtype.ext heq
  exact dual_face_no_five_members n hn
    (s : Set (Vertex n)) hs
    (f 0).val (f 1).val (f 2).val
    (f 3).val (f 4).val
    (hne 0 1 (by decide))
    (hne 0 2 (by decide))
    (hne 0 3 (by decide))
    (hne 0 4 (by decide))
    (hne 1 2 (by decide))
    (hne 1 3 (by decide))
    (hne 1 4 (by decide))
    (hne 2 3 (by decide))
    (hne 2 4 (by decide))
    (hne 3 4 (by decide))
    (hmem 0) (hmem 1) (hmem 2)
    (hmem 3) (hmem 4)

/-- The canonical square has exactly four vertices. -/
theorem canonical_square_card_four
    (n : ℕ) (hn : n ≥ 4) :
    ({(⟨0, by omega⟩ : Vertex n),
      (⟨1, by omega⟩ : Vertex n),
      (⟨n + 1, by omega⟩ : Vertex n),
      (⟨n, by omega⟩ : Vertex n)}
        : Finset (Vertex n)).card = 4 := by
  classical
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨n + 1, by omega⟩
  let d : Vertex n := ⟨n, by omega⟩
  change ({a, b, c, d} : Finset (Vertex n)).card = 4
  apply Finset.card_eq_four.mpr
  refine ⟨a, b, c, d, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals
    intro h
    have hv := congrArg Fin.val h
    dsimp [a, b, c, d] at hv
    omega

/-- The maximum cardinality of a dual face is four. -/
theorem dual_max_face_card_four
    (n : ℕ) (hn : n ≥ 4) :
    (∃ s : Finset (Vertex n),
      IsDualFace n (s : Set (Vertex n)) ∧
      s.card = 4) ∧
    (∀ s : Finset (Vertex n),
      IsDualFace n (s : Set (Vertex n)) →
      s.card ≤ 4) := by
  classical
  constructor
  · let s : Finset (Vertex n) :=
      {⟨0, by omega⟩,
       ⟨1, by omega⟩,
       ⟨n + 1, by omega⟩,
       ⟨n, by omega⟩}
    refine ⟨s, ?_, ?_⟩
    · simpa only [s, Finset.coe_insert,
        Finset.coe_singleton] using
        canonical_square_is_dual_face n hn
    · simpa only [s] using
        canonical_square_card_four n hn
  · intro s hs
    exact dual_face_card_le_four n hn s hs

/-- Every four-vertex dual face is maximal. -/
theorem dual_four_face_maximal
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n))
    (hs : IsDualFace n (s : Set (Vertex n)))
    (hcard : s.card = 4) :
    IsDualFace n (s : Set (Vertex n)) ∧
    (∀ t : Finset (Vertex n),
      s ⊆ t →
      IsDualFace n (t : Set (Vertex n)) →
      t = s) := by
  constructor
  · exact hs
  · intro t hst ht
    have hle : t.card ≤ s.card := by
      rw [hcard]
      exact dual_face_card_le_four n hn t ht
    exact (Finset.eq_of_subset_of_card_le hst hle).symm

end MobiusTopology
