import MobiusTopology.DualComplex

/-!
# Four-vertex dual faces and square-cycle classification

Original declarations and proofs from `FourFaces.lean`.
-/

namespace MobiusTopology

/-- Every vertex of a dual triangle has a neighbor in it. -/
theorem dual_triple_edge_condition
    (n : ℕ) (a b c : Vertex n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hface : IsDualFace n ({a, b, c} : Set (Vertex n))) :
    (Adjacent n a b ∨ Adjacent n a c) ∧
    (Adjacent n a b ∨ Adjacent n b c) ∧
    (Adjacent n a c ∨ Adjacent n b c) := by
  have h := (triple_is_dual_face_iff n a b c hab hbc hac).mp hface
  unfold IsDisconnectedTriple at h
  tauto

/-- Every triple inside a four-vertex dual face is a face. -/
theorem dual_four_contains_triple
    (n : ℕ) (a b c d : Vertex n)
    (hface : IsDualFace n
      ({a, b, c, d} : Set (Vertex n))) :
    IsDualFace n ({a, b, c} : Set (Vertex n)) := by
  apply dualFace_downward_closed n
    ({a, b, c, d} : Set (Vertex n))
    ({a, b, c} : Set (Vertex n))
  · intro x hx
    simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢
    tauto
  · exact hface

/-- A vertex in a four-vertex dual face
    must be adjacent to at least two other vertices. -/
theorem dual_four_vertex_condition
    (n : ℕ) (a b c d : Vertex n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hface : IsDualFace n
      ({a, b, c, d} : Set (Vertex n))) :
    (Adjacent n a b ∨ Adjacent n a c) ∧
    (Adjacent n a b ∨ Adjacent n b c) ∧
    (Adjacent n a c ∨ Adjacent n b c) := by
  have htriple :
      IsDualFace n ({a, b, c} : Set (Vertex n)) :=
    dual_four_contains_triple n a b c d hface
  exact dual_triple_edge_condition n a b c
    hab hbc hac htriple

/-- All four triples of a dual four-face are dual faces. -/
theorem dual_four_all_triples
    (n : ℕ) (a b c d : Vertex n)
    (hface : IsDualFace n
      ({a, b, c, d} : Set (Vertex n))) :
    IsDualFace n ({a, b, c} : Set (Vertex n)) ∧
    IsDualFace n ({a, b, d} : Set (Vertex n)) ∧
    IsDualFace n ({a, c, d} : Set (Vertex n)) ∧
    IsDualFace n ({b, c, d} : Set (Vertex n)) := by
  have hsub :
      ∀ x y z : Vertex n,
        ({x, y, z} : Set (Vertex n)) ⊆
        ({a, b, c, d} : Set (Vertex n)) →
        IsDualFace n ({x, y, z} : Set (Vertex n)) := by
    intro x y z h
    exact dualFace_downward_closed n _ _ h hface
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply hsub
    intro x hx
    simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢
    tauto


/-- A four-cycle in the Mobius ladder M8. -/
example :
    Adjacent 4 (0 : Vertex 4) (1 : Vertex 4) ∧
    Adjacent 4 (1 : Vertex 4) (5 : Vertex 4) ∧
    Adjacent 4 (5 : Vertex 4) (4 : Vertex 4) ∧
    Adjacent 4 (4 : Vertex 4) (0 : Vertex 4) := by
  unfold Adjacent
  decide

/-- The four-cycle {0,1,4,5} is a face of D₄. -/
theorem square_is_dual_face_M8 :
    IsDualFace 4
      ({(0 : Vertex 4), 1, 4, 5} : Set (Vertex 4)) := by
  apply (dualFace_iff_no_disconnected_triple 4 _).mpr
  intro a b c htrip habc
  obtain ⟨ha, hb, hc⟩ := habc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    simp_all [IsDisconnectedTriple, Adjacent]

/-- Four-cycle edges in every Möbius ladder M_{2n}, n ≥ 4. -/
theorem four_cycle_edges_general
    (n : ℕ) (hn : n ≥ 4) :
    ∃ a b c d : Vertex n,
      Adjacent n a b ∧
      Adjacent n b c ∧
      Adjacent n c d ∧
      Adjacent n d a := by
  refine ⟨⟨0, by omega⟩,
          ⟨1, by omega⟩,
          ⟨n + 1, by omega⟩,
          ⟨n, by omega⟩, ?_⟩
  dsimp [Adjacent]
  omega

/-- Four distinct vertices forming a cycle give a dual face. -/
theorem four_cycle_is_dual_face
    (n : ℕ) (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eab : Adjacent n a b)
    (ebc : Adjacent n b c)
    (ecd : Adjacent n c d)
    (eda : Adjacent n d a) :
    IsDualFace n ({a, b, c, d} : Set (Vertex n)) := by
  apply (dualFace_iff_no_disconnected_triple n _).mpr
  intro x y z htrip hxyz
  obtain ⟨hx, hy, hz⟩ := hxyz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  have eba : Adjacent n b a := adjacent_symmetric n a b eab
  have ecb : Adjacent n c b := adjacent_symmetric n b c ebc
  have edc : Adjacent n d c := adjacent_symmetric n c d ecd
  have ead : Adjacent n a d := adjacent_symmetric n d a eda
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;>
    simp_all [IsDisconnectedTriple]


/-- The canonical four-cycle is a dual face for n >= 4. -/
theorem canonical_square_is_dual_face
    (n : ℕ) (hn : n ≥ 4) :
    IsDualFace n
      ({(⟨0, by omega⟩ : Vertex n),
        (⟨1, by omega⟩ : Vertex n),
        (⟨n + 1, by omega⟩ : Vertex n),
        (⟨n, by omega⟩ : Vertex n)}
        : Set (Vertex n)) := by
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨n + 1, by omega⟩
  let d : Vertex n := ⟨n, by omega⟩
  change IsDualFace n ({a, b, c, d} : Set (Vertex n))
  have hdiff :
      ∀ u v : Vertex n, u.val ≠ v.val → u ≠ v := by
    intro u v huv heq
    exact huv (congrArg Fin.val heq)
  have hab : a ≠ b := hdiff a b (by dsimp [a, b]; omega)
  have hac : a ≠ c := hdiff a c (by dsimp [a, c]; omega)
  have had : a ≠ d := hdiff a d (by dsimp [a, d]; omega)
  have hbc : b ≠ c := hdiff b c (by dsimp [b, c]; omega)
  have hbd : b ≠ d := hdiff b d (by dsimp [b, d]; omega)
  have hcd : c ≠ d := hdiff c d (by dsimp [c, d]; omega)
  have eab : Adjacent n a b := by
    dsimp [Adjacent, a, b]
    omega
  have ebc : Adjacent n b c := by
    dsimp [Adjacent, b, c]
    omega
  have ecd : Adjacent n c d := by
    dsimp [Adjacent, c, d]
    omega
  have eda : Adjacent n d a := by
    dsimp [Adjacent, d, a]
    omega
  exact four_cycle_is_dual_face n a b c d
    hab hac had hbc hbd hcd
    eab ebc ecd eda

/-- The canonical four-cycle has no diagonals. -/
theorem canonical_square_no_diagonals
    (n : ℕ) (hn : n ≥ 4) :
    ¬ Adjacent n
      (⟨0, by omega⟩ : Vertex n)
      (⟨n + 1, by omega⟩ : Vertex n) ∧
    ¬ Adjacent n
      (⟨1, by omega⟩ : Vertex n)
      (⟨n, by omega⟩ : Vertex n) := by
  constructor
  · intro h
    dsimp [Adjacent] at h
    omega
  · intro h
    dsimp [Adjacent] at h
    omega

/-- Mobius ladders M_{2n} are triangle-free for n >= 4. -/
theorem mobius_triangle_free
    (n : ℕ) (hn : n ≥ 4)
    (a b c : Vertex n) :
    ¬ (Adjacent n a b ∧
       Adjacent n b c ∧
       Adjacent n c a) := by
  intro h
  obtain ⟨hab, hbc, hca⟩ := h
  unfold Adjacent at hab hbc hca
  omega

/-- Opposite edges in a four-vertex dual face. -/
theorem dual_four_edge_opposite
    (n : ℕ) (hn : n ≥ 4)
    (a b c d : Vertex n)
    (_hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hface : IsDualFace n
      ({a, b, c, d} : Set (Vertex n)))
    (eab : Adjacent n a b) :
    Adjacent n c d := by
  by_contra hncd
  have hf := dual_four_all_triples n a b c d hface
  have h_acd := hf.2.2.1
  have h_bcd := hf.2.2.2
  have hc1 :=
    dual_triple_edge_condition n a c d
      hac hcd had h_acd
  have hc2 :=
    dual_triple_edge_condition n b c d
      hbc hcd hbd h_bcd
  have eac : Adjacent n a c :=
    hc1.2.1.resolve_right hncd
  have ebc : Adjacent n b c :=
    hc2.2.1.resolve_right hncd
  have eca : Adjacent n c a :=
    adjacent_symmetric n a c eac
  exact mobius_triangle_free n hn a b c
    ⟨eab, ebc, eca⟩

/-- The remaining edges form one of two four-cycle patterns. -/
theorem dual_four_edge_forces_cycle
    (n : ℕ) (hn : n ≥ 4)
    (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hface : IsDualFace n
      ({a, b, c, d} : Set (Vertex n)))
    (eab : Adjacent n a b) :
    (Adjacent n a c ∧ Adjacent n b d) ∨
    (Adjacent n a d ∧ Adjacent n b c) := by
  have ht := dual_four_all_triples n a b c d hface
  have ec : Adjacent n a c ∨ Adjacent n b c :=
    (dual_triple_edge_condition n a b c
      hab hbc hac ht.1).2.2
  have ed : Adjacent n a d ∨ Adjacent n b d :=
    (dual_triple_edge_condition n a b d
      hab hbd had ht.2.1).2.2
  have ecd : Adjacent n c d :=
    dual_four_edge_opposite n hn a b c d
      hab hac had hbc hbd hcd hface eab
  rcases ec with eac | ebc
  · rcases ed with ead | ebd
    · exact False.elim
        ((mobius_triangle_free n hn a c d)
          ⟨eac, ecd, adjacent_symmetric n a d ead⟩)
    · exact Or.inl ⟨eac, ebd⟩
  · rcases ed with ead | ebd
    · exact Or.inr ⟨ead, ebc⟩
    · exact False.elim
        ((mobius_triangle_free n hn b c d)
          ⟨ebc, ecd, adjacent_symmetric n b d ebd⟩)


/-- Every four-vertex dual face induces a four-cycle. -/
theorem dual_four_face_cycle_classification
    (n : ℕ) (hn : n ≥ 4)
    (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hface : IsDualFace n
      ({a, b, c, d} : Set (Vertex n))) :
    (Adjacent n a b ∧ Adjacent n b c ∧
     Adjacent n c d ∧ Adjacent n a d) ∨
    (Adjacent n a b ∧ Adjacent n b d ∧
     Adjacent n c d ∧ Adjacent n a c) ∨
    (Adjacent n a c ∧ Adjacent n b c ∧
     Adjacent n b d ∧ Adjacent n a d) := by
  have ht := dual_four_all_triples n a b c d hface
  have h₁ := dual_triple_edge_condition n a b c
    hab hbc hac ht.1
  have h₂ := dual_triple_edge_condition n a b d
    hab hbd had ht.2.1
  by_cases eab : Adjacent n a b
  · have ecd : Adjacent n c d :=
      dual_four_edge_opposite n hn a b c d
        hab hac had hbc hbd hcd hface eab
    rcases dual_four_edge_forces_cycle n hn a b c d
        hab hac had hbc hbd hcd hface eab with
        ⟨eac, ebd⟩ | ⟨ead, ebc⟩
    · exact Or.inr (Or.inl
        ⟨eab, ebd, ecd, eac⟩)
    · exact Or.inl
        ⟨eab, ebc, ecd, ead⟩
  · have eac : Adjacent n a c :=
      h₁.1.resolve_left eab
    have ebc : Adjacent n b c :=
      h₁.2.1.resolve_left eab
    have ead : Adjacent n a d :=
      h₂.1.resolve_left eab
    have ebd : Adjacent n b d :=
      h₂.2.1.resolve_left eab
    exact Or.inr (Or.inr
      ⟨eac, ebc, ebd, ead⟩)


/-- Complete characterization of four-vertex dual faces. -/
theorem dual_four_face_iff_cycle_pattern
    (n : ℕ) (hn : n ≥ 4)
    (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    IsDualFace n ({a, b, c, d} : Set (Vertex n)) ↔
    ((Adjacent n a b ∧ Adjacent n b c ∧
      Adjacent n c d ∧ Adjacent n a d) ∨
     (Adjacent n a b ∧ Adjacent n b d ∧
      Adjacent n c d ∧ Adjacent n a c) ∨
     (Adjacent n a c ∧ Adjacent n b c ∧
      Adjacent n b d ∧ Adjacent n a d)) := by
  constructor
  · exact dual_four_face_cycle_classification n hn
      a b c d hab hac had hbc hbd hcd
  · intro h
    rcases h with h₁ | h₂ | h₃
    · rcases h₁ with ⟨eab, ebc, ecd, ead⟩
      exact four_cycle_is_dual_face n a b c d
        hab hac had hbc hbd hcd
        eab ebc ecd
        (adjacent_symmetric n a d ead)
    · rcases h₂ with ⟨eab, ebd, ecd, eac⟩
      have hcycle :
          IsDualFace n ({a, b, d, c} : Set (Vertex n)) :=
        four_cycle_is_dual_face n a b d c
          hab had hac hbd hbc hcd.symm
          eab ebd
          (adjacent_symmetric n c d ecd)
          (adjacent_symmetric n a c eac)
      have hset :
          ({a, b, d, c} : Set (Vertex n)) =
          ({a, b, c, d} : Set (Vertex n)) := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [← hset]
      exact hcycle
    · rcases h₃ with ⟨eac, ebc, ebd, ead⟩
      have hcycle :
          IsDualFace n ({a, c, b, d} : Set (Vertex n)) :=
        four_cycle_is_dual_face n a c b d
          hac hab had hbc.symm hcd hbd
          eac
          (adjacent_symmetric n b c ebc)
          ebd
          (adjacent_symmetric n a d ead)
      have hset :
          ({a, c, b, d} : Set (Vertex n)) =
          ({a, b, c, d} : Set (Vertex n)) := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [← hset]
      exact hcycle

end MobiusTopology
