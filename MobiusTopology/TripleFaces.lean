import MobiusTopology.PairFaces
namespace MobiusTopology

/-- A path extends to a four-face exactly when
    its endpoints have another common neighbor. -/
theorem path_triple_extension_iff
    (n : ℕ) (hn : n ≥ 4)
    (a b c x : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c)
    (hax : a ≠ x) (hbc : b ≠ c)
    (hbx : b ≠ x) (hcx : c ≠ x)
    (eab : Adjacent n a b)
    (ebc : Adjacent n b c) :
    IsDualFace n
      ({a, b, c, x} : Set (Vertex n)) ↔
    (Adjacent n a x ∧ Adjacent n c x) := by
  constructor
  · intro hface
    have hnac : ¬ Adjacent n a c := by
      intro eac
      exact mobius_triangle_free n hn a b c
        ⟨eab, ebc,
          adjacent_symmetric n a c eac⟩
    have hp :=
      (dual_four_face_iff_cycle_pattern
        n hn a b c x
        hab hac hax hbc hbx hcx).mp hface
    rcases hp with
        ⟨_, _, ecx, eax⟩
      | ⟨_, _, _, eac⟩
      | ⟨eac, _, _, _⟩
    · exact ⟨eax, ecx⟩
    · exact (hnac eac).elim
    · exact (hnac eac).elim
  · rintro ⟨eax, ecx⟩
    exact four_cycle_is_dual_face
      n a b c x
      hab hac hax hbc hbx hcx
      eab ebc ecx
      (adjacent_symmetric n a x eax)

/-- A maximal path has no external common neighbor. -/
theorem maximal_path_no_external_common_neighbor
    (n : ℕ) (hn : n ≥ 4)
    (a b c : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c)
    (eab : Adjacent n a b)
    (ebc : Adjacent n b c)
    (hmax :
      ∀ t : Set (Vertex n),
        IsDualFace n t →
        ({a, b, c} : Set (Vertex n)) ⊆ t →
        t = ({a, b, c} : Set (Vertex n))) :
    ∀ x : Vertex n,
      a ≠ x → b ≠ x → c ≠ x →
      ¬ (Adjacent n a x ∧ Adjacent n c x) := by
  intro x hax hbx hcx hedges
  have hface :
      IsDualFace n
        ({a, b, c, x} : Set (Vertex n)) :=
    (path_triple_extension_iff
      n hn a b c x
      hab hac hax hbc hbx hcx
      eab ebc).mpr hedges
  have hsub :
      ({a, b, c} : Set (Vertex n)) ⊆
      ({a, b, c, x} : Set (Vertex n)) := by
    intro y hy
    simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy ⊢
    tauto
  have heq :=
    hmax ({a, b, c, x} : Set (Vertex n))
      hface hsub
  have hx :
      x ∈ ({a, b, c} : Set (Vertex n)) := by
    rw [← heq]
    simp
  simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with h | h | h
  · exact hax h.symm
  · exact hbx h.symm
  · exact hcx h.symm

/-- Complete maximality criterion for a three-vertex path. -/
theorem maximal_path_iff
    (n : ℕ) (hn : n ≥ 4)
    (a b c : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c)
    (eab : Adjacent n a b)
    (ebc : Adjacent n b c) :
    (∀ t : Set (Vertex n),
      IsDualFace n t →
      ({a, b, c} : Set (Vertex n)) ⊆ t →
      t = ({a, b, c} : Set (Vertex n))) ↔
    (∀ x : Vertex n,
      a ≠ x → b ≠ x → c ≠ x →
      ¬ (Adjacent n a x ∧ Adjacent n c x)) := by
  constructor
  · intro hmax
    exact maximal_path_no_external_common_neighbor
      n hn a b c hab hac hbc eab ebc hmax
  · intro hno t ht hsub
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hnot
      have hax : a ≠ x := by
        intro h
        apply hnot
        simp [h]
      have hbx : b ≠ x := by
        intro h
        apply hnot
        simp [h]
      have hcx : c ≠ x := by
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
      have hedges :
          Adjacent n a x ∧ Adjacent n c x :=
        (path_triple_extension_iff
          n hn a b c x
          hab hac hax hbc hbx hcx
          eab ebc).mp hfour
      exact (hno x hax hbx hcx) hedges
    · exact hsub

/-- Every three-vertex dual face contains a two-edge path. -/
theorem dual_three_vertices_have_two_edges
    (n : ℕ) (a b c : Vertex n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hface :
      IsDualFace n ({a, b, c} : Set (Vertex n))) :
    (Adjacent n a b ∧ Adjacent n b c) ∨
    (Adjacent n a b ∧ Adjacent n a c) ∨
    (Adjacent n a c ∧ Adjacent n b c) := by
  have h :=
    dual_triple_edge_condition
      n a b c hab hbc hac hface
  rcases h with ⟨h1, h2, h3⟩
  rcases h1 with eab | eac
  · rcases h3 with eac | ebc
    · exact Or.inr (Or.inl ⟨eab, eac⟩)
    · exact Or.inl ⟨eab, ebc⟩
  · rcases h2 with eab | ebc
    · exact Or.inr (Or.inl ⟨eab, eac⟩)
    · exact Or.inr (Or.inr ⟨eac, ebc⟩)

/-- Every maximal three-vertex face is an
    unextendable two-edge path, in some order. -/
theorem maximal_triple_path_necessary
    (n : ℕ) (hn : n ≥ 4)
    (a b c : Vertex n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hface : IsDualFace n ({a, b, c} : Set (Vertex n)))
    (hmax :
      ∀ t : Set (Vertex n),
        IsDualFace n t →
        ({a, b, c} : Set (Vertex n)) ⊆ t →
        t = ({a, b, c} : Set (Vertex n))) :
    (Adjacent n a b ∧ Adjacent n b c ∧
      ∀ x : Vertex n,
        a ≠ x → b ≠ x → c ≠ x →
        ¬ (Adjacent n a x ∧ Adjacent n c x)) ∨
    (Adjacent n a b ∧ Adjacent n a c ∧
      ∀ x : Vertex n,
        a ≠ x → b ≠ x → c ≠ x →
        ¬ (Adjacent n b x ∧ Adjacent n c x)) ∨
    (Adjacent n a c ∧ Adjacent n b c ∧
      ∀ x : Vertex n,
        a ≠ x → b ≠ x → c ≠ x →
        ¬ (Adjacent n a x ∧ Adjacent n b x)) := by
  have hp :=
    dual_three_vertices_have_two_edges
      n a b c hab hbc hac hface
  rcases hp with ⟨eab, ebc⟩
    | ⟨eab, eac⟩
    | ⟨eac, ebc⟩
  · left
    refine ⟨eab, ebc, ?_⟩
    exact maximal_path_no_external_common_neighbor
      n hn a b c hab hac hbc eab ebc hmax
  · right
    left
    have hperm :
        ({b, a, c} : Set (Vertex n)) =
        ({a, b, c} : Set (Vertex n)) := by
      ext y
      simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    have hmax' :
        ∀ t : Set (Vertex n),
          IsDualFace n t →
          ({b, a, c} : Set (Vertex n)) ⊆ t →
          t = ({b, a, c} : Set (Vertex n)) := by
      intro t ht hsub
      have heq := hmax t ht
        (by simpa only [hperm] using hsub)
      simpa only [hperm] using heq
    have hno :=
      maximal_path_no_external_common_neighbor
        n hn b a c
        (Ne.symm hab) hbc hac
        (adjacent_symmetric n a b eab)
        eac hmax'
    refine ⟨eab, eac, ?_⟩
    intro x hax hbx hcx
    exact hno x hbx hax hcx
  · right
    right
    have hperm :
        ({a, c, b} : Set (Vertex n)) =
        ({a, b, c} : Set (Vertex n)) := by
      ext y
      simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    have hmax' :
        ∀ t : Set (Vertex n),
          IsDualFace n t →
          ({a, c, b} : Set (Vertex n)) ⊆ t →
          t = ({a, c, b} : Set (Vertex n)) := by
      intro t ht hsub
      have heq := hmax t ht
        (by simpa only [hperm] using hsub)
      simpa only [hperm] using heq
    have hno :=
      maximal_path_no_external_common_neighbor
        n hn a c b
        hac hab (Ne.symm hbc)
        eac
        (adjacent_symmetric n b c ebc)
        hmax'
    refine ⟨eac, ebc, ?_⟩
    intro x hax hbx hcx
    exact hno x hax hcx hbx

/-- Every unextendable three-vertex path is maximal,
    independently of the ordering of its vertices. -/
theorem maximal_triple_path_sufficient
    (n : ℕ) (hn : n ≥ 4)
    (a b c : Vertex n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hpath :
      (Adjacent n a b ∧ Adjacent n b c ∧
        ∀ x : Vertex n,
          a ≠ x → b ≠ x → c ≠ x →
          ¬ (Adjacent n a x ∧ Adjacent n c x)) ∨
      (Adjacent n a b ∧ Adjacent n a c ∧
        ∀ x : Vertex n,
          a ≠ x → b ≠ x → c ≠ x →
          ¬ (Adjacent n b x ∧ Adjacent n c x)) ∨
      (Adjacent n a c ∧ Adjacent n b c ∧
        ∀ x : Vertex n,
          a ≠ x → b ≠ x → c ≠ x →
          ¬ (Adjacent n a x ∧ Adjacent n b x))) :
    ∀ t : Set (Vertex n),
      IsDualFace n t →
      ({a, b, c} : Set (Vertex n)) ⊆ t →
      t = ({a, b, c} : Set (Vertex n)) := by
  rcases hpath with
      ⟨eab, ebc, hno⟩
    | ⟨eab, eac, hno⟩
    | ⟨eac, ebc, hno⟩
  · exact (maximal_path_iff
      n hn a b c hab hac hbc eab ebc).mpr hno
  · have hperm :
        ({b, a, c} : Set (Vertex n)) =
        ({a, b, c} : Set (Vertex n)) := by
      ext y
      simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    have hmax' :
        ∀ t : Set (Vertex n),
          IsDualFace n t →
          ({b, a, c} : Set (Vertex n)) ⊆ t →
          t = ({b, a, c} : Set (Vertex n)) := by
      apply (maximal_path_iff
        n hn b a c
        (Ne.symm hab) hbc hac
        (adjacent_symmetric n a b eab)
        eac).mpr
      intro x hbx hax hcx
      exact hno x hax hbx hcx
    intro t ht hsub
    have hsub' :
        ({b, a, c} : Set (Vertex n)) ⊆ t := by
      rw [hperm]
      exact hsub
    have heq := hmax' t ht hsub'
    simpa only [hperm] using heq
  · have hperm :
        ({a, c, b} : Set (Vertex n)) =
        ({a, b, c} : Set (Vertex n)) := by
      ext y
      simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    have hmax' :
        ∀ t : Set (Vertex n),
          IsDualFace n t →
          ({a, c, b} : Set (Vertex n)) ⊆ t →
          t = ({a, c, b} : Set (Vertex n)) := by
      apply (maximal_path_iff
        n hn a c b
        hac hab (Ne.symm hbc)
        eac
        (adjacent_symmetric n b c ebc)).mpr
      intro x hax hcx hbx
      exact hno x hax hbx hcx
    intro t ht hsub
    have hsub' :
        ({a, c, b} : Set (Vertex n)) ⊆ t := by
      rw [hperm]
      exact hsub
    have heq := hmax' t ht hsub'
    simpa only [hperm] using heq

/-- Complete classification of maximal three-vertex faces. -/
theorem maximal_triple_iff_path
    (n : ℕ) (hn : n ≥ 4)
    (a b c : Vertex n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hface : IsDualFace n ({a, b, c} : Set (Vertex n))) :
    (∀ t : Set (Vertex n),
      IsDualFace n t →
      ({a, b, c} : Set (Vertex n)) ⊆ t →
      t = ({a, b, c} : Set (Vertex n))) ↔
    ((Adjacent n a b ∧ Adjacent n b c ∧
      ∀ x : Vertex n,
        a ≠ x → b ≠ x → c ≠ x →
        ¬ (Adjacent n a x ∧ Adjacent n c x)) ∨
     (Adjacent n a b ∧ Adjacent n a c ∧
      ∀ x : Vertex n,
        a ≠ x → b ≠ x → c ≠ x →
        ¬ (Adjacent n b x ∧ Adjacent n c x)) ∨
     (Adjacent n a c ∧ Adjacent n b c ∧
      ∀ x : Vertex n,
        a ≠ x → b ≠ x → c ≠ x →
        ¬ (Adjacent n a x ∧ Adjacent n b x))) := by
  constructor
  · intro hmax
    exact maximal_triple_path_necessary
      n hn a b c hab hbc hac hface hmax
  · intro hpath
    exact maximal_triple_path_sufficient
      n hn a b c hab hbc hac hpath


end MobiusTopology
