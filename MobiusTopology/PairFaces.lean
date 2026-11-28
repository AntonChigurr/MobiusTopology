import MobiusTopology.GeneralFaces
namespace MobiusTopology

/-- A nonadjacent pair with no common neighbor
    is a maximal dual face. -/
theorem separated_pair_maximal
    (n : ℕ) (a b : Vertex n)
    (hab : a ≠ b)
    (hnab : ¬ Adjacent n a b)
    (hcommon : ∀ x : Vertex n,
      ¬ (Adjacent n a x ∧ Adjacent n b x)) :
    IsDualFace n ({a, b} : Set (Vertex n)) ∧
    (∀ t : Set (Vertex n),
      IsDualFace n t →
      ({a, b} : Set (Vertex n)) ⊆ t →
      t = ({a, b} : Set (Vertex n))) := by
  constructor
  · apply (dualFace_iff_no_disconnected_triple n _).mpr
    intro x y z htrip hxyz
    obtain ⟨hx, hy, hz⟩ := hxyz
    simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy hz
    rcases hx with rfl | rfl <;>
      rcases hy with rfl | rfl <;>
      rcases hz with rfl | rfl <;>
      simp_all [IsDisconnectedTriple]
  · intro t ht hsub
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hnot
      have hxa : x ≠ a := by
        intro h
        apply hnot
        simp [h]
      have hxb : x ≠ b := by
        intro h
        apply hnot
        simp [h]
      have hsub3 :
          ({a, b, x} : Set (Vertex n)) ⊆ t := by
        intro y hy
        simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · exact hsub (by simp)
        · exact hsub (by simp)
        · exact hx
      have hf3 :
          IsDualFace n
            ({a, b, x} : Set (Vertex n)) :=
        dualFace_downward_closed n t _ hsub3 ht
      have hcond :=
        dual_triple_edge_condition n a b x
          hab (Ne.symm hxb) (Ne.symm hxa) hf3
      have hax : Adjacent n a x :=
        hcond.1.resolve_left hnab
      have hbx : Adjacent n b x :=
        hcond.2.1.resolve_left hnab
      exact hcommon x ⟨hax, hbx⟩
    · exact hsub

/-- Any path of length two is a dual face. -/
theorem two_edge_path_is_dual_face
    (n : ℕ) (a b c : Vertex n)
    (eab : Adjacent n a b)
    (ebc : Adjacent n b c) :
    IsDualFace n
      ({a, b, c} : Set (Vertex n)) := by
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

/-- A common neighbor prevents a pair from being maximal. -/
theorem common_neighbor_prevents_pair_maximal
    (n : ℕ) (a b x : Vertex n)
    (hxa : x ≠ a) (hxb : x ≠ b)
    (eax : Adjacent n a x)
    (ebx : Adjacent n b x) :
    ¬ (∀ t : Set (Vertex n),
      IsDualFace n t →
      ({a, b} : Set (Vertex n)) ⊆ t →
      t = ({a, b} : Set (Vertex n))) := by
  intro hmax
  have exb : Adjacent n x b :=
    adjacent_symmetric n b x ebx
  have hface :
      IsDualFace n ({a, x, b} : Set (Vertex n)) :=
    two_edge_path_is_dual_face n a x b eax exb
  have hsub :
      ({a, b} : Set (Vertex n)) ⊆
      ({a, x, b} : Set (Vertex n)) := by
    intro y hy
    simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy ⊢
    tauto
  have heq :=
    hmax ({a, x, b} : Set (Vertex n)) hface hsub
  have hxpair :
      x ∈ ({a, b} : Set (Vertex n)) := by
    rw [← heq]
    simp
  simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff] at hxpair
  rcases hxpair with h | h
  · exact hxa h
  · exact hxb h

/-- A maximal pair has no common neighbor. -/
theorem maximal_pair_no_common_neighbor
    (n : ℕ) (a b : Vertex n)
    (hmax :
      ∀ t : Set (Vertex n),
        IsDualFace n t →
        ({a, b} : Set (Vertex n)) ⊆ t →
        t = ({a, b} : Set (Vertex n))) :
    ∀ x : Vertex n,
      ¬ (Adjacent n a x ∧ Adjacent n b x) := by
  intro x hx
  have hxa : x ≠ a := by
    intro h
    have haa : Adjacent n a a := by
      simpa [h] using hx.1
    unfold Adjacent at haa
    omega
  have hxb : x ≠ b := by
    intro h
    have hbb : Adjacent n b b := by
      simpa [h] using hx.2
    unfold Adjacent at hbb
    omega
  exact
    (common_neighbor_prevents_pair_maximal
      n a b x hxa hxb hx.1 hx.2) hmax

/-- An adjacent pair with an additional neighbor
    cannot be a maximal dual face. -/
theorem adjacent_pair_not_maximal_of_neighbor
    (n : ℕ) (a b x : Vertex n)
    (eab : Adjacent n a b)
    (ebx : Adjacent n b x)
    (hxa : x ≠ a)
    (hxb : x ≠ b) :
    ¬ (∀ t : Set (Vertex n),
      IsDualFace n t →
      ({a, b} : Set (Vertex n)) ⊆ t →
      t = ({a, b} : Set (Vertex n))) := by
  intro hmax
  have hface :
      IsDualFace n
        ({a, b, x} : Set (Vertex n)) :=
    two_edge_path_is_dual_face n a b x eab ebx
  have hsub :
      ({a, b} : Set (Vertex n)) ⊆
      ({a, b, x} : Set (Vertex n)) := by
    intro y hy
    simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy ⊢
    tauto
  have heq :=
    hmax ({a, b, x} : Set (Vertex n)) hface hsub
  have hxpair :
      x ∈ ({a, b} : Set (Vertex n)) := by
    rw [← heq]
    simp
  simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff] at hxpair
  rcases hxpair with h | h
  · exact hxa h
  · exact hxb h

/-- Every vertex has a neighbor avoiding any given vertex. -/
theorem mobius_neighbor_avoiding
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n) :
    ∃ x : Vertex n,
      Adjacent n b x ∧ x ≠ a ∧ x ≠ b := by
  let p : Vertex n :=
    ⟨if b.val = 0 then 2 * n - 1 else b.val - 1,
      by split_ifs <;> omega⟩
  let q : Vertex n :=
    ⟨if b.val + 1 < 2 * n then b.val + 1 else 0,
      by split_ifs <;> omega⟩
  have hp : Adjacent n b p := by
    dsimp [Adjacent, p]
    split_ifs <;> omega
  have hq : Adjacent n b q := by
    dsimp [Adjacent, q]
    split_ifs <;> omega
  have hpb : p ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [p] at hv
    split_ifs at hv <;> omega
  have hqb : q ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [q] at hv
    split_ifs at hv <;> omega
  have hpq : p ≠ q := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [p, q] at hv
    split_ifs at hv <;> omega
  by_cases h : a = p
  · refine ⟨q, hq, ?_, hqb⟩
    intro hqa
    exact hpq (h.symm.trans hqa.symm)
  · refine ⟨p, hp, ?_, hpb⟩
    intro hpa
    exact h hpa.symm

/-- No adjacent pair is a maximal dual face
    in a Mobius ladder with n >= 4. -/
theorem adjacent_pair_not_maximal
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (eab : Adjacent n a b) :
    ¬ (∀ t : Set (Vertex n),
      IsDualFace n t →
      ({a, b} : Set (Vertex n)) ⊆ t →
      t = ({a, b} : Set (Vertex n))) := by
  obtain ⟨x, ebx, hxa, hxb⟩ :=
    mobius_neighbor_avoiding n hn a b
  exact adjacent_pair_not_maximal_of_neighbor
    n a b x eab ebx hxa hxb

/-- Complete classification of maximal two-vertex dual faces. -/
theorem maximal_pair_iff_separated
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n) (hab : a ≠ b) :
    (IsDualFace n ({a, b} : Set (Vertex n)) ∧
      ∀ t : Set (Vertex n),
        IsDualFace n t →
        ({a, b} : Set (Vertex n)) ⊆ t →
        t = ({a, b} : Set (Vertex n))) ↔
    (¬ Adjacent n a b ∧
      ∀ x : Vertex n,
        ¬ (Adjacent n a x ∧ Adjacent n b x)) := by
  constructor
  · intro hmax
    constructor
    · intro eab
      exact (adjacent_pair_not_maximal
        n hn a b eab) hmax.2
    · exact maximal_pair_no_common_neighbor
        n a b hmax.2
  · intro hsep
    exact separated_pair_maximal
      n a b hab hsep.1 hsep.2


end MobiusTopology
