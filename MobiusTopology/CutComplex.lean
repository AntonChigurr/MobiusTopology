import MobiusTopology.Graph
namespace MobiusTopology

/-- Three distinct vertices inducing a disconnected graph. -/
def IsDisconnectedTriple (n : ℕ)
    (a b c : Vertex n) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
  ((¬ Adjacent n a b ∧ ¬ Adjacent n a c) ∨
   (¬ Adjacent n a b ∧ ¬ Adjacent n b c) ∨
   (¬ Adjacent n a c ∧ ¬ Adjacent n b c))

#check IsDisconnectedTriple


/-- A face of the 3-cut complex of a Mobius ladder. -/
def IsCutFace (n : ℕ)
    (s : Set (Vertex n)) : Prop :=
  ∃ a b c : Vertex n,
    IsDisconnectedTriple n a b c ∧
    ∀ v ∈ s, v ≠ a ∧ v ≠ b ∧ v ≠ c

#check IsCutFace


/-- Every subset of a cut-complex face is also a face. -/
theorem cutFace_downward_closed
    (n : ℕ) (s t : Set (Vertex n))
    (hst : t ⊆ s)
    (hs : IsCutFace n s) :
    IsCutFace n t := by
  obtain ⟨a, b, c, htrip, hdisj⟩ := hs
  refine ⟨a, b, c, htrip, ?_⟩
  intro v hv
  exact hdisj v (hst hv)





/-- A disconnected triple exists for n >= 4. -/
theorem disconnected_triple_exists (n : ℕ) (hn : n ≥ 4) :
    ∃ a b c : Vertex n, IsDisconnectedTriple n a b c := by
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨3, by omega⟩
  refine ⟨a, b, c, ?_⟩
  unfold IsDisconnectedTriple
  refine ⟨?_, ?_, ?_, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
  · simp [a, b]
  · simp [b, c]
  · simp [a, c]
  · intro h
    unfold Adjacent at h
    rcases h with ⟨_, h⟩
    dsimp [a, c] at h
    rcases h with h | h | h | h | h | h <;> omega
  · intro h
    unfold Adjacent at h
    rcases h with ⟨_, h⟩
    dsimp [b, c] at h
    rcases h with h | h | h | h | h | h <;> omega



/-- The empty set is a face of the 3-cut complex. -/
theorem empty_is_cut_face (n : ℕ) (hn : n ≥ 4) :
    IsCutFace n (∅ : Set (Vertex n)) := by
  obtain ⟨a, b, c, h⟩ := disconnected_triple_exists n hn
  refine ⟨a, b, c, h, ?_⟩
  intro v hv
  simp at hv


/-- A simplicial complex represented by its faces. -/
structure CutComplex (n : ℕ) where
  IsFace : Set (Vertex n) → Prop
  empty_face : IsFace ∅
  downward_closed :
    ∀ s t : Set (Vertex n),
      t ⊆ s → IsFace s → IsFace t

/-- The 3-cut complex of the Möbius ladder. -/
def mobiusCutComplex (n : ℕ) (hn : n ≥ 4) :
    CutComplex n where
  IsFace := IsCutFace n
  empty_face := empty_is_cut_face n hn
  downward_closed := by
    intro s t hst hs
    exact cutFace_downward_closed n s t hst hs

#check mobiusCutComplex


/-- A face omits at least three vertices. -/
theorem cutFace_card_bound
    (n : ℕ) (s : Finset (Vertex n))
    (hs : IsCutFace n (s : Set (Vertex n))) :
    s.card ≤ 2 * n - 3 := by
  obtain ⟨a, b, c, htrip, hdisj⟩ := hs
  obtain ⟨hab, hbc, hac, _⟩ := htrip
  have ha : a ∉ s := by
    intro h
    exact (hdisj a h).1 rfl
  have hb : b ∉ s := by
    intro h
    exact (hdisj b h).2.1 rfl
  have hc : c ∉ s := by
    intro h
    exact (hdisj c h).2.2 rfl
  have hcard : s.card + 3 ≤ Fintype.card (Vertex n) := by
    have hsub : s ∪ {a, b, c} ⊆ Finset.univ := by
      intro x hx
      simp
    have hdis : Disjoint s ({a, b, c} : Finset (Vertex n)) := by
      simp only [Finset.disjoint_left]
      intro x hx hxabc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxabc
      rcases hxabc with rfl | rfl | rfl
      · exact ha hx
      · exact hb hx
      · exact hc hx
    have hthree : ({a, b, c} : Finset (Vertex n)).card = 3 := by
      simp [hab, hbc, hac]
    have hunion := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, hthree] at hunion
    simpa using hunion
  simp only [Vertex, Fintype.card_fin] at hcard
  omega

/-- A facet obtained by removing a disconnected triple. -/
def exampleFacet (n : ℕ) (hn : n ≥ 4) :
    Finset (Vertex n) :=
  Finset.univ \ {
    (⟨0, by omega⟩ : Vertex n),
    (⟨1, by omega⟩ : Vertex n),
    (⟨3, by omega⟩ : Vertex n)
  }

theorem exampleFacet_is_face (n : ℕ) (hn : n ≥ 4) :
    IsCutFace n (exampleFacet n hn : Set (Vertex n)) := by
  obtain ⟨a, b, c, h⟩ := disconnected_triple_exists n hn
  -- The canonical witness is (0,1,3).
  unfold exampleFacet
  unfold IsCutFace
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ?_, ?_⟩
  · unfold IsDisconnectedTriple
    refine ⟨?_, ?_, ?_, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
    · simp
    · simp
    · simp
    · intro hadj
      unfold Adjacent at hadj
      rcases hadj with ⟨_, hadj⟩
      simp only at hadj
      rcases hadj with h | h | h | h | h | h <;> omega
    · intro hadj
      unfold Adjacent at hadj
      rcases hadj with ⟨_, hadj⟩
      simp only at hadj
      rcases hadj with h | h | h | h | h | h <;> omega
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    constructor
    · intro h
      exact hv (Or.inl h)
    constructor
    · intro h
      exact hv (Or.inr (Or.inl h))
    · intro h
      exact hv (Or.inr (Or.inr h))



/-- The canonical facet has exactly 2n - 3 vertices. -/
theorem exampleFacet_card (n : ℕ) (hn : n ≥ 4) :
    (exampleFacet n hn).card = 2 * n - 3 := by
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨3, by omega⟩
  have hab : a ≠ b := by
    intro h
    have heq := congrArg Fin.val h
    dsimp [a, b] at heq
    omega
  have hac : a ≠ c := by
    intro h
    have heq := congrArg Fin.val h
    dsimp [a, c] at heq
    omega
  have hbc : b ≠ c := by
    intro h
    have heq := congrArg Fin.val h
    dsimp [b, c] at heq
    omega
  have hthree :
      ({a, b, c} : Finset (Vertex n)).card = 3 := by
    exact Finset.card_triple_eq_three_iff.mpr
      ⟨hab, hac, hbc⟩
  have htotal : Fintype.card (Vertex n) = 2 * n := by
    simp [Vertex]
  change (Finset.univ \ ({a, b, c} : Finset (Vertex n))).card =
    2 * n - 3
  rw [Finset.card_univ_sdiff, hthree, htotal]


/-- The maximum cardinality of a face is exactly 2n - 3. -/
theorem cutComplex_max_face_card (n : ℕ) (hn : n ≥ 4) :
    (∀ s : Finset (Vertex n),
      IsCutFace n (s : Set (Vertex n)) →
      s.card ≤ 2 * n - 3) ∧
    (∃ s : Finset (Vertex n),
      IsCutFace n (s : Set (Vertex n)) ∧
      s.card = 2 * n - 3) := by
  constructor
  · intro s hs
    exact cutFace_card_bound n s hs
  · exact ⟨exampleFacet n hn,
      exampleFacet_is_face n hn,
      exampleFacet_card n hn⟩


end MobiusTopology
