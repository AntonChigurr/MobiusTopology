import MobiusTopology.RotatedPathCollapses

/-!
# Indexed path collapse pairs, finite prefixes, and removal chain

Extracted from `SecondStageCollapses.lean` lines 772-1498.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- Rotating a small vertex k by i gives
    the vertex with index i + k. -/
theorem rotated_small_vertex_val
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (k : ℕ)
    (hk : k ≤ 2) :
    (squareRotation n hn i
      (⟨k, by omega⟩ : Vertex n)).val =
        i.val + k := by
  have hbase :
      (⟨k, by omega⟩ : Vertex n) =
        squareIndexVertex n hn k := by
    apply Fin.ext
    change k = k % (2 * n)
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [hbase, squareRotation_index_vertex n hn i k]
  change (i.val + k) % (2 * n) = i.val + k
  exact Nat.mod_eq_of_lt (by omega)

/-- Rotated path triangles indexed by Fin n
    are pairwise distinct. -/
theorem rotated_path_triangles_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (fun i : Fin n =>
        ({squareRotation n hn i
            (⟨0, by omega⟩ : Vertex n),
          squareRotation n hn i
            (⟨1, by omega⟩ : Vertex n),
          squareRotation n hn i
            (⟨2, by omega⟩ : Vertex n)}
          : Finset (Vertex n))) := by
  classical
  let T : Fin n → Finset (Vertex n) :=
    fun i =>
      {squareRotation n hn i
         (⟨0, by omega⟩ : Vertex n),
       squareRotation n hn i
         (⟨1, by omega⟩ : Vertex n),
       squareRotation n hn i
         (⟨2, by omega⟩ : Vertex n)}
  change Function.Injective T
  intro i j hij
  have hi :
      squareRotation n hn i
        (⟨0, by omega⟩ : Vertex n) ∈ T j := by
    rw [← hij]
    simp [T]
  have hj :
      squareRotation n hn j
        (⟨0, by omega⟩ : Vertex n) ∈ T i := by
    rw [hij]
    simp [T]
  simp only [T, Finset.mem_insert,
    Finset.mem_singleton] at hi hj
  have h0 (k : Fin n) :
      (squareRotation n hn k
        (⟨0, by omega⟩ : Vertex n)).val =
          k.val := by
    simpa using
      rotated_small_vertex_val n hn k 0 (by omega)
  have h1 (k : Fin n) :
      (squareRotation n hn k
        (⟨1, by omega⟩ : Vertex n)).val =
          k.val + 1 :=
    rotated_small_vertex_val n hn k 1 (by omega)
  have h2 (k : Fin n) :
      (squareRotation n hn k
        (⟨2, by omega⟩ : Vertex n)).val =
          k.val + 2 :=
    rotated_small_vertex_val n hn k 2 (by omega)
  have hji : j.val ≤ i.val := by
    rcases hi with h | h | h
    all_goals
      have hv := congrArg Fin.val h
      simp only [h0, h1, h2] at hv
      omega
  have hij' : i.val ≤ j.val := by
    rcases hj with h | h | h
    all_goals
      have hv := congrArg Fin.val h
      simp only [h0, h1, h2] at hv
      omega
  exact Fin.ext (Nat.le_antisymm hij' hji)

/-- The selected free edge of a rotated path. -/
noncomputable def secondStagePathEdge
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    Finset (Vertex n) :=
  {squareRotation n hn i
      (⟨0, by omega⟩ : Vertex n),
   squareRotation n hn i
      (⟨2, by omega⟩ : Vertex n)}

/-- The corresponding rotated path triangle. -/
noncomputable def secondStagePathTriangle
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    Finset (Vertex n) :=
  {squareRotation n hn i
      (⟨0, by omega⟩ : Vertex n),
   squareRotation n hn i
      (⟨2, by omega⟩ : Vertex n),
   squareRotation n hn i
      (⟨1, by omega⟩ : Vertex n)}

private theorem secondStagePathTriangle_reorder
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    secondStagePathTriangle n hn i =
      {squareRotation n hn i
         (⟨0, by omega⟩ : Vertex n),
       squareRotation n hn i
         (⟨1, by omega⟩ : Vertex n),
       squareRotation n hn i
         (⟨2, by omega⟩ : Vertex n)} := by
  classical
  unfold secondStagePathTriangle
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Different rotated path pairs remain
    compatible after one elementary collapse. -/
theorem rotated_path_pairs_compatible
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n) (hij : i ≠ j) :
    IsElementaryCollapsePair n
      (collapsedComplex n
        (stageComplex n hn n)
        (secondStagePathEdge n hn j)
        (secondStagePathTriangle n hn j)
        (rotated_path_elementary_collapse_pair n hn j))
      (secondStagePathEdge n hn i)
      (secondStagePathTriangle n hn i) := by
  classical
  have hecard (k : Fin n) :
      (secondStagePathEdge n hn k).card = 2 := by
    have hne :
        squareRotation n hn k
          (⟨0, by omega⟩ : Vertex n) ≠
        squareRotation n hn k
          (⟨2, by omega⟩ : Vertex n) := by
      intro h
      have hb := (squareRotation n hn k).injective h
      have hv : (0 : ℕ) = 2 := by
        simpa using congrArg Fin.val hb
      omega
    simp [secondStagePathEdge, hne]
  have htcard (k : Fin n) :
      (secondStagePathTriangle n hn k).card = 3 := by
    rw [secondStagePathTriangle_reorder n hn k]
    exact
      ((mem_survivingTriangles_iff n hn _).mp
        (rotated_path_triangle_survives n hn k)).1
  have hdistinct :
      secondStagePathTriangle n hn i ≠
        secondStagePathTriangle n hn j := by
    intro h
    rw [secondStagePathTriangle_reorder n hn i,
        secondStagePathTriangle_reorder n hn j] at h
    exact hij
      ((rotated_path_triangles_injective n hn) h)
  exact edge_triangle_pairs_compatible
    n (stageComplex n hn n)
    (secondStagePathEdge n hn i)
    (secondStagePathTriangle n hn i)
    (secondStagePathEdge n hn j)
    (secondStagePathTriangle n hn j)
    (rotated_path_elementary_collapse_pair n hn i)
    (rotated_path_elementary_collapse_pair n hn j)
    (hecard i) (htcard i)
    (hecard j) (htcard j)
    hdistinct

/-- The complex obtained by removing
    all indexed path collapse pairs in S. -/
noncomputable def secondStageAfter
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) : CutComplex n := by
  classical
  let K := stageComplex n hn n
  refine {
    IsFace := fun ρ =>
      K.IsFace ρ ∧
      ∀ i ∈ S,
        ρ ≠ (secondStagePathEdge n hn i :
          Set (Vertex n)) ∧
        ρ ≠ (secondStagePathTriangle n hn i :
          Set (Vertex n))
    empty_face := ?_
    downward_closed := ?_
  }
  · refine ⟨K.empty_face, ?_⟩
    intro i hi
    have hp :=
      rotated_path_elementary_collapse_pair
        n hn i
    obtain ⟨x, hx⟩ := hp.2.2.1
    have hproper := hp.2.2.2.1
    constructor
    · intro h
      have hxempty :
          x ∈ (∅ : Set (Vertex n)) := by
        rw [h]
        exact hx
      simp at hxempty
    · intro h
      have hxempty :
          x ∈ (∅ : Set (Vertex n)) := by
        rw [h]
        exact hproper.subset hx
      simp at hxempty
  · intro s t hts hs
    refine
      ⟨K.downward_closed s t hts hs.1, ?_⟩
    intro i hi
    have hp :=
      rotated_path_elementary_collapse_pair
        n hn i
    have hunique := hp.2.2.2.2.2
    have hproper := hp.2.2.2.1
    have havoid := hs.2 i hi
    constructor
    · intro htEq
      have hsub :
          (secondStagePathEdge n hn i :
            Set (Vertex n)) ⊆ s := by
        intro x hx
        apply hts
        rw [htEq]
        exact hx
      rcases hunique s hs.1 hsub with h | h
      · exact havoid.1 h
      · exact havoid.2 h
    · intro htEq
      have hsub :
          (secondStagePathEdge n hn i :
            Set (Vertex n)) ⊆ s := by
        intro x hx
        apply hts
        rw [htEq]
        exact hproper.subset hx
      rcases hunique s hs.1 hsub with h | h
      · exact havoid.1 h
      · exact havoid.2 h

/-- Characterization of faces after
    removing the indexed collapse pairs. -/
theorem secondStageAfter_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (ρ : Set (Vertex n)) :
    (secondStageAfter n hn S).IsFace ρ ↔
      (stageComplex n hn n).IsFace ρ ∧
      ∀ j ∈ S,
        ρ ≠ (secondStagePathEdge n hn j :
          Set (Vertex n)) ∧
        ρ ≠ (secondStagePathTriangle n hn j :
          Set (Vertex n)) := by
  rfl

/-- Every unused path collapse pair remains
    elementary after removing any subset
    of the other indexed pairs. -/
theorem secondStageAfter_pair_of_not_mem
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    IsElementaryCollapsePair n
      (secondStageAfter n hn S)
      (secondStagePathEdge n hn i)
      (secondStagePathTriangle n hn i) := by
  classical
  let e := secondStagePathEdge n hn i
  let t := secondStagePathTriangle n hn i
  have hp :
      IsElementaryCollapsePair n
        (stageComplex n hn n) e t :=
    rotated_path_elementary_collapse_pair n hn i
  rcases hp with
    ⟨heface, htface, hnonempty,
     hproper, hcard, hunique⟩
  refine ⟨?_, ?_, hnonempty,
    hproper, hcard, ?_⟩
  · apply (secondStageAfter_isFace_iff
      n hn S (e : Set (Vertex n))).2
    refine ⟨heface, ?_⟩
    intro j hj
    have hij : i ≠ j := by
      intro h
      apply hi
      simpa [h] using hj
    have hpij :=
      rotated_path_pairs_compatible
        n hn i j hij
    have heAfter := hpij.1
    change
      (stageComplex n hn n).IsFace
        (e : Set (Vertex n)) ∧
      (e : Set (Vertex n)) ≠
        (secondStagePathEdge n hn j :
          Set (Vertex n)) ∧
      (e : Set (Vertex n)) ≠
        (secondStagePathTriangle n hn j :
          Set (Vertex n))
      at heAfter
    exact ⟨heAfter.2.1, heAfter.2.2⟩
  · apply (secondStageAfter_isFace_iff
      n hn S (t : Set (Vertex n))).2
    refine ⟨htface, ?_⟩
    intro j hj
    have hij : i ≠ j := by
      intro h
      apply hi
      simpa [h] using hj
    have hpij :=
      rotated_path_pairs_compatible
        n hn i j hij
    have htAfter := hpij.2.1
    change
      (stageComplex n hn n).IsFace
        (t : Set (Vertex n)) ∧
      (t : Set (Vertex n)) ≠
        (secondStagePathEdge n hn j :
          Set (Vertex n)) ∧
      (t : Set (Vertex n)) ≠
        (secondStagePathTriangle n hn j :
          Set (Vertex n))
      at htAfter
    exact ⟨htAfter.2.1, htAfter.2.2⟩
  · intro ρ hρ hsub
    have hρK :
        (stageComplex n hn n).IsFace ρ :=
      ((secondStageAfter_isFace_iff
        n hn S ρ).mp hρ).1
    exact hunique ρ hρK hsub

/-- Two CutComplex structures are equal if
    they have exactly the same faces. -/
private theorem cutComplex_ext_of_iff
    {n : ℕ} {K L : CutComplex n}
    (h : ∀ ρ : Set (Vertex n),
      K.IsFace ρ ↔ L.IsFace ρ) :
    K = L := by
  cases K with
  | mk f hf hd =>
    cases L with
    | mk g hg hd' =>
      have hfg : f = g := by
        funext ρ
        exact propext (h ρ)
      cases hfg
      rfl

/-- Inserting an unused index corresponds
    exactly to one elementary collapse. -/
theorem secondStageAfter_insert_eq_collapse
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    secondStageAfter n hn (insert i S) =
      collapsedComplex n
        (secondStageAfter n hn S)
        (secondStagePathEdge n hn i)
        (secondStagePathTriangle n hn i)
        (secondStageAfter_pair_of_not_mem
          n hn S i hi) := by
  classical
  apply cutComplex_ext_of_iff
  intro ρ
  change
    (secondStageAfter n hn (insert i S)).IsFace ρ ↔
      (secondStageAfter n hn S).IsFace ρ ∧
      ρ ≠
        (secondStagePathEdge n hn i :
          Set (Vertex n)) ∧
      ρ ≠
        (secondStagePathTriangle n hn i :
          Set (Vertex n))
  rw [
    secondStageAfter_isFace_iff
      n hn (insert i S) ρ,
    secondStageAfter_isFace_iff
      n hn S ρ
  ]
  constructor
  · rintro ⟨hface, hall⟩
    have hiavoid :=
      hall i (by simp)
    refine
      ⟨⟨hface, ?_⟩,
        hiavoid.1, hiavoid.2⟩
    intro j hj
    apply hall j
    simp [hj]
  · rintro
      ⟨⟨hface, hall⟩, hneEdge, hneTriangle⟩
    refine ⟨hface, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with
      rfl | hjS
    · exact ⟨hneEdge, hneTriangle⟩
    · exact hall j hjS

/-- Indices of collapse pairs already removed
    before step k. -/
def secondStageIndexPrefix
    (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter
    (fun i : Fin n => i.val < k)

/-- No pair has been removed at step zero. -/
theorem secondStageIndexPrefix_zero
    (n : ℕ) :
    secondStageIndexPrefix n 0 = ∅ := by
  ext i
  simp [secondStageIndexPrefix]

/-- The next index is not yet removed. -/
theorem secondStageIndexPrefix_not_mem
    (n k : ℕ) (hk : k < n) :
    (⟨k, hk⟩ : Fin n) ∉
      secondStageIndexPrefix n k := by
  simp [secondStageIndexPrefix]

/-- Advancing one step inserts exactly
    the next index. -/
theorem secondStageIndexPrefix_succ
    (n k : ℕ) (hk : k < n) :
    secondStageIndexPrefix n (k + 1) =
      insert (⟨k, hk⟩ : Fin n)
        (secondStageIndexPrefix n k) := by
  ext j
  simp only [
    secondStageIndexPrefix,
    Finset.mem_filter,
    Finset.mem_univ,
    true_and,
    Finset.mem_insert
  ]
  constructor
  · intro hj
    by_cases hval : j.val = k
    · left
      exact Fin.ext hval
    · right
      omega
  · rintro (rfl | hj)
    · exact Nat.lt_succ_self k
    · omega

/-- After n steps all indices have been used. -/
theorem secondStageIndexPrefix_full
    (n : ℕ) :
    secondStageIndexPrefix n n =
      Finset.univ := by
  ext i
  simp only [
    secondStageIndexPrefix,
    Finset.mem_filter,
    Finset.mem_univ,
    true_and
  ]
  exact iff_true_intro i.isLt

/-- The complex after the first k
    path-triangle collapses. -/
noncomputable def secondStagePathChain
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) : CutComplex n :=
  secondStageAfter n hn
    (secondStageIndexPrefix n k)

/-- The chain starts at the final complex
    of the first collapse stage. -/
theorem secondStagePathChain_zero
    (n : ℕ) (hn : n ≥ 4) :
    secondStagePathChain n hn 0 =
      stageComplex n hn n := by
  unfold secondStagePathChain
  rw [secondStageIndexPrefix_zero]
  apply cutComplex_ext_of_iff
  intro ρ
  rw [secondStageAfter_isFace_iff]
  simp

/-- The next collapse pair is elementary
    in the current complex. -/
theorem secondStagePathChain_pair
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) (hk : k < n) :
    IsElementaryCollapsePair n
      (secondStagePathChain n hn k)
      (secondStagePathEdge n hn
        (⟨k, hk⟩ : Fin n))
      (secondStagePathTriangle n hn
        (⟨k, hk⟩ : Fin n)) := by
  unfold secondStagePathChain
  exact secondStageAfter_pair_of_not_mem
    n hn
    (secondStageIndexPrefix n k)
    (⟨k, hk⟩ : Fin n)
    (secondStageIndexPrefix_not_mem n k hk)

/-- Each transition is exactly one
    elementary collapse. -/
theorem secondStagePathChain_step
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) (hk : k < n) :
    secondStagePathChain n hn (k + 1) =
      collapsedComplex n
        (secondStagePathChain n hn k)
        (secondStagePathEdge n hn
          (⟨k, hk⟩ : Fin n))
        (secondStagePathTriangle n hn
          (⟨k, hk⟩ : Fin n))
        (secondStagePathChain_pair n hn k hk) := by
  unfold secondStagePathChain
  rw [secondStageIndexPrefix_succ n k hk]
  exact secondStageAfter_insert_eq_collapse
    n hn
    (secondStageIndexPrefix n k)
    (⟨k, hk⟩ : Fin n)
    (secondStageIndexPrefix_not_mem n k hk)

/-- After n collapses every indexed
    path-triangle pair has been removed. -/
theorem secondStagePathChain_full
    (n : ℕ) (hn : n ≥ 4) :
    secondStagePathChain n hn n =
      secondStageAfter n hn
        (Finset.univ : Finset (Fin n)) := by
  unfold secondStagePathChain
  rw [secondStageIndexPrefix_full]

/-- The indexed path triangles are distinct. -/
theorem secondStagePathTriangle_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStagePathTriangle n hn) := by
  intro i j hij
  rw [secondStagePathTriangle_reorder n hn i,
      secondStagePathTriangle_reorder n hn j] at hij
  exact rotated_path_triangles_injective
    n hn hij

/-- The family of triangles removed
    by the first n collapses. -/
noncomputable def secondStageRemovedTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  (Finset.univ : Finset (Fin n)).image
    (secondStagePathTriangle n hn)

/-- Exactly n distinct triangles are selected. -/
theorem secondStageRemovedTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageRemovedTriangles n hn).card = n := by
  classical
  unfold secondStageRemovedTriangles
  rw [Finset.card_image_of_injective
    (Finset.univ : Finset (Fin n))
    (secondStagePathTriangle_injective n hn)]
  simp

/-- Every indexed path triangle is absent
    after completing the first n collapses. -/
theorem secondStagePathChain_removed_triangle
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    ¬ (secondStagePathChain n hn n).IsFace
      ((secondStagePathTriangle n hn i)
        : Set (Vertex n)) := by
  intro hface
  rw [secondStagePathChain_full n hn] at hface
  have havoid :=
    ((secondStageAfter_isFace_iff
      n hn
      (Finset.univ : Finset (Fin n))
      ((secondStagePathTriangle n hn i)
        : Set (Vertex n))).mp hface).2
      i (Finset.mem_univ i)
  exact havoid.2 rfl

/-- Triangles remaining after removing
    the first indexed family. -/
noncomputable def secondStageRemainingTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  survivingTriangles n hn \
    secondStageRemovedTriangles n hn

/-- Every selected triangle belonged
    to the complex before its removal. -/
theorem secondStageRemovedTriangles_subset_surviving
    (n : ℕ) (hn : n ≥ 4) :
    secondStageRemovedTriangles n hn ⊆
      survivingTriangles n hn := by
  classical
  intro u hu
  unfold secondStageRemovedTriangles at hu
  obtain ⟨i, _, rfl⟩ :=
    Finset.mem_image.mp hu
  rw [secondStagePathTriangle_reorder n hn i]
  exact rotated_path_triangle_survives n hn i

/-- Exactly 4n triangles remain after
    the first n second-stage collapses. -/
theorem secondStageRemainingTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageRemainingTriangles n hn).card =
      4 * n := by
  classical
  have hsub :=
    secondStageRemovedTriangles_subset_surviving
      n hn
  have hcount :=
    Finset.card_sdiff_add_card_eq_card hsub
  change
    (secondStageRemainingTriangles n hn).card +
      (secondStageRemovedTriangles n hn).card =
        (survivingTriangles n hn).card
    at hcount
  rw [
    secondStageRemovedTriangles_card n hn,
    survivingTriangles_card_five_mul n hn
  ] at hcount
  omega

/-- Every selected free edge has two vertices. -/
theorem secondStagePathEdge_card_two
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStagePathEdge n hn i).card = 2 := by
  have ht :
      (secondStagePathTriangle n hn i).card = 3 := by
    rw [secondStagePathTriangle_reorder n hn i]
    exact
      ((mem_survivingTriangles_iff n hn _).mp
        (rotated_path_triangle_survives n hn i)).1
  have hne :
      squareRotation n hn i
        (⟨0, by omega⟩ : Vertex n) ≠
      squareRotation n hn i
        (⟨2, by omega⟩ : Vertex n) := by
    intro h
    have hb := (squareRotation n hn i).injective h
    have hv : (0 : ℕ) = 2 := by
      simpa using congrArg Fin.val hb
    omega
  simp [secondStagePathEdge, hne]

/-- Remaining triangles are exactly
    the three-vertex faces of the complex
    after the first n second-stage collapses. -/
theorem mem_secondStageRemainingTriangles_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    u ∈ secondStageRemainingTriangles n hn ↔
      u.card = 3 ∧
      (secondStagePathChain n hn n).IsFace
        (u : Set (Vertex n)) := by
  classical
  constructor
  · intro hu
    change
      u ∈ survivingTriangles n hn \
        secondStageRemovedTriangles n hn at hu
    have hd := Finset.mem_sdiff.mp hu
    have huold :=
      (mem_survivingTriangles_iff n hn u).mp hd.1
    refine ⟨huold.1, ?_⟩
    rw [secondStagePathChain_full n hn]
    apply
      (secondStageAfter_isFace_iff
        n hn
        (Finset.univ : Finset (Fin n))
        (u : Set (Vertex n))).2
    refine ⟨huold.2, ?_⟩
    intro i _
    constructor
    · intro heq
      have hc :
          u.card =
            (secondStagePathEdge n hn i).card :=
        congrArg Finset.card
          (Finset.coe_inj.mp heq)
      have hecard :=
        secondStagePathEdge_card_two n hn i
      omega
    · intro heq
      apply hd.2
      change
        u ∈ (Finset.univ : Finset (Fin n)).image
          (secondStagePathTriangle n hn)
      apply Finset.mem_image.mpr
      exact
        ⟨i, Finset.mem_univ i,
          (Finset.coe_inj.mp heq).symm⟩
  · rintro ⟨hcard, hface⟩
    rw [secondStagePathChain_full n hn] at hface
    have hafter :=
      (secondStageAfter_isFace_iff
        n hn
        (Finset.univ : Finset (Fin n))
        (u : Set (Vertex n))).mp hface
    change
      u ∈ survivingTriangles n hn \
        secondStageRemovedTriangles n hn
    apply Finset.mem_sdiff.mpr
    constructor
    · exact
        (mem_survivingTriangles_iff n hn u).2
          ⟨hcard, hafter.1⟩
    · intro hremoved
      unfold secondStageRemovedTriangles at hremoved
      obtain ⟨i, _, hui⟩ :=
        Finset.mem_image.mp hremoved
      have havoid :=
        (hafter.2 i (Finset.mem_univ i)).2
      apply havoid
      exact congrArg
        (fun s : Finset (Vertex n) =>
          (s : Set (Vertex n)))
        hui.symm

end MobiusTopology
