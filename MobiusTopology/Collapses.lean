import MobiusTopology.BoundaryCases
/-!
# Elementary Simplicial Collapses

Free-face pairs and removal of elementary
collapse pairs from a simplicial complex.
-/

namespace MobiusTopology

/-- A nonempty free face and its unique
codimension-one coface. -/
def IsElementaryCollapsePair
    (n : ℕ)
    (K : CutComplex n)
    (σ τ : Finset (Vertex n)) : Prop :=
  K.IsFace (σ : Set (Vertex n)) ∧
  K.IsFace (τ : Set (Vertex n)) ∧
  σ.Nonempty ∧
  σ ⊂ τ ∧
  τ.card = σ.card + 1 ∧
  ∀ ρ : Set (Vertex n),
    K.IsFace ρ →
    (σ : Set (Vertex n)) ⊆ ρ →
    (ρ = (σ : Set (Vertex n)) ∨
     ρ = (τ : Set (Vertex n)))

/-- An elementary collapse pair in D_n. -/
def IsDualCollapsePair
    (n : ℕ)
    (σ τ : Finset (Vertex n)) : Prop :=
  IsElementaryCollapsePair
    n (mobiusDualComplex n) σ τ

/-- Remove an elementary collapse pair.
The remaining faces form a simplicial complex. -/
def collapsedComplex
    (n : ℕ)
    (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hpair : IsElementaryCollapsePair n K σ τ) :
    CutComplex n := by
  rcases hpair with
    ⟨_, _, hnonempty, hproper, _, hunique⟩
  refine {
    IsFace := fun s =>
      K.IsFace s ∧
      s ≠ (σ : Set (Vertex n)) ∧
      s ≠ (τ : Set (Vertex n))
    empty_face := ?_
    downward_closed := ?_
  }
  · obtain ⟨v, hv⟩ := hnonempty
    refine ⟨K.empty_face, ?_, ?_⟩
    · intro h
      have hm : v ∈ (∅ : Set (Vertex n)) := by
        rw [h]
        simpa using hv
      simp at hm
    · intro h
      have hm : v ∈ (∅ : Set (Vertex n)) := by
        rw [h]
        simpa using hproper.subset hv
      simp at hm
  · intro s t hts hs
    rcases hs with ⟨hsK, hsσ, hsτ⟩
    refine ⟨K.downward_closed s t hts hsK, ?_, ?_⟩
    · intro htσ
      have hσs :
          (σ : Set (Vertex n)) ⊆ s := by
        intro x hx
        apply hts
        rw [htσ]
        exact hx
      rcases hunique s hsK hσs with h | h
      · exact hsσ h
      · exact hsτ h
    · intro htτ
      have hσs :
          (σ : Set (Vertex n)) ⊆ s := by
        intro x hx
        apply hts
        rw [htτ]
        exact hproper.subset hx
      rcases hunique s hsK hσs with h | h
      · exact hsσ h
      · exact hsτ h

/-- The coface in an elementary collapse pair is maximal. -/
theorem elementaryCollapsePair_coface_maximal
    (n : ℕ)
    (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) :
    ∀ ρ : Set (Vertex n),
      K.IsFace ρ →
      (τ : Set (Vertex n)) ⊆ ρ →
      ρ = (τ : Set (Vertex n)) := by
  rcases hp with
    ⟨_, _, _, hproper, hcard, hunique⟩
  intro ρ hρ hτ
  have hστ :
      (σ : Set (Vertex n)) ⊆ ρ := by
    intro x hx
    apply hτ
    exact hproper.subset hx
  rcases hunique ρ hρ hστ with hσ | hτeq
  · have hback : τ ⊆ σ := by
      intro x hx
      have hxρ : x ∈ ρ := hτ hx
      rw [hσ] at hxρ
      exact hxρ
    have hle : τ.card ≤ σ.card :=
      Finset.card_le_card hback
    omega
  · exact hτeq

/-- The only common neighbors of 0 and n+1
    are 1 and n, for every n >= 4. -/
theorem canonical_square_common_neighbors
    (n : ℕ) (hn : n ≥ 4)
    (x : Vertex n)
    (h0 : Adjacent n
      (⟨0, by omega⟩ : Vertex n) x)
    (hn1 : Adjacent n
      (⟨n + 1, by omega⟩ : Vertex n) x) :
    x = (⟨1, by omega⟩ : Vertex n) ∨
    x = (⟨n, by omega⟩ : Vertex n) := by
  have hx := x.isLt
  unfold Adjacent at h0 hn1
  have hxval : x.val = 1 ∨ x.val = n := by
    dsimp at h0 hn1
    omega
  rcases hxval with h | h
  · left
    apply Fin.ext
    simpa using h
  · right
    apply Fin.ext
    simpa using h

/-- The canonical path triple has a unique
    fourth vertex extending it to a dual face. -/
theorem canonical_triangle_unique_extension
    (n : ℕ) (hn : n ≥ 4)
    (x : Vertex n)
    (hx0 : x ≠ (⟨0, by omega⟩ : Vertex n))
    (hx1 : x ≠ (⟨1, by omega⟩ : Vertex n))
    (hxn1 : x ≠ (⟨n + 1, by omega⟩ : Vertex n))
    (hface : IsDualFace n
      ({(⟨0, by omega⟩ : Vertex n),
        (⟨1, by omega⟩ : Vertex n),
        (⟨n + 1, by omega⟩ : Vertex n),
        x} : Set (Vertex n))) :
    x = (⟨n, by omega⟩ : Vertex n) := by
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨n + 1, by omega⟩
  change IsDualFace n
    ({a, b, c, x} : Set (Vertex n)) at hface
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a, b] at hv
    omega
  have hac : a ≠ c := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a, c] at hv
    omega
  have hbc : b ≠ c := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [b, c] at hv
    omega
  have eab : Adjacent n a b := by
    dsimp [Adjacent, a, b]
    omega
  have ebc : Adjacent n b c := by
    dsimp [Adjacent, b, c]
    omega
  have hedges :
      Adjacent n a x ∧ Adjacent n c x :=
    (path_triple_extension_iff
      n hn a b c x
      hab hac hx0.symm
      hbc hx1.symm hxn1.symm
      eab ebc).mp hface
  rcases canonical_square_common_neighbors
      n hn x hedges.1 hedges.2 with h | h
  · exact (hx1 h).elim
  · exact h

/-- The canonical triangle is a dual face
    for every n >= 4. -/
theorem canonical_triangle_is_dual_face
    (n : ℕ) (hn : n ≥ 4) :
    IsDualFace n
      ({(⟨0, by omega⟩ : Vertex n),
        (⟨1, by omega⟩ : Vertex n),
        (⟨n + 1, by omega⟩ : Vertex n)}
        : Set (Vertex n)) := by
  exact dual_four_contains_triple n
    (⟨0, by omega⟩ : Vertex n)
    (⟨1, by omega⟩ : Vertex n)
    (⟨n + 1, by omega⟩ : Vertex n)
    (⟨n, by omega⟩ : Vertex n)
    (canonical_square_is_dual_face n hn)

/-- The canonical square contains the triangle
    with exactly one additional vertex. -/
theorem canonical_triangle_square_card_step
    (n : ℕ) (hn : n ≥ 4) :
    let a : Vertex n := ⟨0, by omega⟩
    let b : Vertex n := ⟨1, by omega⟩
    let c : Vertex n := ⟨n + 1, by omega⟩
    let d : Vertex n := ⟨n, by omega⟩
    let σ : Finset (Vertex n) := {a, b, c}
    let τ : Finset (Vertex n) := insert d σ
    σ ⊂ τ ∧ τ.card = σ.card + 1 := by
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨n + 1, by omega⟩
  let d : Vertex n := ⟨n, by omega⟩
  let σ : Finset (Vertex n) := {a, b, c}
  let τ : Finset (Vertex n) := insert d σ
  change σ ⊂ τ ∧ τ.card = σ.card + 1
  have hnot : d ∉ σ := by
    simp only [σ, Finset.mem_insert,
      Finset.mem_singleton]
    intro h
    rcases h with h | h | h
    · have hv := congrArg Fin.val h
      dsimp [d, a] at hv
      omega
    · have hv := congrArg Fin.val h
      dsimp [d, b] at hv
      omega
    · have hv := congrArg Fin.val h
      dsimp [d, c] at hv
      omega
  constructor
  · change σ ⊂ insert d σ
    exact Finset.ssubset_insert hnot
  · change (insert d σ).card = σ.card + 1
    exact Finset.card_insert_of_notMem hnot

/-- The canonical triangle and square form an
    elementary collapse pair for every n >= 4. -/
theorem canonical_square_is_collapse_pair
    (n : ℕ) (hn : n ≥ 4) :
    let a : Vertex n := ⟨0, by omega⟩
    let b : Vertex n := ⟨1, by omega⟩
    let c : Vertex n := ⟨n + 1, by omega⟩
    let d : Vertex n := ⟨n, by omega⟩
    let σ : Finset (Vertex n) := {a, b, c}
    let τ : Finset (Vertex n) := insert d σ
    IsDualCollapsePair n σ τ := by
  classical
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨n + 1, by omega⟩
  let d : Vertex n := ⟨n, by omega⟩
  let σ : Finset (Vertex n) := {a, b, c}
  let τ : Finset (Vertex n) := insert d σ
  change
    IsDualFace n (σ : Set (Vertex n)) ∧
    IsDualFace n (τ : Set (Vertex n)) ∧
    σ.Nonempty ∧
    σ ⊂ τ ∧
    τ.card = σ.card + 1 ∧
    ∀ ρ : Set (Vertex n),
      IsDualFace n ρ →
      (σ : Set (Vertex n)) ⊆ ρ →
      (ρ = (σ : Set (Vertex n)) ∨
       ρ = (τ : Set (Vertex n)))
  have hσ : IsDualFace n
      (σ : Set (Vertex n)) := by
    have hs :
        (σ : Set (Vertex n)) =
        ({a, b, c} : Set (Vertex n)) := by
      ext v
      simp [σ]
    rw [hs]
    exact canonical_triangle_is_dual_face n hn
  have hτ : IsDualFace n
      (τ : Set (Vertex n)) := by
    have ht :
        (τ : Set (Vertex n)) =
        ({a, b, c, d} : Set (Vertex n)) := by
      ext v
      simp [τ, σ]; tauto
    rw [ht]
    exact canonical_square_is_dual_face n hn
  have hstep :=
    canonical_triangle_square_card_step n hn
  change σ ⊂ τ ∧
    τ.card = σ.card + 1 at hstep
  refine ⟨hσ, hτ, ?_, hstep.1, hstep.2, ?_⟩
  · exact ⟨a, by simp [σ]⟩
  · intro ρ hρ hsub
    have hρτ :
        ρ ⊆ (τ : Set (Vertex n)) := by
      intro x hxρ
      by_cases hxσ :
          x ∈ (σ : Set (Vertex n))
      · exact hstep.1.subset hxσ
      · have hxa : x ≠ a := by
          intro heq
          apply hxσ
          rw [heq]
          simp [σ]
        have hxb : x ≠ b := by
          intro heq
          apply hxσ
          rw [heq]
          simp [σ]
        have hxc : x ≠ c := by
          intro heq
          apply hxσ
          rw [heq]
          simp [σ]
        have hsub4 :
            ({a, b, c, x} :
              Set (Vertex n)) ⊆ ρ := by
          intro y hy
          simp only [Set.mem_insert_iff,
            Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact hsub (by simp [σ])
          · exact hsub (by simp [σ])
          · exact hsub (by simp [σ])
          · exact hxρ
        have hfour :
            IsDualFace n
              ({a, b, c, x} :
                Set (Vertex n)) :=
          dualFace_downward_closed
            n ρ _ hsub4 hρ
        have hxd : x = d :=
          canonical_triangle_unique_extension
            n hn x hxa hxb hxc hfour
        simp [τ, hxd]
    by_cases hd : d ∈ ρ
    · right
      apply Set.Subset.antisymm hρτ
      intro x hxτ
      have hx :
          x = d ∨
          x ∈ (σ : Set (Vertex n)) := by
        simpa only [τ, Finset.coe_insert,
          Set.mem_insert_iff] using hxτ
      rcases hx with rfl | hxσ
      · exact hd
      · exact hsub hxσ
    · left
      apply Set.Subset.antisymm
      · intro x hxρ
        have hxτ := hρτ hxρ
        have hx :
            x = d ∨
            x ∈ (σ : Set (Vertex n)) := by
          simpa only [τ, Finset.coe_insert,
            Set.mem_insert_iff] using hxτ
        rcases hx with rfl | hxσ
        · exact (hd hxρ).elim
        · exact hxσ
      · exact hsub

/-- The dual complex after its first canonical
    elementary collapse, for every n >= 4. -/
def canonicalCollapsedDualComplex
    (n : ℕ) (hn : n ≥ 4) : CutComplex n := by
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨n + 1, by omega⟩
  let d : Vertex n := ⟨n, by omega⟩
  let σ : Finset (Vertex n) := {a, b, c}
  let τ : Finset (Vertex n) := insert d σ
  have hp : IsDualCollapsePair n σ τ :=
    canonical_square_is_collapse_pair n hn
  exact collapsedComplex
    n (mobiusDualComplex n) σ τ hp

#check canonicalCollapsedDualComplex
#check IsElementaryCollapsePair
#check IsDualCollapsePair
#check collapsedComplex

end MobiusTopology
