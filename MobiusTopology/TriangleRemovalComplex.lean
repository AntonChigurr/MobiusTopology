import MobiusTopology.TriangleRemovalFamilies

/-!
# Complexes after finite removals and pair compatibility

Extracted from `SecondStageCollapses.lean` lines 4068-4469.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- The empty face is never removed
    by any third-cycle collapse pair. -/
theorem secondStageThirdCycleRemoved_empty_not_mem
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    (∅ : Finset (Vertex n)) ∉
      secondStageThirdCycleRemoved n hn S := by
  classical
  intro h
  obtain ⟨i, hi, hface⟩ :=
    (mem_secondStageThirdCycleRemoved_iff
      n hn S ∅).mp h
  rcases hface with he | ht
  · have hcard :=
      secondStageThirdCycleEdge_card_two
        n hn i
    rw [← he] at hcard
    simp at hcard
  · have hcard :=
      secondStageThirdTriangle_card_three
        n hn i
    rw [← ht] at hcard
    simp at hcard

/-- The empty face survives
    all selected third-cycle removals. -/
theorem secondStageThirdCycleSurvives_empty
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    secondStageThirdCycleSurvives
      n hn S ∅ := by
  classical
  unfold secondStageThirdCycleSurvives
  constructor
  · simpa using
      (secondStagePathChain n hn n).empty_face
  · exact
      secondStageThirdCycleRemoved_empty_not_mem
        n hn S

/-- The complex obtained after removing
    a valid finite family of third-cycle
    elementary collapse pairs. -/
noncomputable def secondStageThirdCycleAfter
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n) :
    CutComplex n := by
  classical
  refine {
    IsFace := fun s =>
      secondStageThirdCycleSurvives n hn S
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ s))
    empty_face := ?_
    downward_closed := ?_
  }
  · simpa using
      secondStageThirdCycleSurvives_empty
        n hn S
  · intro s t hts hs
    change
      secondStageThirdCycleSurvives n hn S
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ s))
      at hs
    have hsubset :
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ t)) ⊆
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ s)) := by
      intro x hx
      simp only [
        Finset.mem_filter,
        Finset.mem_univ,
        true_and
      ] at hx ⊢
      exact hts hx
    exact
      secondStageThirdCycleSurvives_downward
        n hn S hvalid
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ t))
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ s))
        hs
        hsubset
/-- Characterization of faces after
    a valid family of third-cycle
    elementary collapses. -/
theorem secondStageThirdCycleAfter_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n)
    (u : Finset (Vertex n)) :
    (secondStageThirdCycleAfter
      n hn S hvalid).IsFace
        (u : Set (Vertex n)) ↔
      (secondStagePathChain n hn n).IsFace
        (u : Set (Vertex n)) ∧
      u ∉ secondStageThirdCycleRemoved
        n hn S := by
  classical
  simp [secondStageThirdCycleAfter,
        secondStageThirdCycleSurvives]

/-- Before any third-cycle collapse,
    every face of the starting complex
    is preserved, and no new face appears. -/
theorem secondStageThirdCycleAfter_empty_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    (secondStageThirdCycleAfter n hn ∅
      (by simp)).IsFace
        (u : Set (Vertex n)) ↔
    (secondStagePathChain n hn n).IsFace
        (u : Set (Vertex n)) := by
  classical
  rw [secondStageThirdCycleAfter_isFace_iff]
  simp [secondStageThirdCycleRemoved_empty]



/-- Two CutComplex structures are equal
    if they have exactly the same faces. -/
private theorem thirdCycle_complex_ext
    {n : ℕ}
    (K L : CutComplex n)
    (h : ∀ s : Set (Vertex n),
      K.IsFace s ↔ L.IsFace s) :
    K = L := by
  cases K with
  | mk f hf hd =>
    cases L with
    | mk g hg he =>
      have hfg : f = g := by
        funext s
        exact propext (h s)
      cases hfg
      rfl

/-- The initial third-cycle complex
    equals the complex before any
    third-cycle collapses. -/
theorem secondStageThirdCycleAfter_empty_eq
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdCycleAfter n hn ∅
      (by simp) =
    secondStagePathChain n hn n := by
  classical
  apply thirdCycle_complex_ext
  intro s
  let u : Finset (Vertex n) :=
    Finset.univ.filter
      (fun x : Vertex n => x ∈ s)
  have hu :
      (u : Set (Vertex n)) = s := by
    ext x
    simp [u]
  have h :=
    secondStageThirdCycleAfter_empty_isFace_iff
      n hn u
  simpa only [hu] using h

/-- An indexed edge and its triangle
    cannot have been removed unless
    their index belongs to S. -/
theorem secondStageThirdCycle_pair_not_removed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    secondStageThirdCycleEdge n hn i ∉
      secondStageThirdCycleRemoved n hn S ∧
    secondStageThirdTriangle n hn i ∉
      secondStageThirdCycleRemoved n hn S := by
  classical
  constructor
  · intro h
    obtain ⟨j, hj, hface⟩ :=
      (mem_secondStageThirdCycleRemoved_iff
        n hn S
        (secondStageThirdCycleEdge n hn i)).mp h
    rcases hface with heq | heq
    · have hij : i = j :=
        (secondStageThirdCycleEdge_injective
          n hn) heq
      apply hi
      rw [hij]
      exact hj
    · have hcardE :=
        secondStageThirdCycleEdge_card_two
          n hn i
      have hcardT :=
        secondStageThirdTriangle_card_three
          n hn j
      rw [heq] at hcardE
      omega
  · intro h
    obtain ⟨j, hj, hface⟩ :=
      (mem_secondStageThirdCycleRemoved_iff
        n hn S
        (secondStageThirdTriangle n hn i)).mp h
    rcases hface with heq | heq
    · have hcardT :=
        secondStageThirdTriangle_card_three
          n hn i
      have hcardE :=
        secondStageThirdCycleEdge_card_two
          n hn j
      rw [heq] at hcardT
      omega
    · have hij : i = j :=
        (secondStageThirdTriangle_injective
          n hn) heq
      apply hi
      rw [hij]
      exact hj

/-- An unused third-cycle collapse pair
    remains elementary after removing
    any valid family of other pairs. -/
theorem secondStageThirdCycle_pair_after
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n)
    (i : Fin n)
    (hi :
      i ∈ secondStageThirdCycleIndices n)
    (hnot : i ∉ S) :
    IsElementaryCollapsePair n
      (secondStageThirdCycleAfter n hn S hvalid)
      (secondStageThirdCycleEdge n hn i)
      (secondStageThirdTriangle n hn i) := by
  classical
  have hiValid : i.val + 1 < n :=
    (mem_secondStageThirdCycleIndices_iff
      n i).mp hi
  have hpair :=
    secondStageThirdCycleEdge_collapse_pair
      n hn i hiValid
  rcases hpair with
    ⟨hfacee, hfacet, hnonempty,
      hproper, hcard, hunique⟩
  have hnotRemoved :=
    secondStageThirdCycle_pair_not_removed
      n hn S i hnot
  refine ⟨?_, ?_, hnonempty,
    hproper, hcard, ?_⟩
  · exact
      (secondStageThirdCycleAfter_isFace_iff
        n hn S hvalid
        (secondStageThirdCycleEdge n hn i)).2
        ⟨hfacee, hnotRemoved.1⟩
  · exact
      (secondStageThirdCycleAfter_isFace_iff
        n hn S hvalid
        (secondStageThirdTriangle n hn i)).2
        ⟨hfacet, hnotRemoved.2⟩
  · intro ρ hρ hρe
    let u : Finset (Vertex n) :=
      Finset.univ.filter
        (fun x : Vertex n => x ∈ ρ)
    have hu_set :
        (u : Set (Vertex n)) = ρ := by
      ext x
      simp [u]
    have hρu :
        (secondStageThirdCycleAfter
          n hn S hvalid).IsFace
          (u : Set (Vertex n)) := by
      rw [hu_set]
      exact hρ
    have hbase_u :
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)) :=
      ((secondStageThirdCycleAfter_isFace_iff
        n hn S hvalid u).mp hρu).1
    have hbase :
        (secondStagePathChain n hn n).IsFace
          ρ := by
      rw [← hu_set]
      exact hbase_u
    exact hunique ρ hbase hρe

/-- Adding one valid index removes
    exactly its selected edge and triangle
    from the current complex. -/
theorem secondStageThirdCycleAfter_insert_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n)
    (i : Fin n)
    (hi :
      i ∈ secondStageThirdCycleIndices n)
    (u : Finset (Vertex n)) :
    (secondStageThirdCycleAfter n hn
      (insert i S)
      (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hvalid hj)).IsFace
          (u : Set (Vertex n)) ↔
    (secondStageThirdCycleAfter
      n hn S hvalid).IsFace
        (u : Set (Vertex n)) ∧
    u ≠ secondStageThirdCycleEdge n hn i ∧
    u ≠ secondStageThirdTriangle n hn i := by
  classical
  rw [secondStageThirdCycleAfter_isFace_iff
    n hn (insert i S)]
  rw [secondStageThirdCycleAfter_isFace_iff
    n hn S hvalid u]
  rw [secondStageThirdCycleRemoved_insert]
  simp only [
    Finset.mem_union,
    Finset.mem_insert,
    Finset.mem_singleton,
    not_or
  ]
  tauto

/-- Adding one unused valid index is
    exactly one elementary collapse
    of the current third-cycle complex. -/
theorem secondStageThirdCycleAfter_insert_eq_collapsed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n)
    (i : Fin n)
    (hi :
      i ∈ secondStageThirdCycleIndices n)
    (hnot : i ∉ S) :
    secondStageThirdCycleAfter n hn
      (insert i S)
      (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hvalid hj) =
    collapsedComplex n
      (secondStageThirdCycleAfter n hn S hvalid)
      (secondStageThirdCycleEdge n hn i)
      (secondStageThirdTriangle n hn i)
      (secondStageThirdCycle_pair_after
        n hn S hvalid i hi hnot) := by
  classical
  apply thirdCycle_complex_ext
  intro s
  let u : Finset (Vertex n) :=
    Finset.univ.filter
      (fun x : Vertex n => x ∈ s)
  have hu :
      (u : Set (Vertex n)) = s := by
    ext x
    simp [u]
  have hstep :=
    secondStageThirdCycleAfter_insert_isFace_iff
      n hn S hvalid i hi u
  have hp :
      IsElementaryCollapsePair n
        (secondStageThirdCycleAfter n hn S hvalid)
        (secondStageThirdCycleEdge n hn i)
        (secondStageThirdTriangle n hn i) :=
    secondStageThirdCycle_pair_after
      n hn S hvalid i hi hnot
  have hcollapsed :
      (collapsedComplex n
        (secondStageThirdCycleAfter n hn S hvalid)
        (secondStageThirdCycleEdge n hn i)
        (secondStageThirdTriangle n hn i)
        hp).IsFace (u : Set (Vertex n)) ↔
      (secondStageThirdCycleAfter
        n hn S hvalid).IsFace
          (u : Set (Vertex n)) ∧
      u ≠ secondStageThirdCycleEdge n hn i ∧
      u ≠ secondStageThirdTriangle n hn i := by
    change
      ((secondStageThirdCycleAfter
          n hn S hvalid).IsFace
            (u : Set (Vertex n)) ∧
       (u : Set (Vertex n)) ≠
         (secondStageThirdCycleEdge n hn i :
           Set (Vertex n)) ∧
       (u : Set (Vertex n)) ≠
         (secondStageThirdTriangle n hn i :
           Set (Vertex n))) ↔
      ((secondStageThirdCycleAfter
          n hn S hvalid).IsFace
            (u : Set (Vertex n)) ∧
       u ≠ secondStageThirdCycleEdge n hn i ∧
       u ≠ secondStageThirdTriangle n hn i)
    simp only [ne_eq, Finset.coe_inj]
  rw [← hu]
  exact hstep.trans hcollapsed.symm

end MobiusTopology
