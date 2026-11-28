import MobiusTopology.RimRemovalComplex

/-!
# Finite chain for the first rim family
Theorems and proof bodies were transferred unchanged from the submitted
`RimCollapseCandidates_completed.lean`.
-/

namespace MobiusTopology

/-- An unselected rim edge is not removed
    by any other indexed rim pair. -/
theorem secondStageFourthRimEdge_not_removed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    secondStageFourthRimEdge n hn i ∉
      secondStageFourthRimRemoved n hn S := by
  classical
  intro h
  obtain ⟨j, hj, heq⟩ :=
    (mem_secondStageFourthRimRemoved_iff
      n hn S
      (secondStageFourthRimEdge n hn i)).mp h
  rcases heq with hedge | htriangle
  · have hij : i = j :=
      secondStageFourthRimEdge_injective n hn hedge
    apply hi
    rw [hij]
    exact hj
  · have hc := congrArg Finset.card htriangle
    rw [
      secondStageFourthRimEdge_card_two n hn i,
      secondStageFourthRimTriangle_card_three n hn j
    ] at hc
    omega

/-- An unselected rim triangle is not
    removed by any other indexed pair. -/
theorem secondStageFourthRimTriangle_not_removed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    secondStageFourthRimTriangle n hn i ∉
      secondStageFourthRimRemoved n hn S := by
  classical
  intro h
  obtain ⟨j, hj, heq⟩ :=
    (mem_secondStageFourthRimRemoved_iff
      n hn S
      (secondStageFourthRimTriangle n hn i)).mp h
  rcases heq with hedge | htriangle
  · have hc := congrArg Finset.card hedge
    rw [
      secondStageFourthRimTriangle_card_three n hn i,
      secondStageFourthRimEdge_card_two n hn j
    ] at hc
    omega
  · have hij : i = j :=
      secondStageFourthRimTriangle_injective
        n hn htriangle
    apply hi
    rw [hij]
    exact hj

/-- An unselected rim edge remains
    a face of the intermediate complex. -/
theorem secondStageFourthRimEdge_isFace_after
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    (secondStageFourthRimAfter n hn S).IsFace
      (secondStageFourthRimEdge n hn i :
        Set (Vertex n)) := by
  apply
    (secondStageFourthRimAfter_isFace_iff
      n hn S
      (secondStageFourthRimEdge n hn i)).2
  exact ⟨
    secondStageFourthRimEdge_isFace_final n hn i,
    secondStageFourthRimEdge_not_removed n hn S i hi
  ⟩

/-- An unselected rim triangle remains
    a face of the intermediate complex. -/
theorem secondStageFourthRimTriangle_isFace_after
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    (secondStageFourthRimAfter n hn S).IsFace
      (secondStageFourthRimTriangle n hn i :
        Set (Vertex n)) := by
  apply
    (secondStageFourthRimAfter_isFace_iff
      n hn S
      (secondStageFourthRimTriangle n hn i)).2
  exact ⟨
    secondStageFourthRimTriangle_isFace n hn i,
    secondStageFourthRimTriangle_not_removed
      n hn S i hi
  ⟩

/-- Every unselected indexed rim pair
    remains an elementary collapse pair
    after removing any family S. -/
theorem secondStageFourthRimPair_after
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    IsElementaryCollapsePair n
      (secondStageFourthRimAfter n hn S)
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i) := by
  classical
  have hsub :
      ∀ s : Set (Vertex n),
        (secondStageFourthRimAfter n hn S).IsFace s →
        (secondStageThirdCycleFinal n hn).IsFace s := by
    intro s hs
    let u : Finset (Vertex n) :=
      Finset.univ.filter
        (fun x : Vertex n => x ∈ s)
    have hu :
        (u : Set (Vertex n)) = s := by
      ext x
      simp [u]
    have hf :
        (secondStageFourthRimAfter n hn S).IsFace
          (u : Set (Vertex n)) := by
      rw [hu]
      exact hs
    have hb :=
      ((secondStageFourthRimAfter_isFace_iff
        n hn S u).mp hf).1
    rw [hu] at hb
    exact hb
  exact
    elementaryCollapsePair_of_face_inclusion
      n
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthRimAfter n hn S)
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i)
      (secondStageFourthRimEdge_final_pair n hn i)
      hsub
      (secondStageFourthRimEdge_isFace_after
        n hn S i hi)
      (secondStageFourthRimTriangle_isFace_after
        n hn S i hi)

/-- Equality of complexes from equality
    of their face predicates. -/
private theorem fourthRim_complex_ext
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

/-- Before any rim removals,
    the complex is unchanged. -/
theorem secondStageFourthRimAfter_empty_eq
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthRimAfter n hn ∅ =
      secondStageThirdCycleFinal n hn := by
  classical
  apply fourthRim_complex_ext
  intro s
  let u : Finset (Vertex n) :=
    Finset.univ.filter
      (fun x : Vertex n => x ∈ s)
  have hu :
      (u : Set (Vertex n)) = s := by
    ext x
    simp [u]
  simpa [
    secondStageFourthRimRemoved_empty n hn,
    hu
  ] using
    (secondStageFourthRimAfter_isFace_iff
      n hn ∅ u)

/-- Adding one index removes exactly
    its edge and triangle. -/
theorem secondStageFourthRimAfter_insert_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (u : Finset (Vertex n)) :
    (secondStageFourthRimAfter n hn
      (insert i S)).IsFace
        (u : Set (Vertex n)) ↔
    (secondStageFourthRimAfter n hn S).IsFace
        (u : Set (Vertex n)) ∧
    u ≠ secondStageFourthRimEdge n hn i ∧
    u ≠ secondStageFourthRimTriangle n hn i := by
  classical
  rw [
    secondStageFourthRimAfter_isFace_iff
      n hn (insert i S) u
  ]
  rw [
    secondStageFourthRimAfter_isFace_iff
      n hn S u
  ]
  rw [secondStageFourthRimRemoved_insert]
  simp only [
    Finset.mem_union,
    Finset.mem_insert,
    Finset.mem_singleton,
    not_or
  ]
  tauto

/-- Adding an unused index is exactly
    one elementary collapse. -/
theorem secondStageFourthRimAfter_insert_eq_collapsed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    secondStageFourthRimAfter n hn
      (insert i S) =
    collapsedComplex n
      (secondStageFourthRimAfter n hn S)
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i)
      (secondStageFourthRimPair_after
        n hn S i hi) := by
  classical
  apply fourthRim_complex_ext
  intro s
  let u : Finset (Vertex n) :=
    Finset.univ.filter
      (fun x : Vertex n => x ∈ s)
  have hu :
      (u : Set (Vertex n)) = s := by
    ext x
    simp [u]
  have hstep :=
    secondStageFourthRimAfter_insert_isFace_iff
      n hn S i u
  have hcollapsed :
      (collapsedComplex n
        (secondStageFourthRimAfter n hn S)
        (secondStageFourthRimEdge n hn i)
        (secondStageFourthRimTriangle n hn i)
        (secondStageFourthRimPair_after
          n hn S i hi)).IsFace
            (u : Set (Vertex n)) ↔
      (secondStageFourthRimAfter n hn S).IsFace
        (u : Set (Vertex n)) ∧
      u ≠ secondStageFourthRimEdge n hn i ∧
      u ≠ secondStageFourthRimTriangle n hn i := by
    change
      ((secondStageFourthRimAfter n hn S).IsFace
        (u : Set (Vertex n)) ∧
       (u : Set (Vertex n)) ≠
         (secondStageFourthRimEdge n hn i :
           Set (Vertex n)) ∧
       (u : Set (Vertex n)) ≠
         (secondStageFourthRimTriangle n hn i :
           Set (Vertex n))) ↔ _
    simp only [ne_eq, Finset.coe_inj]
  rw [← hu]
  exact hstep.trans hcollapsed.symm

/-- Adding one unused index gives
    a valid elementary-collapse step. -/
theorem secondStageFourthRim_one_step
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    OneStepCollapse n
      (secondStageFourthRimAfter n hn S)
      (secondStageFourthRimAfter n hn
        (insert i S)) := by
  classical
  refine ⟨
    secondStageFourthRimEdge n hn i,
    secondStageFourthRimTriangle n hn i,
    secondStageFourthRimPair_after
      n hn S i hi,
    ?_
  ⟩
  exact
    (secondStageFourthRimAfter_insert_eq_collapsed
      n hn S i hi).symm

/-- Every finite family of rim pairs
    can be removed by elementary collapses. -/
theorem secondStageFourthRim_chain_to
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthRimAfter n hn S) := by
  classical
  have hchain :
      ∀ T : Finset (Fin n),
        Relation.ReflTransGen (OneStepCollapse n)
          (secondStageThirdCycleFinal n hn)
          (secondStageFourthRimAfter n hn T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        rw [secondStageFourthRimAfter_empty_eq
          n hn]
    | @insert i T hnot ih =>
        exact
          Relation.ReflTransGen.tail
            ih
            (secondStageFourthRim_one_step
              n hn T i hnot)
  exact hchain S

/-- All n indexed rim collapse pairs
    can be removed by a finite chain. -/
theorem secondStageFourthRim_full_chain
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthRimAfter
        n hn Finset.univ) := by
  exact secondStageFourthRim_chain_to
    n hn Finset.univ

end MobiusTopology
