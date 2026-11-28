import MobiusTopology.RimEdgeUniqueness

/-!
# Removed faces, downward closure and intermediate complex
Theorems and proof bodies were transferred unchanged from the submitted
`RimCollapseCandidates_completed.lean`.
-/

namespace MobiusTopology

/-- Faces removed by any finite family
    of indexed fourth-stage rim pairs. -/
noncomputable def secondStageFourthRimRemoved
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    Finset (Finset (Vertex n)) :=
  S.biUnion (fun i =>
    {secondStageFourthRimEdge n hn i,
     secondStageFourthRimTriangle n hn i})

/-- Exact membership in the family
    of removed faces. -/
theorem mem_secondStageFourthRimRemoved_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (u : Finset (Vertex n)) :
    u ∈ secondStageFourthRimRemoved n hn S ↔
      ∃ i ∈ S,
        u = secondStageFourthRimEdge n hn i ∨
        u = secondStageFourthRimTriangle n hn i := by
  classical
  unfold secondStageFourthRimRemoved
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, hu⟩
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hu
    exact ⟨i, hi, hu⟩
  · rintro ⟨i, hi, hu⟩
    refine ⟨i, hi, ?_⟩
    simpa only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] using hu

/-- No faces are removed by
    the empty index family. -/
theorem secondStageFourthRimRemoved_empty
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthRimRemoved n hn ∅ = ∅ := by
  classical
  simp [secondStageFourthRimRemoved]

/-- Adding an index adds exactly
    its edge and triangle to the
    family of removed faces. -/
theorem secondStageFourthRimRemoved_insert
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n) :
    secondStageFourthRimRemoved n hn
      (insert i S) =
    ({secondStageFourthRimEdge n hn i,
      secondStageFourthRimTriangle n hn i} :
        Finset (Finset (Vertex n))) ∪
      secondStageFourthRimRemoved n hn S := by
  classical
  simp [secondStageFourthRimRemoved]

/-- Removed rim faces are upward closed
    relative to the complex before
    the fourth-stage rim collapses. -/
theorem secondStageFourthRimRemoved_upward
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (s t : Finset (Vertex n))
    (hs : s ∈ secondStageFourthRimRemoved n hn S)
    (hst : s ⊆ t)
    (htface :
      (secondStageThirdCycleFinal n hn).IsFace
        (t : Set (Vertex n))) :
    t ∈ secondStageFourthRimRemoved n hn S := by
  classical
  obtain ⟨i, hi, hremoved⟩ :=
    (mem_secondStageFourthRimRemoved_iff
      n hn S s).mp hs
  have he_sub_s :
      secondStageFourthRimEdge n hn i ⊆ s := by
    rcases hremoved with rfl | rfl
    · exact Finset.Subset.rfl
    · exact secondStageFourthRimEdge_subset n hn i
  have he_sub_t :
      (secondStageFourthRimEdge n hn i :
        Set (Vertex n)) ⊆
      (t : Set (Vertex n)) := by
    intro x hx
    exact hst (he_sub_s hx)
  obtain ⟨_, _, _, _, _, hunique⟩ :=
    secondStageFourthRimEdge_final_pair n hn i
  have hcases :=
    hunique (t : Set (Vertex n))
      htface he_sub_t
  apply
    (mem_secondStageFourthRimRemoved_iff
      n hn S t).2
  refine ⟨i, hi, ?_⟩
  rcases hcases with hedge | htriangle
  · left
    exact Finset.coe_inj.mp hedge
  · right
    exact Finset.coe_inj.mp htriangle

/-- A face survives a selected family
    exactly when it was initially a
    face and has not been removed. -/
def secondStageFourthRimSurvives
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (u : Finset (Vertex n)) : Prop :=
  (secondStageThirdCycleFinal n hn).IsFace
    (u : Set (Vertex n)) ∧
  u ∉ secondStageFourthRimRemoved n hn S

/-- Surviving rim faces are
    downward closed. -/
theorem secondStageFourthRimSurvives_downward
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (t u : Finset (Vertex n))
    (hu : secondStageFourthRimSurvives
      n hn S u)
    (htu : t ⊆ u) :
    secondStageFourthRimSurvives
      n hn S t := by
  classical
  change
    (secondStageThirdCycleFinal n hn).IsFace
      (u : Set (Vertex n)) ∧
    u ∉ secondStageFourthRimRemoved n hn S
    at hu
  obtain ⟨huFace, huNotRemoved⟩ := hu
  change
    (secondStageThirdCycleFinal n hn).IsFace
      (t : Set (Vertex n)) ∧
    t ∉ secondStageFourthRimRemoved n hn S
  constructor
  · exact
      (secondStageThirdCycleFinal n hn).downward_closed
        (u : Set (Vertex n))
        (t : Set (Vertex n))
        (by
          intro x hx
          exact htu hx)
        huFace
  · intro htRemoved
    apply huNotRemoved
    exact
      secondStageFourthRimRemoved_upward
        n hn S t u
        htRemoved htu huFace

/-- The empty face is never removed
    by any fourth-stage rim pair. -/
theorem secondStageFourthRimRemoved_empty_not_mem
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    (∅ : Finset (Vertex n)) ∉
      secondStageFourthRimRemoved n hn S := by
  classical
  intro h
  obtain ⟨i, hi, hface⟩ :=
    (mem_secondStageFourthRimRemoved_iff
      n hn S ∅).mp h
  rcases hface with hedge | htriangle
  · have hc :=
      secondStageFourthRimEdge_card_two n hn i
    rw [← hedge] at hc
    simp at hc
  · have hc :=
      secondStageFourthRimTriangle_card_three n hn i
    rw [← htriangle] at hc
    simp at hc

/-- The empty face survives
    every indexed rim removal. -/
theorem secondStageFourthRimSurvives_empty
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    secondStageFourthRimSurvives
      n hn S ∅ := by
  classical
  unfold secondStageFourthRimSurvives
  constructor
  · simpa using
      (secondStageThirdCycleFinal n hn).empty_face
  · exact
      secondStageFourthRimRemoved_empty_not_mem
        n hn S

/-- The complex obtained after removing
    any finite collection of indexed
    fourth-stage rim collapse pairs. -/
noncomputable def secondStageFourthRimAfter
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    CutComplex n := by
  classical
  refine {
    IsFace := fun s =>
      secondStageFourthRimSurvives n hn S
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ s))
    empty_face := ?_
    downward_closed := ?_
  }
  · simpa using
      secondStageFourthRimSurvives_empty
        n hn S
  · intro s t hts hs
    change
      secondStageFourthRimSurvives n hn S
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
      secondStageFourthRimSurvives_downward
        n hn S
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ t))
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ s))
        hs hsubset

/-- Exact face characterization after
    any finite family of rim removals. -/
theorem secondStageFourthRimAfter_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (u : Finset (Vertex n)) :
    (secondStageFourthRimAfter n hn S).IsFace
      (u : Set (Vertex n)) ↔
    (secondStageThirdCycleFinal n hn).IsFace
      (u : Set (Vertex n)) ∧
    u ∉ secondStageFourthRimRemoved n hn S := by
  classical
  simp [
    secondStageFourthRimAfter,
    secondStageFourthRimSurvives
  ]

end MobiusTopology
