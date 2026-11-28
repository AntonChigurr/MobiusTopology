import MobiusTopology.SpokeEdgeUniqueness

/-!
# Tagged spoke pairs and intermediate removed-face complexes
Theorems and proof bodies were transferred unchanged from the submitted
`RimCollapseCandidates_completed.lean`.
-/

namespace MobiusTopology

/-- A tag selects either a left or a right spoke collapse. -/
abbrev fourthSpokeIndex (n : ℕ) := Sum (Fin n) (Fin n)

/-- Selected free edge for a tagged spoke collapse. -/
noncomputable def fourthSpokeEdge
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) : Finset (Vertex n) :=
  match k with
  | .inl i => secondStageFourthLeftEdgeAdjusted n hn i
  | .inr i => secondStageFourthRightEdgeAdjusted n hn i

/-- Selected coface for a tagged spoke collapse. -/
noncomputable def fourthSpokeTriangle
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) : Finset (Vertex n) :=
  match k with
  | .inl i => secondStageFourthLeftTriangle n hn i
  | .inr i => secondStageFourthRightTriangle n hn i

/-- Every tagged free edge has exactly two vertices. -/
theorem fourthSpokeEdge_card_two
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) :
    (fourthSpokeEdge n hn k).card = 2 := by
  cases k with
  | inl i => exact secondStageFourthLeftEdgeAdjusted_card_two n hn i
  | inr i => exact secondStageFourthRightEdgeAdjusted_card_two n hn i

/-- Every tagged triangle has exactly three vertices. -/
theorem fourthSpokeTriangle_card_three
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) :
    (fourthSpokeTriangle n hn k).card = 3 := by
  cases k with
  | inl i =>
      exact mobiusCenteredTriple_card_three n hn
        (secondStageFourthRimCenter n hn i)
        (secondStageFourthLeftTriangle n hn i)
        (secondStageFourthLeftTriangle_centered n hn i)
  | inr i =>
      exact mobiusCenteredTriple_card_three n hn
        (secondStageFourthRimCenter n hn i)
        (secondStageFourthRightTriangle n hn i)
        (secondStageFourthRightTriangle_centered n hn i)

/-- The tagged free edge is contained in its triangle. -/
theorem fourthSpokeEdge_subset
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) :
    fourthSpokeEdge n hn k ⊆ fourthSpokeTriangle n hn k := by
  cases k with
  | inl i => exact secondStageFourthLeftEdgeAdjusted_subset n hn i
  | inr i => exact secondStageFourthRightEdgeAdjusted_subset n hn i

/-- Every tagged triangle belongs to the two-family classification. -/
theorem fourthSpokeTriangle_mem
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) :
    fourthSpokeTriangle n hn k ∈
      secondStageFourthSpokeTriangles n hn := by
  classical
  cases k with
  | inl i =>
      apply (mem_secondStageFourthSpokeTriangles_iff n hn _).2
      exact Or.inl ⟨i, rfl⟩
  | inr i =>
      apply (mem_secondStageFourthSpokeTriangles_iff n hn _).2
      exact Or.inr ⟨i, rfl⟩

/-- Every tagged pair is free in the post-rim complex. -/
theorem fourthSpokePair_base
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) :
    IsElementaryCollapsePair n
      (secondStageFourthRimAfter n hn Finset.univ)
      (fourthSpokeEdge n hn k)
      (fourthSpokeTriangle n hn k) := by
  cases k with
  | inl i => exact fourthSpoke_left_final_pair n hn i
  | inr i => exact fourthSpoke_right_final_pair n hn i

/-- A tagged edge occurs only in its tagged triangle
    among the complete remaining triangle family. -/
theorem fourthSpokeEdge_unique
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) :
    ∀ u ∈ secondStageFourthSpokeTriangles n hn,
      fourthSpokeEdge n hn k ⊆ u →
      u = fourthSpokeTriangle n hn k := by
  cases k with
  | inl i => exact fourthSpoke_leftEdge_unique n hn i
  | inr i => exact fourthSpoke_rightEdge_unique n hn i

/-- Different tags select different triangles. -/
theorem fourthSpokeTriangle_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective (fourthSpokeTriangle n hn) := by
  classical
  intro k l hkl
  cases k with
  | inl i =>
      cases l with
      | inl j =>
          change secondStageFourthLeftTriangle n hn i =
            secondStageFourthLeftTriangle n hn j at hkl
          have hij : i = j :=
            secondStageFourthLeftTriangle_injective n hn hkl
          cases hij
          rfl
      | inr j =>
          change secondStageFourthLeftTriangle n hn i =
            secondStageFourthRightTriangle n hn j at hkl
          exfalso
          have hL : secondStageFourthLeftTriangle n hn i ∈
              Finset.univ.image (secondStageFourthLeftTriangle n hn) :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          have hR : secondStageFourthLeftTriangle n hn i ∈
              Finset.univ.image (secondStageFourthRightTriangle n hn) := by
            rw [hkl]
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          exact (Finset.disjoint_left.mp
            (secondStageFourthLeftRightTriangles_disjoint n hn)) hL hR
  | inr i =>
      cases l with
      | inl j =>
          change secondStageFourthRightTriangle n hn i =
            secondStageFourthLeftTriangle n hn j at hkl
          exfalso
          have hR : secondStageFourthRightTriangle n hn i ∈
              Finset.univ.image (secondStageFourthRightTriangle n hn) :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          have hL : secondStageFourthRightTriangle n hn i ∈
              Finset.univ.image (secondStageFourthLeftTriangle n hn) := by
            rw [hkl]
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          exact (Finset.disjoint_left.mp
            (secondStageFourthLeftRightTriangles_disjoint n hn)) hL hR
      | inr j =>
          change secondStageFourthRightTriangle n hn i =
            secondStageFourthRightTriangle n hn j at hkl
          have hij : i = j :=
            secondStageFourthRightTriangle_injective n hn hkl
          cases hij
          rfl

/-- Different tags also select different free edges.
    This follows from uniqueness of the containing triangle. -/
theorem fourthSpokeEdge_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective (fourthSpokeEdge n hn) := by
  intro k l hkl
  have hsub : fourthSpokeEdge n hn k ⊆
      fourthSpokeTriangle n hn l := by
    rw [hkl]
    exact fourthSpokeEdge_subset n hn l
  have htri : fourthSpokeTriangle n hn l =
      fourthSpokeTriangle n hn k :=
    fourthSpokeEdge_unique n hn k
      (fourthSpokeTriangle n hn l)
      (fourthSpokeTriangle_mem n hn l) hsub
  exact fourthSpokeTriangle_injective n hn htri.symm

/-- The two faces deleted by each selected tagged pair. -/
noncomputable def fourthSpokeRemoved
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n)) :
    Finset (Finset (Vertex n)) :=
  S.biUnion (fun k =>
    {fourthSpokeEdge n hn k, fourthSpokeTriangle n hn k})

/-- Membership in the deleted-face family. -/
theorem mem_fourthSpokeRemoved_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (u : Finset (Vertex n)) :
    u ∈ fourthSpokeRemoved n hn S ↔
      ∃ k ∈ S,
        u = fourthSpokeEdge n hn k ∨
        u = fourthSpokeTriangle n hn k := by
  classical
  unfold fourthSpokeRemoved
  rw [Finset.mem_biUnion]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Nothing is deleted for the empty set of tags. -/
theorem fourthSpokeRemoved_empty
    (n : ℕ) (hn : n ≥ 4) :
    fourthSpokeRemoved n hn ∅ = ∅ := by
  classical
  simp [fourthSpokeRemoved]

/-- Adding a tag adds exactly its two faces. -/
theorem fourthSpokeRemoved_insert
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n) :
    fourthSpokeRemoved n hn (insert k S) =
      ({fourthSpokeEdge n hn k, fourthSpokeTriangle n hn k} :
          Finset (Finset (Vertex n))) ∪
      fourthSpokeRemoved n hn S := by
  classical
  simp [fourthSpokeRemoved]

/-- Deleted faces are upward closed within the post-rim complex. -/
theorem fourthSpokeRemoved_upward
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (s t : Finset (Vertex n))
    (hs : s ∈ fourthSpokeRemoved n hn S)
    (hst : s ⊆ t)
    (ht : (secondStageFourthRimAfter n hn Finset.univ).IsFace
      (t : Set (Vertex n))) :
    t ∈ fourthSpokeRemoved n hn S := by
  classical
  obtain ⟨k, hk, hcase⟩ :=
    (mem_fourthSpokeRemoved_iff n hn S s).mp hs
  have hsub : fourthSpokeEdge n hn k ⊆ s := by
    rcases hcase with he | htri
    · rw [he]
    · rw [htri]
      exact fourthSpokeEdge_subset n hn k
  have hset : (fourthSpokeEdge n hn k : Set (Vertex n)) ⊆
      (t : Set (Vertex n)) := by
    intro x hx
    exact hst (hsub hx)
  obtain ⟨_, _, _, _, _, hunique⟩ := fourthSpokePair_base n hn k
  rcases hunique (t : Set (Vertex n)) ht hset with he | htri
  · exact (mem_fourthSpokeRemoved_iff n hn S t).2
      ⟨k, hk, Or.inl (Finset.coe_inj.mp he)⟩
  · exact (mem_fourthSpokeRemoved_iff n hn S t).2
      ⟨k, hk, Or.inr (Finset.coe_inj.mp htri)⟩

/-- No chosen pair deletes the empty face. -/
theorem fourthSpokeRemoved_empty_not_mem
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n)) :
    (∅ : Finset (Vertex n)) ∉ fourthSpokeRemoved n hn S := by
  intro h
  obtain ⟨k, _, hcase⟩ :=
    (mem_fourthSpokeRemoved_iff n hn S ∅).mp h
  rcases hcase with he | htri
  · have hc := fourthSpokeEdge_card_two n hn k
    rw [← he] at hc
    simp at hc
  · have hc := fourthSpokeTriangle_card_three n hn k
    rw [← htri] at hc
    simp at hc

/-- Face predicate after deleting arbitrary tagged spoke pairs. -/
def fourthSpokeSurvives
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (u : Finset (Vertex n)) : Prop :=
  (secondStageFourthRimAfter n hn Finset.univ).IsFace
    (u : Set (Vertex n)) ∧
  u ∉ fourthSpokeRemoved n hn S

/-- The surviving face family is downward closed. -/
theorem fourthSpokeSurvives_downward
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (t u : Finset (Vertex n))
    (hu : fourthSpokeSurvives n hn S u)
    (htu : t ⊆ u) :
    fourthSpokeSurvives n hn S t := by
  change
    (secondStageFourthRimAfter n hn Finset.univ).IsFace
        (u : Set (Vertex n)) ∧
    u ∉ fourthSpokeRemoved n hn S at hu
  obtain ⟨huFace, huNotRemoved⟩ := hu
  change
    (secondStageFourthRimAfter n hn Finset.univ).IsFace
        (t : Set (Vertex n)) ∧
    t ∉ fourthSpokeRemoved n hn S
  constructor
  · exact (secondStageFourthRimAfter n hn Finset.univ).downward_closed
      (u : Set (Vertex n)) (t : Set (Vertex n))
      (by intro x hx; exact htu hx) huFace
  · intro htRemoved
    exact huNotRemoved (fourthSpokeRemoved_upward
      n hn S t u htRemoved htu huFace)

/-- The empty face always survives. -/
theorem fourthSpokeSurvives_empty
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n)) :
    fourthSpokeSurvives n hn S ∅ := by
  classical
  unfold fourthSpokeSurvives
  constructor
  · simpa using (secondStageFourthRimAfter n hn Finset.univ).empty_face
  · exact fourthSpokeRemoved_empty_not_mem n hn S

/-- The actual intermediate complex after any tagged removals. -/
noncomputable def fourthSpokeAfter
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n)) : CutComplex n := by
  classical
  refine {
    IsFace := fun s => fourthSpokeSurvives n hn S
      (Finset.univ.filter (fun x : Vertex n => x ∈ s))
    empty_face := ?_
    downward_closed := ?_
  }
  · simpa using fourthSpokeSurvives_empty n hn S
  · intro s t hts hs
    have hsubset :
        (Finset.univ.filter (fun x : Vertex n => x ∈ t)) ⊆
        (Finset.univ.filter (fun x : Vertex n => x ∈ s)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        at hx ⊢
      exact hts hx
    exact fourthSpokeSurvives_downward n hn S
      (Finset.univ.filter (fun x : Vertex n => x ∈ t))
      (Finset.univ.filter (fun x : Vertex n => x ∈ s))
      hs hsubset

/-- Exact face test for the intermediate complex. -/
theorem fourthSpokeAfter_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (u : Finset (Vertex n)) :
    (fourthSpokeAfter n hn S).IsFace (u : Set (Vertex n)) ↔
      (secondStageFourthRimAfter n hn Finset.univ).IsFace
        (u : Set (Vertex n)) ∧
      u ∉ fourthSpokeRemoved n hn S := by
  classical
  simp [fourthSpokeAfter, fourthSpokeSurvives]

end MobiusTopology
