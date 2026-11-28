import MobiusTopology.SpokeTriangleClassification

/-!
# Adjusted edge geometry and generic collapse criterion
Theorems and proof bodies were transferred unchanged from the submitted
`RimCollapseCandidates_completed.lean`.
-/

namespace MobiusTopology

/-- Adjusted left edge: at index one,
    select the edge joining the center
    to the left rim neighbor. -/
noncomputable def secondStageFourthLeftEdgeAdjusted
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  if i.val = 1 then
    {secondStageFourthRimCenter n hn i,
     secondStageFourthRimLeft n hn i}
  else
    secondStageFourthLeftEdge n hn i

/-- The adjusted left edge is contained
    in its designated triangle. -/
theorem secondStageFourthLeftEdgeAdjusted_subset
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthLeftEdgeAdjusted n hn i ⊆
      secondStageFourthLeftTriangle n hn i := by
  classical
  by_cases hi : i.val = 1
  · have h :
        secondStageFourthLeftEdgeAdjusted n hn i =
          {secondStageFourthRimCenter n hn i,
           secondStageFourthRimLeft n hn i} := by
      simp [secondStageFourthLeftEdgeAdjusted, hi]
    rw [h]
    intro x hx
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hx
    rcases hx with rfl | rfl
    · simp [secondStageFourthLeftTriangle]
    · simp [secondStageFourthLeftTriangle]
  · simpa [secondStageFourthLeftEdgeAdjusted, hi]
      using secondStageFourthLeftEdge_subset n hn i

/-- Every adjusted left edge survives
    the first n fourth-stage collapses. -/
theorem secondStageFourthLeftEdgeAdjusted_isFace
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimAfter n hn Finset.univ).IsFace
      (secondStageFourthLeftEdgeAdjusted n hn i :
        Set (Vertex n)) := by
  exact
    (secondStageFourthRimAfter n hn Finset.univ).downward_closed
      (secondStageFourthLeftTriangle n hn i :
        Set (Vertex n))
      (secondStageFourthLeftEdgeAdjusted n hn i :
        Set (Vertex n))
      (by
        intro x hx
        exact
          secondStageFourthLeftEdgeAdjusted_subset
            n hn i hx)
      (secondStageFourthLeftTriangle_isFace_afterRim
        n hn i)

/-- Every adjusted right edge survives
    the first n fourth-stage collapses. -/
theorem secondStageFourthRightEdgeAdjusted_isFace
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimAfter n hn Finset.univ).IsFace
      (secondStageFourthRightEdgeAdjusted n hn i :
        Set (Vertex n)) := by
  exact
    (secondStageFourthRimAfter n hn Finset.univ).downward_closed
      (secondStageFourthRightTriangle n hn i :
        Set (Vertex n))
      (secondStageFourthRightEdgeAdjusted n hn i :
        Set (Vertex n))
      (by
        intro x hx
        exact
          secondStageFourthRightEdgeAdjusted_subset
            n hn i hx)
      (secondStageFourthRightTriangle_isFace_afterRim
        n hn i)

/-- Every adjusted left candidate edge
    contains exactly two vertices. -/
theorem secondStageFourthLeftEdgeAdjusted_card_two
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthLeftEdgeAdjusted n hn i).card = 2 := by
  classical
  by_cases hi : i.val = 1
  · have hne :
        secondStageFourthRimCenter n hn i ≠
          secondStageFourthRimLeft n hn i := by
      intro h
      have hv := congrArg Fin.val h
      rw [
        secondStageFourthRimCenter_val n hn i,
        secondStageFourthRimLeft_val n hn i
      ] at hv
      split_ifs at hv <;> omega
    simp only [
      secondStageFourthLeftEdgeAdjusted,
      ite_eq_left hi
    ]
    simp [hne]
  · have hne :
        secondStageFourthRimLeft n hn i ≠
          secondStageFourthSpokeVertex n hn i := by
      intro h
      have hm :
          secondStageFourthSpokeVertex n hn i ∈
            secondStageFourthRimTriangle n hn i := by
        rw [← h]
        simp [secondStageFourthRimTriangle]
      exact
        secondStageFourthSpoke_not_mem_rim
          n hn i hm
    simp only [
      secondStageFourthLeftEdgeAdjusted,
      ite_eq_right hi
    ]
    simp [secondStageFourthLeftEdge, hne]

/-- Every adjusted right candidate edge
    contains exactly two vertices. -/
theorem secondStageFourthRightEdgeAdjusted_card_two
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRightEdgeAdjusted n hn i).card = 2 := by
  classical
  by_cases hi : i.val = 0
  · have hne :
        secondStageFourthRimCenter n hn i ≠
          secondStageFourthRimRight n hn i := by
      intro h
      have hv := congrArg Fin.val h
      rw [
        secondStageFourthRimCenter_val n hn i,
        secondStageFourthRimRight_val n hn i
      ] at hv
      split_ifs at hv
    simp only [
      secondStageFourthRightEdgeAdjusted,
      ite_eq_left hi
    ]
    simp [hne]
  · have hne :
        secondStageFourthRimRight n hn i ≠
          secondStageFourthSpokeVertex n hn i := by
      intro h
      have hm :
          secondStageFourthSpokeVertex n hn i ∈
            secondStageFourthRimTriangle n hn i := by
        rw [← h]
        simp [secondStageFourthRimTriangle]
      exact
        secondStageFourthSpoke_not_mem_rim
          n hn i hm
    simp only [
      secondStageFourthRightEdgeAdjusted,
      ite_eq_right hi
    ]
    simp [secondStageFourthRightEdge, hne]

/-- A two-vertex edge contained in exactly
    one surviving spoke triangle determines
    an elementary collapse pair. -/
theorem secondStageFourth_free_of_unique_spoke
    (n : ℕ) (hn : n ≥ 4)
    (e t : Finset (Vertex n))
    (he : e.card = 2)
    (ht : t.card = 3)
    (htface :
      (secondStageFourthRimAfter n hn Finset.univ).IsFace
        (t : Set (Vertex n)))
    (hesub : e ⊆ t)
    (hunique :
      ∀ u ∈ secondStageFourthSpokeTriangles n hn,
        e ⊆ u → u = t) :
    IsElementaryCollapsePair n
      (secondStageFourthRimAfter n hn Finset.univ)
      e t := by
  classical
  let K := secondStageFourthRimAfter n hn Finset.univ
  have hne : e ≠ t := by
    intro h
    have hc := congrArg Finset.card h
    omega
  have hproper : e ⊂ t :=
    ssubset_of_subset_of_ne hesub hne
  have heface : K.IsFace (e : Set (Vertex n)) :=
    K.downward_closed
      (t : Set (Vertex n))
      (e : Set (Vertex n))
      (by
        intro x hx
        exact hesub hx)
      htface
  refine ⟨
    heface,
    htface,
    Finset.card_pos.mp (by omega),
    hproper,
    (by omega),
    ?_
  ⟩
  intro ρ hρ hρe
  by_cases hρeq :
      ρ = (e : Set (Vertex n))
  · exact Or.inl hρeq
  · right
    let u : Finset (Vertex n) :=
      Finset.univ.filter
        (fun x : Vertex n => x ∈ ρ)
    have hu_set :
        (u : Set (Vertex n)) = ρ := by
      ext x
      simp [u]
    have hρu : K.IsFace (u : Set (Vertex n)) := by
      rw [hu_set]
      exact hρ
    have heu : e ⊆ u := by
      intro x hx
      have hxρ : x ∈ ρ := hρe hx
      simp [u, hxρ]
    have hbase :
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)) := by
      have hfourth :=
        ((secondStageFourthRimAfter_isFace_iff
          n hn Finset.univ u).mp hρu).1
      exact
        ((secondStageThirdCycleFinal_isFace_iff
          n hn u).mp hfourth).1
    have hle : u.card ≤ 3 :=
      secondStagePathChain_card_le_three
        n hn u hbase
    have hge : 2 ≤ u.card := by
      have hc := Finset.card_le_card heu
      omega
    have hu3 : u.card = 3 := by
      by_contra hnot
      have htwo : u.card = 2 := by omega
      have heq : e = u :=
        Finset.eq_of_subset_of_card_le
          heu (by omega)
      apply hρeq
      calc
        ρ = (u : Set (Vertex n)) := hu_set.symm
        _ = (e : Set (Vertex n)) := by
          rw [← heq]
    have humem :
        u ∈ secondStageFourthSpokeTriangles n hn := by
      rw [secondStageFourthSpokeTriangles_eq_remaining
        n hn]
      exact
        (mem_secondStageFourthRimRemainingTriangles_iff
          n hn u).2
          ⟨hu3, hρu⟩
    have hut : u = t :=
      hunique u humem heu
    calc
      ρ = (u : Set (Vertex n)) := hu_set.symm
      _ = (t : Set (Vertex n)) :=
        congrArg
          (fun s : Finset (Vertex n) =>
            (s : Set (Vertex n))) hut

/-- It suffices to check uniqueness
    separately against all left and
    all right spoke triangles. -/
theorem secondStageFourth_spoke_unique_of_cases
    (n : ℕ) (hn : n ≥ 4)
    (e t : Finset (Vertex n))
    (hleft :
      ∀ j : Fin n,
        e ⊆ secondStageFourthLeftTriangle n hn j →
        secondStageFourthLeftTriangle n hn j = t)
    (hright :
      ∀ j : Fin n,
        e ⊆ secondStageFourthRightTriangle n hn j →
        secondStageFourthRightTriangle n hn j = t) :
    ∀ u ∈ secondStageFourthSpokeTriangles n hn,
      e ⊆ u → u = t := by
  classical
  intro u hu heu
  rcases
    (mem_secondStageFourthSpokeTriangles_iff
      n hn u).mp hu with
    ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hj] at heu ⊢
    exact hleft j heu
  · rw [hj] at heu ⊢
    exact hright j heu

end MobiusTopology
