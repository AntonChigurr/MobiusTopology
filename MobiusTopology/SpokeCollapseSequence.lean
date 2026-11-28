import MobiusTopology.SpokeRemovalComplex

/-!
# All spoke collapses and one-dimensional conclusion
Theorems and proof bodies were transferred unchanged from the submitted
`RimCollapseCandidates_completed.lean`.
-/

namespace MobiusTopology

/-- An unselected edge is never removed by another tagged pair. -/
theorem fourthSpokeEdge_not_removed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (hk : k ∉ S) :
    fourthSpokeEdge n hn k ∉ fourthSpokeRemoved n hn S := by
  intro h
  obtain ⟨l, hl, heq⟩ :=
    (mem_fourthSpokeRemoved_iff n hn S
      (fourthSpokeEdge n hn k)).mp h
  rcases heq with hedge | htriangle
  · have hkl : k = l := fourthSpokeEdge_injective n hn hedge
    exact hk (hkl ▸ hl)
  · have hc := congrArg Finset.card htriangle
    rw [fourthSpokeEdge_card_two n hn k,
      fourthSpokeTriangle_card_three n hn l] at hc
    omega

/-- An unselected triangle is never removed by another tagged pair. -/
theorem fourthSpokeTriangle_not_removed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (hk : k ∉ S) :
    fourthSpokeTriangle n hn k ∉ fourthSpokeRemoved n hn S := by
  intro h
  obtain ⟨l, hl, heq⟩ :=
    (mem_fourthSpokeRemoved_iff n hn S
      (fourthSpokeTriangle n hn k)).mp h
  rcases heq with hedge | htriangle
  · have hc := congrArg Finset.card hedge
    rw [fourthSpokeTriangle_card_three n hn k,
      fourthSpokeEdge_card_two n hn l] at hc
    omega
  · have hkl : k = l := fourthSpokeTriangle_injective n hn htriangle
    exact hk (hkl ▸ hl)

/-- An unselected edge survives in the intermediate complex. -/
theorem fourthSpokeEdge_isFace_after
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (hk : k ∉ S) :
    (fourthSpokeAfter n hn S).IsFace
      (fourthSpokeEdge n hn k : Set (Vertex n)) := by
  apply (fourthSpokeAfter_isFace_iff
    n hn S (fourthSpokeEdge n hn k)).2
  exact ⟨
    (fourthSpokePair_base n hn k).1,
    fourthSpokeEdge_not_removed n hn S k hk⟩

/-- An unselected triangle survives in the intermediate complex. -/
theorem fourthSpokeTriangle_isFace_after
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (hk : k ∉ S) :
    (fourthSpokeAfter n hn S).IsFace
      (fourthSpokeTriangle n hn k : Set (Vertex n)) := by
  apply (fourthSpokeAfter_isFace_iff
    n hn S (fourthSpokeTriangle n hn k)).2
  exact ⟨
    (fourthSpokePair_base n hn k).2.1,
    fourthSpokeTriangle_not_removed n hn S k hk⟩

/-- Every unselected pair remains free after an arbitrary set
    of preceding tagged spoke collapses. -/
theorem fourthSpokePair_after
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (hk : k ∉ S) :
    IsElementaryCollapsePair n
      (fourthSpokeAfter n hn S)
      (fourthSpokeEdge n hn k)
      (fourthSpokeTriangle n hn k) := by
  classical
  have hsub :
      ∀ s : Set (Vertex n),
        (fourthSpokeAfter n hn S).IsFace s →
        (secondStageFourthRimAfter n hn Finset.univ).IsFace s := by
    intro s hs
    let u : Finset (Vertex n) :=
      Finset.univ.filter (fun x : Vertex n => x ∈ s)
    have hu : (u : Set (Vertex n)) = s := by
      ext x
      simp [u]
    have hf : (fourthSpokeAfter n hn S).IsFace
        (u : Set (Vertex n)) := by
      rw [hu]
      exact hs
    have hb := ((fourthSpokeAfter_isFace_iff n hn S u).mp hf).1
    rw [hu] at hb
    exact hb
  exact elementaryCollapsePair_of_face_inclusion
    n
    (secondStageFourthRimAfter n hn Finset.univ)
    (fourthSpokeAfter n hn S)
    (fourthSpokeEdge n hn k)
    (fourthSpokeTriangle n hn k)
    (fourthSpokePair_base n hn k)
    hsub
    (fourthSpokeEdge_isFace_after n hn S k hk)
    (fourthSpokeTriangle_isFace_after n hn S k hk)

/-- Extensionality for the finite-face representation of a complex. -/
private theorem fourthSpoke_complex_ext
    {n : ℕ} (K L : CutComplex n)
    (h : ∀ s : Set (Vertex n), K.IsFace s ↔ L.IsFace s) :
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

/-- Before any spoke removals we have the post-rim complex. -/
theorem fourthSpokeAfter_empty_eq
    (n : ℕ) (hn : n ≥ 4) :
    fourthSpokeAfter n hn ∅ =
      secondStageFourthRimAfter n hn Finset.univ := by
  classical
  apply fourthSpoke_complex_ext
  intro s
  let u : Finset (Vertex n) :=
    Finset.univ.filter (fun x : Vertex n => x ∈ s)
  have hu : (u : Set (Vertex n)) = s := by
    ext x
    simp [u]
  rw [← hu]
  simpa [fourthSpokeRemoved_empty n hn] using
    (fourthSpokeAfter_isFace_iff n hn ∅ u)

/-- Adding a tag removes exactly the edge and triangle of that tag. -/
theorem fourthSpokeAfter_insert_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (u : Finset (Vertex n)) :
    (fourthSpokeAfter n hn (insert k S)).IsFace
      (u : Set (Vertex n)) ↔
    (fourthSpokeAfter n hn S).IsFace
      (u : Set (Vertex n)) ∧
    u ≠ fourthSpokeEdge n hn k ∧
    u ≠ fourthSpokeTriangle n hn k := by
  classical
  rw [fourthSpokeAfter_isFace_iff n hn (insert k S) u]
  rw [fourthSpokeAfter_isFace_iff n hn S u]
  rw [fourthSpokeRemoved_insert]
  simp only [Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, not_or]
  tauto

/-- Adding an unused tag is definitionally the next elementary collapse. -/
theorem fourthSpokeAfter_insert_eq_collapsed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (hk : k ∉ S) :
    fourthSpokeAfter n hn (insert k S) =
      collapsedComplex n
        (fourthSpokeAfter n hn S)
        (fourthSpokeEdge n hn k)
        (fourthSpokeTriangle n hn k)
        (fourthSpokePair_after n hn S k hk) := by
  classical
  apply fourthSpoke_complex_ext
  intro s
  let u : Finset (Vertex n) :=
    Finset.univ.filter (fun x : Vertex n => x ∈ s)
  have hu : (u : Set (Vertex n)) = s := by
    ext x
    simp [u]
  have hstep := fourthSpokeAfter_insert_isFace_iff n hn S k u
  have hcollapsed :
      (collapsedComplex n
        (fourthSpokeAfter n hn S)
        (fourthSpokeEdge n hn k)
        (fourthSpokeTriangle n hn k)
        (fourthSpokePair_after n hn S k hk)).IsFace
          (u : Set (Vertex n)) ↔
      (fourthSpokeAfter n hn S).IsFace
          (u : Set (Vertex n)) ∧
      u ≠ fourthSpokeEdge n hn k ∧
      u ≠ fourthSpokeTriangle n hn k := by
    change
      ((fourthSpokeAfter n hn S).IsFace
        (u : Set (Vertex n)) ∧
        (u : Set (Vertex n)) ≠
          (fourthSpokeEdge n hn k : Set (Vertex n)) ∧
        (u : Set (Vertex n)) ≠
          (fourthSpokeTriangle n hn k : Set (Vertex n))) ↔ _
    simp only [ne_eq, Finset.coe_inj]
  rw [← hu]
  exact hstep.trans hcollapsed.symm

/-- Each new unused index gives one elementary collapse. -/
theorem fourthSpoke_one_step
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (hk : k ∉ S) :
    OneStepCollapse n
      (fourthSpokeAfter n hn S)
      (fourthSpokeAfter n hn (insert k S)) := by
  classical
  refine ⟨fourthSpokeEdge n hn k,
    fourthSpokeTriangle n hn k,
    fourthSpokePair_after n hn S k hk, ?_⟩
  exact (fourthSpokeAfter_insert_eq_collapsed n hn S k hk).symm

/-- Every subset of the 2n spoke pairs can be removed in a chain. -/
theorem fourthSpoke_chain_to
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n)) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStageFourthRimAfter n hn Finset.univ)
      (fourthSpokeAfter n hn S) := by
  classical
  have hchain :
      ∀ T : Finset (fourthSpokeIndex n),
        Relation.ReflTransGen (OneStepCollapse n)
          (secondStageFourthRimAfter n hn Finset.univ)
          (fourthSpokeAfter n hn T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        rw [fourthSpokeAfter_empty_eq n hn]
    | @insert k T hnot ih =>
        exact Relation.ReflTransGen.tail ih
          (fourthSpoke_one_step n hn T k hnot)
  exact hchain S

/-- The entire left and right spoke family can be collapsed. -/
theorem fourthSpoke_full_chain
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStageFourthRimAfter n hn Finset.univ)
      (fourthSpokeAfter n hn Finset.univ) := by
  exact fourthSpoke_chain_to n hn Finset.univ

/-- There are exactly 2n tagged spoke collapse pairs. -/
theorem fourthSpokeIndex_univ_card
    (n : ℕ) :
    (Finset.univ : Finset (fourthSpokeIndex n)).card = 2 * n := by
  simp [fourthSpokeIndex]
  omega

/-- The third-cycle complex collapses through both fourth-stage families. -/
theorem fourthSpoke_chain_from_third
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStageThirdCycleFinal n hn)
      (fourthSpokeAfter n hn Finset.univ) := by
  exact Relation.ReflTransGen.trans
    (secondStageFourthRim_full_chain n hn)
    (fourthSpoke_full_chain n hn)

/-- No triangle remains after the complete spoke collapse chain. -/
theorem fourthSpokeAfter_full_no_triangles
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hc : u.card = 3) :
    ¬ (fourthSpokeAfter n hn Finset.univ).IsFace
      (u : Set (Vertex n)) := by
  intro hf
  obtain ⟨hbase, hnot⟩ :=
    (fourthSpokeAfter_isFace_iff n hn Finset.univ u).mp hf
  have hrem : u ∈ secondStageFourthRimRemainingTriangles n hn :=
    (mem_secondStageFourthRimRemainingTriangles_iff n hn u).2
      ⟨hc, hbase⟩
  have hspoke : u ∈ secondStageFourthSpokeTriangles n hn := by
    rw [secondStageFourthSpokeTriangles_eq_remaining n hn]
    exact hrem
  rcases (mem_secondStageFourthSpokeTriangles_iff n hn u).mp hspoke with
    ⟨i, hi⟩ | ⟨i, hi⟩
  · have hremoved : u ∈ fourthSpokeRemoved n hn Finset.univ :=
      (mem_fourthSpokeRemoved_iff n hn Finset.univ u).2
        ⟨Sum.inl i, Finset.mem_univ _, Or.inr hi⟩
    exact hnot hremoved
  · have hremoved : u ∈ fourthSpokeRemoved n hn Finset.univ :=
      (mem_fourthSpokeRemoved_iff n hn Finset.univ u).2
        ⟨Sum.inr i, Finset.mem_univ _, Or.inr hi⟩
    exact hnot hremoved

/-- Every face of the final complex has at most two vertices. -/
theorem fourthSpokeAfter_full_card_le_two
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hu : (fourthSpokeAfter n hn Finset.univ).IsFace
      (u : Set (Vertex n))) :
    u.card ≤ 2 := by
  have hbase :
      (secondStageFourthRimAfter n hn Finset.univ).IsFace
        (u : Set (Vertex n)) :=
    ((fourthSpokeAfter_isFace_iff n hn Finset.univ u).mp hu).1
  have hthird :
      (secondStageThirdCycleFinal n hn).IsFace
        (u : Set (Vertex n)) :=
    ((secondStageFourthRimAfter_isFace_iff n hn Finset.univ u).mp hbase).1
  have hpath :
      (secondStagePathChain n hn n).IsFace
        (u : Set (Vertex n)) :=
    ((secondStageThirdCycleFinal_isFace_iff n hn u).mp hthird).1
  have hbound : u.card ≤ 3 :=
    secondStagePathChain_card_le_three n hn u hpath
  by_contra hle
  have hc : u.card = 3 := by omega
  exact fourthSpokeAfter_full_no_triangles n hn u hc hu

/-- The complete fourth-stage reduction: a finite collapse chain
    to a complex whose faces have at most two vertices. -/
theorem fourthStage_complete
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStageThirdCycleFinal n hn)
      (fourthSpokeAfter n hn Finset.univ) ∧
    (∀ u : Finset (Vertex n),
      (fourthSpokeAfter n hn Finset.univ).IsFace
        (u : Set (Vertex n)) →
      u.card ≤ 2) := by
  constructor
  · exact fourthSpoke_chain_from_third n hn
  · intro u hu
    exact fourthSpokeAfter_full_card_le_two n hn u hu

end MobiusTopology
