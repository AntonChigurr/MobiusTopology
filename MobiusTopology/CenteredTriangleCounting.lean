import MobiusTopology.CenteredTriangleGeometry

/-!
# Counting centered triangles by used and unused centers

Extracted from `SecondStageCollapses.lean` lines 1971-2315.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- The two removed triangle families
    contain exactly 2n distinct triangles. -/
theorem secondStageAllRemovedTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (canonicalTriangles n hn ∪
      secondStageRemovedTriangles n hn).card =
        2 * n := by
  classical
  rw [
    Finset.card_union_of_disjoint
      (canonicalTriangles_disjoint_secondStageRemovedTriangles
        n hn)
  ]
  rw [
    canonicalTriangles_card n hn,
    secondStageRemovedTriangles_card n hn
  ]
  omega

/-- Both removed triangle families have
    the same indexed center. -/
theorem secondStagePathTriangle_centered_at_index
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStagePathTriangle n hn i ∈
      mobiusCenteredTriples n
        (squareIndexVertex n hn (i.val + 1)) := by
  have hc :
      squareRotation n hn i
        (⟨1, by omega⟩ : Vertex n) =
      squareIndexVertex n hn (i.val + 1) := by
    have h1 :
        (⟨1, by omega⟩ : Vertex n) =
          squareIndexVertex n hn 1 := by
      apply Fin.ext
      change 1 = 1 % (2 * n)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [h1]
    rw [squareRotation_index_vertex n hn i 1]
  rw [← hc]
  exact secondStagePathTriangle_centered n hn i

/-- The indexed centers of the removed
    triangle families are pairwise distinct. -/
theorem secondStageCenterIndex_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (fun i : Fin n =>
        squareIndexVertex n hn (i.val + 1)) := by
  intro i j hij
  have hi :
      (squareIndexVertex n hn
        (i.val + 1)).val = i.val + 1 := by
    change (i.val + 1) % (2 * n) = i.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hj :
      (squareIndexVertex n hn
        (j.val + 1)).val = j.val + 1 := by
    change (j.val + 1) % (2 * n) = j.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hv := congrArg Fin.val hij
  rw [hi, hj] at hv
  apply Fin.ext
  omega

/-- Exactly the two indexed triangles
    are removed at the center i + 1. -/
theorem secondStageCenteredRemoved_eq_pair
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageCenteredRemoved n hn
        (squareIndexVertex n hn (i.val + 1)) =
      {triangleAt n hn i,
       secondStagePathTriangle n hn i} := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨hcenter, hremoved⟩ :=
      Finset.mem_inter.mp hu
    rcases Finset.mem_union.mp hremoved with
      hc | hp
    · unfold canonicalTriangles at hc
      obtain ⟨j, _, rfl⟩ :=
        Finset.mem_image.mp hc
      have hcentereq :
          squareIndexVertex n hn (i.val + 1) =
            squareIndexVertex n hn (j.val + 1) :=
        mobiusCenteredTriple_unique_center
          n hn
          (squareIndexVertex n hn (i.val + 1))
          (squareIndexVertex n hn (j.val + 1))
          (triangleAt n hn j)
          hcenter
          (triangleAt_centered n hn j)
      have hij : i = j :=
        (secondStageCenterIndex_injective n hn)
          hcentereq
      subst j
      simp
    · unfold secondStageRemovedTriangles at hp
      obtain ⟨j, _, rfl⟩ :=
        Finset.mem_image.mp hp
      have hcentereq :
          squareIndexVertex n hn (i.val + 1) =
            squareIndexVertex n hn (j.val + 1) :=
        mobiusCenteredTriple_unique_center
          n hn
          (squareIndexVertex n hn (i.val + 1))
          (squareIndexVertex n hn (j.val + 1))
          (secondStagePathTriangle n hn j)
          hcenter
          (secondStagePathTriangle_centered_at_index
            n hn j)
      have hij : i = j :=
        (secondStageCenterIndex_injective n hn)
          hcentereq
      subst j
      simp
  · intro hu
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hu
    rcases hu with h | h
    · subst u
      apply Finset.mem_inter.mpr
      constructor
      · exact triangleAt_centered n hn i
      · apply Finset.mem_union.mpr
        left
        unfold canonicalTriangles
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_univ i, rfl⟩
    · subst u
      apply Finset.mem_inter.mpr
      constructor
      · exact
          secondStagePathTriangle_centered_at_index
            n hn i
      · apply Finset.mem_union.mpr
        right
        unfold secondStageRemovedTriangles
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_univ i, rfl⟩

/-- Exactly two triangles are removed
    at every indexed center. -/
theorem secondStageCenteredRemoved_card_two
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageCenteredRemoved n hn
      (squareIndexVertex n hn (i.val + 1))).card =
        2 := by
  rw [secondStageCenteredRemoved_eq_pair n hn i]
  have hne :=
    triangleAt_ne_secondStagePathTriangle
      n hn i i
  simp [hne]

/-- Exactly one triangle remains
    at every indexed center. -/
theorem secondStageCenteredRemaining_card_one
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageCenteredRemaining n hn
      (squareIndexVertex n hn (i.val + 1))).card =
        1 := by
  have hsum :=
    secondStageCentered_card_add_removed
      n hn
      (squareIndexVertex n hn (i.val + 1))
  rw [secondStageCenteredRemoved_card_two n hn i]
    at hsum
  omega

/-- Centers affected by the two removed
    triangle families. -/
noncomputable def secondStageUsedCenters
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Vertex n) :=
  (Finset.univ : Finset (Fin n)).image
    (fun i =>
      squareIndexVertex n hn (i.val + 1))

/-- No triangles have been removed
    at a center outside the indexed family. -/
theorem secondStageCenteredRemoved_eq_empty
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (hv : v ∉ secondStageUsedCenters n hn) :
    secondStageCenteredRemoved n hn v = ∅ := by
  classical
  have hvIndex (i : Fin n) :
      v ≠ squareIndexVertex n hn (i.val + 1) := by
    intro h
    apply hv
    unfold secondStageUsedCenters
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, h.symm⟩
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨hcenter, hremoved⟩ :=
    Finset.mem_inter.mp hu
  rcases Finset.mem_union.mp hremoved with hc | hp
  · unfold canonicalTriangles at hc
    obtain ⟨i, _, rfl⟩ :=
      Finset.mem_image.mp hc
    have hcenterEq :
        v =
          squareIndexVertex n hn (i.val + 1) :=
      mobiusCenteredTriple_unique_center
        n hn
        v
        (squareIndexVertex n hn (i.val + 1))
        (triangleAt n hn i)
        hcenter
        (triangleAt_centered n hn i)
    exact hvIndex i hcenterEq
  · unfold secondStageRemovedTriangles at hp
    obtain ⟨i, _, rfl⟩ :=
      Finset.mem_image.mp hp
    have hcenterEq :
        v =
          squareIndexVertex n hn (i.val + 1) :=
      mobiusCenteredTriple_unique_center
        n hn
        v
        (squareIndexVertex n hn (i.val + 1))
        (secondStagePathTriangle n hn i)
        hcenter
        (secondStagePathTriangle_centered_at_index
          n hn i)
    exact hvIndex i hcenterEq

/-- All three original triangles remain
    at every unaffected center. -/
theorem secondStageCenteredRemaining_card_three
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (hv : v ∉ secondStageUsedCenters n hn) :
    (secondStageCenteredRemaining n hn v).card =
      3 := by
  have hzero :=
    secondStageCenteredRemoved_eq_empty
      n hn v hv
  have hsum :=
    secondStageCentered_card_add_removed
      n hn v
  rw [hzero] at hsum
  simpa using hsum

/-- Exactly n centers are affected
    by the removed triangle families. -/
theorem secondStageUsedCenters_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageUsedCenters n hn).card = n := by
  classical
  unfold secondStageUsedCenters
  rw [Finset.card_image_of_injective
    (Finset.univ : Finset (Fin n))
    (secondStageCenterIndex_injective n hn)]
  simp

/-- Exactly n centers remain unaffected
    by the two removed triangle families. -/
theorem secondStageUnusedCenters_card
    (n : ℕ) (hn : n ≥ 4) :
    ((Finset.univ : Finset (Vertex n)) \
      secondStageUsedCenters n hn).card = n := by
  classical
  have hsub :
      secondStageUsedCenters n hn ⊆
        (Finset.univ : Finset (Vertex n)) :=
    Finset.subset_univ _
  have hcount :=
    Finset.card_sdiff_add_card_eq_card hsub
  rw [secondStageUsedCenters_card n hn] at hcount
  simp only [
    Finset.card_univ,
    Fintype.card_fin
  ] at hcount
  omega

/-- At an affected center, the remaining
    triangles are precisely the original
    centered triples minus the two
    indexed removed triangles. -/
theorem secondStageCenteredRemaining_used_eq
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageCenteredRemaining n hn
        (squareIndexVertex n hn (i.val + 1)) =
      mobiusCenteredTriples n
        (squareIndexVertex n hn (i.val + 1)) \
        ({triangleAt n hn i,
          secondStagePathTriangle n hn i}
          : Finset (Finset (Vertex n))) := by
  classical
  let v : Vertex n :=
    squareIndexVertex n hn (i.val + 1)
  change secondStageCenteredRemaining n hn v = _
  rw [secondStageCenteredRemaining_eq_sdiff n hn v]
  have hrem :=
    secondStageCenteredRemoved_eq_pair n hn i
  change
    (mobiusCenteredTriples n v ∩
      (canonicalTriangles n hn ∪
        secondStageRemovedTriangles n hn)) =
      ({triangleAt n hn i,
        secondStagePathTriangle n hn i}
        : Finset (Finset (Vertex n))) at hrem
  ext u
  have hiff :=
    congrArg
      (fun S : Finset (Finset (Vertex n)) =>
        u ∈ S) hrem
  simp only [Finset.mem_inter] at hiff
  simp only [Finset.mem_sdiff]
  tauto

/-- At an unaffected center, all three
    original centered triples remain. -/
theorem secondStageCenteredRemaining_unused_eq
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (hv : v ∉ secondStageUsedCenters n hn) :
    secondStageCenteredRemaining n hn v =
      mobiusCenteredTriples n v := by
  classical
  rw [secondStageCenteredRemaining_eq_sdiff n hn v]
  apply Finset.Subset.antisymm
  · exact Finset.sdiff_subset
  · intro u hu
    apply Finset.mem_sdiff.mpr
    refine ⟨hu, ?_⟩
    intro hremoved
    have hmem :
        u ∈ secondStageCenteredRemoved n hn v := by
      exact Finset.mem_inter.mpr
        ⟨hu, hremoved⟩
    rw [secondStageCenteredRemoved_eq_empty
      n hn v hv] at hmem
    simp at hmem

end MobiusTopology
