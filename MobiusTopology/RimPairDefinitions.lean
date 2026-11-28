import MobiusTopology.RimFirstCollapse

/-!
# Geometry and definitions of the first rim free pairs
Theorems and proof bodies were transferred unchanged from the submitted
`RimCollapseCandidates_completed.lean`.
-/

namespace MobiusTopology

/-- Centers for the first family of
    fourth-stage collapse candidates:
    0, n+1, ..., 2n-1. -/
noncomputable def secondStageFourthRimCenter
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Vertex n :=
  squareIndexVertex n hn
    (if i.val = 0 then 0 else n + i.val)

/-- Left rim neighbor of a candidate center. -/
noncomputable def secondStageFourthRimLeft
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Vertex n :=
  squareIndexVertex n hn
    (if i.val = 0 then 2 * n - 1
     else n + i.val - 1)

/-- Right rim neighbor of a candidate center. -/
noncomputable def secondStageFourthRimRight
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Vertex n :=
  squareIndexVertex n hn
    (if i.val = 0 then 1
     else n + i.val + 1)

/-- Indexed candidate edge. -/
noncomputable def secondStageFourthRimEdge
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {secondStageFourthRimRight n hn i,
   secondStageFourthRimLeft n hn i}

/-- Indexed candidate triangle. -/
noncomputable def secondStageFourthRimTriangle
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {secondStageFourthRimCenter n hn i,
   secondStageFourthRimRight n hn i,
   secondStageFourthRimLeft n hn i}

/-- Complete indexed candidate family. -/
noncomputable def secondStageFourthRimTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  Finset.univ.image
    (secondStageFourthRimTriangle n hn)

/-- Complete indexed candidate edge family. -/
noncomputable def secondStageFourthRimEdges
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  Finset.univ.image
    (secondStageFourthRimEdge n hn)

/-- The zero-indexed candidate equals
    the triangle already verified. -/
theorem secondStageFourthRimTriangle_zero
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthRimTriangle n hn
      (⟨0, by omega⟩ : Fin n) =
    secondStageFourthCycleCandidateTriangle n hn := by
  rfl

/-- The zero-indexed edge equals
    the previously verified edge. -/
theorem secondStageFourthRimEdge_zero
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthRimEdge n hn
      (⟨0, by omega⟩ : Fin n) =
    secondStageFourthCycleCandidateEdge n hn := by
  rfl

/-- Positive indices select centers
    in the second half of the ladder. -/
theorem secondStageFourthRimCenter_pos
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (hi : 0 < i.val) :
    secondStageFourthRimCenter n hn i =
      squareIndexVertex n hn (n + i.val) := by
  simp [secondStageFourthRimCenter,
    Nat.ne_of_gt hi]

/-- A free pair remains free in a
    subcomplex whenever both of its
    faces are still present. -/
theorem elementaryCollapsePair_of_face_inclusion
    (n : ℕ)
    (K L : CutComplex n)
    (e t : Finset (Vertex n))
    (hpair : IsElementaryCollapsePair n K e t)
    (hsub :
      ∀ s : Set (Vertex n),
        L.IsFace s → K.IsFace s)
    (he : L.IsFace (e : Set (Vertex n)))
    (ht : L.IsFace (t : Set (Vertex n))) :
    IsElementaryCollapsePair n L e t := by
  rcases hpair with
    ⟨_, _, hnonempty, hproper, hcard, hunique⟩
  refine ⟨he, ht, hnonempty, hproper,
    hcard, ?_⟩
  intro s hs hse
  exact hunique s (hsub s hs) hse

/-- Every indexed rim edge lies
    inside its candidate triangle. -/
theorem secondStageFourthRimEdge_subset
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRimEdge n hn i ⊆
      secondStageFourthRimTriangle n hn i := by
  classical
  intro x hx
  simp only [
    secondStageFourthRimEdge,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hx
  rcases hx with h | h
  · subst x
    simp [secondStageFourthRimTriangle]
  · subst x
    simp [secondStageFourthRimTriangle]

/-- Every indexed fourth-stage rim center
    is unused by the earlier path collapses. -/
theorem secondStageFourthRimCenter_unused
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRimCenter n hn i ∉
      secondStageUsedCenters n hn := by
  apply
    (secondStageUnusedCenters_mem_iff
      n hn (secondStageFourthRimCenter n hn i)).2
  by_cases hi : i.val = 0
  · left
    simp [
      secondStageFourthRimCenter,
      squareIndexVertex,
      hi
    ]
  · right
    have hipos : 0 < i.val := by omega
    rw [secondStageFourthRimCenter_pos
      n hn i hipos]
    change n <
      (n + i.val) % (2 * n)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- A centered indexed rim triangle
    cannot be a third-cycle selected
    triangle, since its center is unused. -/
theorem secondStageFourthRimTriangle_not_selected_of_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (hcenter :
      secondStageFourthRimTriangle n hn i ∈
        mobiusCenteredTriples n
          (secondStageFourthRimCenter n hn i)) :
    secondStageFourthRimTriangle n hn i ∉
      secondStageThirdTriangles n hn := by
  classical
  intro hselected
  unfold secondStageThirdTriangles at hselected
  obtain ⟨j, _, heq⟩ :=
    Finset.mem_image.mp hselected
  have hjcentered :
      secondStageFourthRimTriangle n hn i ∈
        mobiusCenteredTriples n
          (squareIndexVertex n hn (j.val + 1)) := by
    rw [← heq]
    exact secondStageThirdTriangle_centered n hn j
  have hcenters :
      secondStageFourthRimCenter n hn i =
        squareIndexVertex n hn (j.val + 1) :=
    mobiusCenteredTriple_unique_center
      n hn
      (secondStageFourthRimCenter n hn i)
      (squareIndexVertex n hn (j.val + 1))
      (secondStageFourthRimTriangle n hn i)
      hcenter hjcentered
  have hjused :
      squareIndexVertex n hn (j.val + 1) ∈
        secondStageUsedCenters n hn := by
    unfold secondStageUsedCenters
    exact Finset.mem_image.mpr
      ⟨j, Finset.mem_univ j, rfl⟩
  apply secondStageFourthRimCenter_unused n hn i
  rw [hcenters]
  exact hjused

/-- Centered indexed rim triangles
    survive the complete third cycle. -/
theorem secondStageFourthRimTriangle_isFace_of_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (hcenter :
      secondStageFourthRimTriangle n hn i ∈
        mobiusCenteredTriples n
          (secondStageFourthRimCenter n hn i)) :
    (secondStageThirdCycleFinal n hn).IsFace
      (secondStageFourthRimTriangle n hn i :
        Set (Vertex n)) := by
  classical
  have hunused :=
    secondStageFourthRimCenter_unused n hn i
  have hremaining :
      secondStageFourthRimTriangle n hn i ∈
        secondStageCenteredRemaining n hn
          (secondStageFourthRimCenter n hn i) := by
    rw [secondStageCenteredRemaining_unused_eq
      n hn
      (secondStageFourthRimCenter n hn i)
      hunused]
    exact hcenter
  have hfamily :
      secondStageFourthRimTriangle n hn i ∈
        secondStageFinalTriangles n hn :=
    ((mem_secondStageCenteredRemaining_iff
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimTriangle n hn i)
    ).mp hremaining).1
  have hbase :
      (secondStagePathChain n hn n).IsFace
        (secondStageFourthRimTriangle n hn i :
          Set (Vertex n)) := by
    have hr :
        secondStageFourthRimTriangle n hn i ∈
          secondStageRemainingTriangles n hn := by
      rw [← secondStageFinalTriangles_eq_remaining
        n hn]
      exact hfamily
    exact
      ((mem_secondStageRemainingTriangles_iff
        n hn
        (secondStageFourthRimTriangle n hn i)
      ).mp hr).2
  have hcard :
      (secondStageFourthRimTriangle n hn i).card =
        3 :=
    mobiusCenteredTriple_card_three
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimTriangle n hn i)
      hcenter
  exact
    (secondStageThirdCycleFinal_triangle_isFace_iff
      n hn
      (secondStageFourthRimTriangle n hn i)
      hcard).2
      ⟨hbase,
        secondStageFourthRimTriangle_not_selected_of_centered
          n hn i hcenter⟩

end MobiusTopology
