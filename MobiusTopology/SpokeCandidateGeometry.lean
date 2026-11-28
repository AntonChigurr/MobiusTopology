import MobiusTopology.RemainingSpokeTriangles

/-!
# Opposite vertices and left/right spoke candidates
Theorems and proof bodies were transferred unchanged from the submitted
`RimCollapseCandidates_completed.lean`.
-/

namespace MobiusTopology

/-- The opposite neighbor of an
    indexed fourth-stage rim center. -/
noncomputable def secondStageFourthSpokeVertex
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Vertex n :=
  squareIndexVertex n hn
    (if i.val = 0 then n else i.val)

/-- Triangle through the left rim
    neighbor and the opposite neighbor. -/
noncomputable def secondStageFourthLeftTriangle
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {secondStageFourthRimCenter n hn i,
   secondStageFourthRimLeft n hn i,
   secondStageFourthSpokeVertex n hn i}

/-- Triangle through the right rim
    neighbor and the opposite neighbor. -/
noncomputable def secondStageFourthRightTriangle
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {secondStageFourthRimCenter n hn i,
   secondStageFourthRimRight n hn i,
   secondStageFourthSpokeVertex n hn i}

/-- Candidate free edge of the left triangle. -/
noncomputable def secondStageFourthLeftEdge
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {secondStageFourthRimLeft n hn i,
   secondStageFourthSpokeVertex n hn i}

/-- Candidate free edge of the right triangle. -/
noncomputable def secondStageFourthRightEdge
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {secondStageFourthRimRight n hn i,
   secondStageFourthSpokeVertex n hn i}

/-- Every left candidate edge belongs
    to its designated triangle. -/
theorem secondStageFourthLeftEdge_subset
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthLeftEdge n hn i ⊆
      secondStageFourthLeftTriangle n hn i := by
  classical
  intro x hx
  simp only [
    secondStageFourthLeftEdge,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hx
  rcases hx with rfl | rfl
  · simp [secondStageFourthLeftTriangle]
  · simp [secondStageFourthLeftTriangle]

/-- Every right candidate edge belongs
    to its designated triangle. -/
theorem secondStageFourthRightEdge_subset
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRightEdge n hn i ⊆
      secondStageFourthRightTriangle n hn i := by
  classical
  intro x hx
  simp only [
    secondStageFourthRightEdge,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hx
  rcases hx with rfl | rfl
  · simp [secondStageFourthRightTriangle]
  · simp [secondStageFourthRightTriangle]

/-- Exact value of the opposite
    neighbor of an indexed center. -/
theorem secondStageFourthSpokeVertex_val
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthSpokeVertex n hn i).val =
      if i.val = 0 then n else i.val := by
  change
    (if i.val = 0 then n else i.val) %
      (2 * n) =
    if i.val = 0 then n else i.val
  by_cases hzero : i.val = 0
  · simp only [ite_eq_left hzero]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [ite_eq_right hzero]
    exact Nat.mod_eq_of_lt (by omega)

/-- The opposite vertex is adjacent
    to its designated rim center. -/
theorem secondStageFourthSpoke_adjacent
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    Adjacent n
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthSpokeVertex n hn i) := by
  have hc :=
    secondStageFourthRimCenter_val n hn i
  have hs :=
    secondStageFourthSpokeVertex_val n hn i
  have hibound : i.val < n := i.isLt
  unfold Adjacent
  rw [hc, hs]
  constructor
  · omega
  · by_cases hzero : i.val = 0
    · simp only [ite_eq_left hzero]
      omega
    · simp only [ite_eq_right hzero]
      omega

/-- The opposite vertex differs
    from its designated center. -/
theorem secondStageFourthSpoke_ne_center
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthSpokeVertex n hn i ≠
      secondStageFourthRimCenter n hn i := by
  intro h
  have ha :=
    secondStageFourthSpoke_adjacent n hn i
  rw [h] at ha
  exact
    adjacent_irrefl n
      (secondStageFourthRimCenter n hn i) ha

/-- Two proposed collapse edges coincide,
    so the two families cannot be treated
    as an automatically independent set. -/
theorem secondStageFourthLeftRightEdge_collision
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthLeftEdge n hn
      (⟨1, by omega⟩ : Fin n) =
    secondStageFourthRightEdge n hn
      (⟨0, by omega⟩ : Fin n) := by
  classical
  change
    ({squareIndexVertex n hn (n + 1 - 1),
      squareIndexVertex n hn 1} :
        Finset (Vertex n)) =
    ({squareIndexVertex n hn 1,
      squareIndexVertex n hn n} :
        Finset (Vertex n))
  have h : n + 1 - 1 = n := by omega
  rw [h]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Adjusted right-edge candidate.
    At index zero, choose the edge
    from the center to its right neighbor. -/
noncomputable def secondStageFourthRightEdgeAdjusted
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  if i.val = 0 then
    {secondStageFourthRimCenter n hn i,
     secondStageFourthRimRight n hn i}
  else
    secondStageFourthRightEdge n hn i

/-- At index zero, the adjusted edge
    consists of vertices zero and one. -/
theorem secondStageFourthRightEdgeAdjusted_zero
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthRightEdgeAdjusted n hn
      (⟨0, by omega⟩ : Fin n) =
    ({squareIndexVertex n hn 0,
      squareIndexVertex n hn 1} :
        Finset (Vertex n)) := by
  rfl

/-- Every adjusted right edge is contained
    in its designated right triangle. -/
theorem secondStageFourthRightEdgeAdjusted_subset
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRightEdgeAdjusted n hn i ⊆
      secondStageFourthRightTriangle n hn i := by
  classical
  by_cases hzero : i.val = 0
  · have h :
        secondStageFourthRightEdgeAdjusted n hn i =
          {secondStageFourthRimCenter n hn i,
           secondStageFourthRimRight n hn i} := by
      simp [secondStageFourthRightEdgeAdjusted, hzero]
    rw [h]
    intro x hx
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hx
    rcases hx with rfl | rfl
    · simp [secondStageFourthRightTriangle]
    · simp [secondStageFourthRightTriangle]
  · simpa [secondStageFourthRightEdgeAdjusted, hzero]
      using secondStageFourthRightEdge_subset n hn i

/-- The combined family of left and right
    spoke triangles, proposed as the
    remaining fourth-stage triangles. -/
noncomputable def secondStageFourthSpokeTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  (Finset.univ.image
    (secondStageFourthLeftTriangle n hn)) ∪
  (Finset.univ.image
    (secondStageFourthRightTriangle n hn))

/-- Membership in the combined family
    is equivalent to being one of the
    indexed left or right triangles. -/
theorem mem_secondStageFourthSpokeTriangles_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    u ∈ secondStageFourthSpokeTriangles n hn ↔
      (∃ i : Fin n,
        u = secondStageFourthLeftTriangle n hn i) ∨
      (∃ i : Fin n,
        u = secondStageFourthRightTriangle n hn i) := by
  classical
  simp only [
    secondStageFourthSpokeTriangles,
    Finset.mem_union,
    Finset.mem_image,
    Finset.mem_univ,
    true_and
  ]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl ⟨i, hi.symm⟩
    · exact Or.inr ⟨i, hi.symm⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl ⟨i, hi.symm⟩
    · exact Or.inr ⟨i, hi.symm⟩

end MobiusTopology
