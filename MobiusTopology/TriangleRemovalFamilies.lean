import MobiusTopology.IndexedFreeEdgePairs

/-!
# Indexed triangle-removal families and closure properties

Extracted from `SecondStageCollapses.lean` lines 3859-4067.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- Valid indices for the third-cycle
    elementary collapse pairs. -/
def secondStageThirdCycleIndices
    (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter
    (fun i => i.val + 1 < n)

/-- Characterization of valid indices. -/
theorem mem_secondStageThirdCycleIndices_iff
    (n : ℕ) (i : Fin n) :
    i ∈ secondStageThirdCycleIndices n ↔
      i.val + 1 < n := by
  simp [secondStageThirdCycleIndices]

/-- All edges and triangles removed
    by a finite family of third-cycle
    elementary collapse pairs. -/
noncomputable def secondStageThirdCycleRemoved
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    Finset (Finset (Vertex n)) :=
  S.biUnion (fun i =>
    {secondStageThirdCycleEdge n hn i,
     secondStageThirdTriangle n hn i})

/-- A face belongs to the removed family
    exactly when it is an indexed edge
    or its corresponding triangle. -/
theorem mem_secondStageThirdCycleRemoved_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (u : Finset (Vertex n)) :
    u ∈ secondStageThirdCycleRemoved n hn S ↔
      ∃ i ∈ S,
        u = secondStageThirdCycleEdge n hn i ∨
        u = secondStageThirdTriangle n hn i := by
  classical
  unfold secondStageThirdCycleRemoved
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, hmem⟩
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hmem
    exact ⟨i, hi, hmem⟩
  · rintro ⟨i, hi, hmem⟩
    refine ⟨i, hi, ?_⟩
    simpa only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] using hmem

/-- Initially, no third-cycle
    faces have been removed. -/
theorem secondStageThirdCycleRemoved_empty
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdCycleRemoved n hn ∅ = ∅ := by
  classical
  simp [secondStageThirdCycleRemoved]

/-- Adding an index adds its edge
    and triangle to the removed family. -/
theorem secondStageThirdCycleRemoved_insert
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n) :
    secondStageThirdCycleRemoved n hn
        (insert i S) =
      ({secondStageThirdCycleEdge n hn i,
        secondStageThirdTriangle n hn i} :
          Finset (Finset (Vertex n))) ∪
        secondStageThirdCycleRemoved n hn S := by
  classical
  simp [secondStageThirdCycleRemoved]

/-- Every member of the removed family
    is a face of the starting complex. -/
theorem secondStageThirdCycleRemoved_isFace
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (u : Finset (Vertex n))
    (hu :
      u ∈ secondStageThirdCycleRemoved
        n hn S) :
    (secondStagePathChain n hn n).IsFace
      (u : Set (Vertex n)) := by
  classical
  obtain ⟨i, hi, h⟩ :=
    (mem_secondStageThirdCycleRemoved_iff
      n hn S u).mp hu
  rcases h with h | h
  · rw [h]
    exact secondStageThirdCycleEdge_isFace
      n hn i
  · rw [h]
    exact secondStageThirdTriangle_isFace
      n hn i

/-- Removed faces are upward closed
    relative to the starting complex,
    provided all selected indices are valid. -/
theorem secondStageThirdCycleRemoved_upward
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n)
    (s t : Finset (Vertex n))
    (hs :
      s ∈ secondStageThirdCycleRemoved n hn S)
    (hst : s ⊆ t)
    (htface :
      (secondStagePathChain n hn n).IsFace
        (t : Set (Vertex n))) :
    t ∈ secondStageThirdCycleRemoved n hn S := by
  classical
  obtain ⟨i, hi, hremoved⟩ :=
    (mem_secondStageThirdCycleRemoved_iff
      n hn S s).mp hs
  have hiValid : i.val + 1 < n :=
    (mem_secondStageThirdCycleIndices_iff
      n i).mp (hvalid hi)
  have he_sub_s :
      secondStageThirdCycleEdge n hn i ⊆ s := by
    rcases hremoved with rfl | rfl
    · exact Finset.Subset.rfl
    · exact secondStageThirdCycleEdge_subset
        n hn i
  have he_sub_t :
      (secondStageThirdCycleEdge n hn i :
        Set (Vertex n)) ⊆
        (t : Set (Vertex n)) := by
    intro x hx
    exact hst (he_sub_s hx)
  have hp :=
    secondStageThirdCycleEdge_collapse_pair
      n hn i hiValid
  have hunique :=
    hp.2.2.2.2.2
      (t : Set (Vertex n))
      htface
      he_sub_t
  apply
    (mem_secondStageThirdCycleRemoved_iff
      n hn S t).2
  refine ⟨i, hi, ?_⟩
  rcases hunique with htedge | httri
  · left
    exact Finset.coe_inj.mp htedge
  · right
    exact Finset.coe_inj.mp httri

/-- A face survives the selected
    third-cycle collapses exactly when
    it belongs to the starting complex
    and has not been removed. -/
def secondStageThirdCycleSurvives
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (u : Finset (Vertex n)) : Prop :=
  (secondStagePathChain n hn n).IsFace
    (u : Set (Vertex n)) ∧
  u ∉ secondStageThirdCycleRemoved n hn S

/-- The surviving face family is
    downward closed for valid
    third-cycle collapse indices. -/
theorem secondStageThirdCycleSurvives_downward
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n)
    (t u : Finset (Vertex n))
    (hu :
      secondStageThirdCycleSurvives
        n hn S u)
    (htu : t ⊆ u) :
    secondStageThirdCycleSurvives
      n hn S t := by
  classical
  change
    (secondStagePathChain n hn n).IsFace
      (u : Set (Vertex n)) ∧
    u ∉ secondStageThirdCycleRemoved n hn S
    at hu
  obtain ⟨huFace, huNotRemoved⟩ := hu
  change
    (secondStagePathChain n hn n).IsFace
      (t : Set (Vertex n)) ∧
    t ∉ secondStageThirdCycleRemoved n hn S
  constructor
  · exact
      (secondStagePathChain n hn n).downward_closed
        (u : Set (Vertex n))
        (t : Set (Vertex n))
        (by
          intro x hx
          exact htu hx)
        huFace
  · intro htRemoved
    apply huNotRemoved
    exact
      secondStageThirdCycleRemoved_upward
        n hn S hvalid
        t u
        htRemoved
        htu
        huFace

end MobiusTopology
