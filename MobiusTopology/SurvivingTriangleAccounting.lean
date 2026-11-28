import MobiusTopology.LastEdgeCollapse

/-!
# Exact classification and counting of surviving triangles

Extracted from `SecondStageCollapses.lean` lines 5359-5645.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- All indexed triangles selected
    for the third collapse cycle. -/
noncomputable def secondStageThirdTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  Finset.univ.image
    (secondStageThirdTriangle n hn)

/-- The third collapse cycle selects
    exactly n distinct triangles. -/
theorem secondStageThirdTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdTriangles n hn).card =
      n := by
  classical
  unfold secondStageThirdTriangles
  calc
    (Finset.univ.image
      (secondStageThirdTriangle n hn)).card =
        (Finset.univ : Finset (Fin n)).card := by
          exact
            Finset.card_image_of_injective _
              (secondStageThirdTriangle_injective
                n hn)
    _ = n := by
      simp

/-- Every indexed third-cycle triangle
    belongs to the triangle family of
    the complex before the third cycle. -/
theorem secondStageThirdTriangles_subset_final
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdTriangles n hn ⊆
      secondStageFinalTriangles n hn := by
  classical
  intro u hu
  unfold secondStageThirdTriangles at hu
  obtain ⟨i, _, rfl⟩ :=
    Finset.mem_image.mp hu
  rw [secondStageFinalTriangles_eq_remaining n hn]
  apply
    (mem_secondStageRemainingTriangles_iff
      n hn _).2
  exact ⟨
    secondStageThirdTriangle_card_three n hn i,
    secondStageThirdTriangle_isFace n hn i
  ⟩

/-- A removed face of cardinality three
    must be one of the indexed
    third-cycle triangles. -/
theorem secondStageThirdCycleRemoved_card_three_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hcard : u.card = 3) :
    u ∈ secondStageThirdCycleRemoved n hn
      (secondStageThirdCycleIndices n) ↔
    ∃ i ∈ secondStageThirdCycleIndices n,
      u = secondStageThirdTriangle n hn i := by
  classical
  rw [mem_secondStageThirdCycleRemoved_iff]
  constructor
  · rintro ⟨i, hi, heq⟩
    refine ⟨i, hi, ?_⟩
    rcases heq with hedge | htriangle
    · have hecard :=
        secondStageThirdCycleEdge_card_two
          n hn i
      rw [hedge] at hcard
      omega
    · exact htriangle
  · rintro ⟨i, hi, htriangle⟩
    exact ⟨i, hi, Or.inr htriangle⟩

/-- Every indexed third-cycle triangle
    belongs either to the valid indexed
    family or is the final triangle. -/
theorem mem_secondStageThirdTriangles_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    u ∈ secondStageThirdTriangles n hn ↔
      (∃ i ∈ secondStageThirdCycleIndices n,
        u = secondStageThirdTriangle n hn i) ∨
      u = secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n) := by
  classical
  unfold secondStageThirdTriangles
  constructor
  · intro hu
    obtain ⟨i, _, rfl⟩ :=
      Finset.mem_image.mp hu
    by_cases hi :
        i ∈ secondStageThirdCycleIndices n
    · left
      exact ⟨i, hi, rfl⟩
    · right
      have hnot :
          ¬ i.val + 1 < n := by
        intro hlt
        apply hi
        exact
          (mem_secondStageThirdCycleIndices_iff
            n i).2 hlt
      have hv : i.val = n - 1 := by
        have hbound := i.isLt
        omega
      have hlast :
          i = (⟨n - 1, by omega⟩ : Fin n) := by
        apply Fin.ext
        exact hv
      exact
        congrArg
          (secondStageThirdTriangle n hn)
          hlast
  · intro hu
    rcases hu with ⟨i, hi, heq⟩ | heq
    · subst u
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_univ _, rfl⟩
    · subst u
      exact Finset.mem_image.mpr
        ⟨(⟨n - 1, by omega⟩ : Fin n),
          Finset.mem_univ _, rfl⟩

/-- A three-vertex face survives the
    complete third-cycle collapse exactly
    when it was a face of the starting
    complex and was not one of the
    n selected third-cycle triangles. -/
theorem secondStageThirdCycleFinal_triangle_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hcard : u.card = 3) :
    (secondStageThirdCycleFinal n hn).IsFace
      (u : Set (Vertex n)) ↔
    (secondStagePathChain n hn n).IsFace
      (u : Set (Vertex n)) ∧
    u ∉ secondStageThirdTriangles n hn := by
  classical
  rw [secondStageThirdCycleFinal_isFace_iff]
  have hedge :
      u ≠ secondStageLastEdge n hn := by
    intro he
    have htwo :=
      secondStageLastEdge_card_two n hn
    rw [← he] at htwo
    omega
  have hremoved :
      (u ∈ secondStageThirdCycleRemoved n hn
        (secondStageThirdCycleIndices n) ∨
       u = secondStageThirdTriangle n hn
         (⟨n - 1, by omega⟩ : Fin n)) ↔
      u ∈ secondStageThirdTriangles n hn := by
    rw [
      secondStageThirdCycleRemoved_card_three_iff
        n hn u hcard,
      mem_secondStageThirdTriangles_iff
        n hn u
    ]
  constructor
  · rintro ⟨hbase, hnotRemoved, _, hnotLast⟩
    refine ⟨hbase, ?_⟩
    intro hu
    rcases hremoved.mpr hu with hr | hl
    · exact hnotRemoved hr
    · exact hnotLast hl
  · rintro ⟨hbase, hnotTri⟩
    refine ⟨hbase, ?_, hedge, ?_⟩
    · intro hr
      apply hnotTri
      exact hremoved.mp (Or.inl hr)
    · intro hl
      apply hnotTri
      exact hremoved.mp (Or.inr hl)


/-- The triangles from the previous stage
    which survive the complete third-cycle
    collapse sequence. -/
noncomputable def secondStageThirdCycleFinalTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    (secondStageFinalTriangles n hn).filter
      (fun u =>
        (secondStageThirdCycleFinal n hn).IsFace
          (u : Set (Vertex n)))

/-- The surviving triangle family is
    exactly the original triangle family
    minus the n selected triangles. -/
theorem secondStageThirdCycleFinalTriangles_eq_sdiff
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdCycleFinalTriangles n hn =
      secondStageFinalTriangles n hn \
        secondStageThirdTriangles n hn := by
  classical
  have hbase :
      ∀ u : Finset (Vertex n),
        u ∈ secondStageFinalTriangles n hn →
        u.card = 3 ∧
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)) := by
    intro u hu
    rw [secondStageFinalTriangles_eq_remaining n hn] at hu
    exact (mem_secondStageRemainingTriangles_iff n hn u).mp hu
  ext u
  simp only [secondStageThirdCycleFinalTriangles, Finset.mem_filter,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨hu, hf⟩
    have hb := hbase u hu
    have hsurv :=
      (secondStageThirdCycleFinal_triangle_isFace_iff
        n hn u hb.1).mp hf
    exact ⟨hu, hsurv.2⟩
  · rintro ⟨hu, hnot⟩
    have hb := hbase u hu
    have hf :
        (secondStageThirdCycleFinal n hn).IsFace
          (u : Set (Vertex n)) :=
      (secondStageThirdCycleFinal_triangle_isFace_iff
        n hn u hb.1).mpr ⟨hb.2, hnot⟩
    exact ⟨hu, hf⟩

/-- Exactly 3n three-vertex faces
    remain after the complete
    third-cycle collapse sequence. -/
theorem secondStageThirdCycleFinalTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleFinalTriangles
      n hn).card = 3 * n := by
  classical
  rw [
    secondStageThirdCycleFinalTriangles_eq_sdiff
      n hn
  ]
  have hsub :
      secondStageThirdTriangles n hn ⊆
        secondStageFinalTriangles n hn :=
    secondStageThirdTriangles_subset_final n hn
  have hcount :=
    Finset.card_sdiff_add_card_eq_card hsub
  rw [
    secondStageThirdTriangles_card n hn,
    secondStageFinalTriangles_card n hn
  ] at hcount
  omega

/-- The final triangle family contains
    exactly all three-vertex faces
    of the resulting complex. -/
theorem mem_secondStageThirdCycleFinalTriangles_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    u ∈ secondStageThirdCycleFinalTriangles n hn ↔
      u.card = 3 ∧
      (secondStageThirdCycleFinal n hn).IsFace
        (u : Set (Vertex n)) := by
  classical
  simp only [
    secondStageThirdCycleFinalTriangles,
    Finset.mem_filter
  ]
  constructor
  · rintro ⟨hu, hf⟩
    rw [secondStageFinalTriangles_eq_remaining
      n hn] at hu
    have hc :=
      ((mem_secondStageRemainingTriangles_iff
        n hn u).mp hu).1
    exact ⟨hc, hf⟩
  · rintro ⟨hc, hf⟩
    have hbase :
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)) :=
      ((secondStageThirdCycleFinal_triangle_isFace_iff
        n hn u hc).mp hf).1
    refine ⟨?_, hf⟩
    rw [secondStageFinalTriangles_eq_remaining
      n hn]
    exact
      (mem_secondStageRemainingTriangles_iff
        n hn u).2
        ⟨hc, hbase⟩

end MobiusTopology
