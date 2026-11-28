import MobiusTopology.UnusedCenterClassification

/-!
# Three-vertex faces and selected third-cycle triangle edges

Extracted from `SecondStageCollapses.lean` lines 2934-2992.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- Every face after the first n
    second-stage collapses has at most
    three vertices. -/
theorem secondStagePathChain_card_le_three
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hu :
      (secondStagePathChain n hn n).IsFace
        (u : Set (Vertex n))) :
    u.card ≤ 3 := by
  have hface :
      (stageComplex n hn n).IsFace
        (u : Set (Vertex n)) := by
    rw [secondStagePathChain_full n hn] at hu
    exact
      ((secondStageAfter_isFace_iff
        n hn
        (Finset.univ : Finset (Fin n))
        (u : Set (Vertex n))).mp hu).1
  exact final_stage_card_le_three
    n hn u hface

/-- The third indexed triangle is a face
    of the complex after the first n
    second-stage collapses. -/
theorem secondStageThirdTriangle_isFace
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStagePathChain n hn n).IsFace
      ((secondStageThirdTriangle n hn i)
        : Set (Vertex n)) := by
  classical
  have hcenter :
      secondStageThirdTriangle n hn i ∈
        secondStageCenteredRemaining n hn
          (squareIndexVertex n hn (i.val + 1)) := by
    rw [secondStageCenteredRemaining_eq_singleton
      n hn i]
    simp
  have hfinal :
      secondStageThirdTriangle n hn i ∈
        secondStageFinalTriangles n hn :=
    ((mem_secondStageCenteredRemaining_iff
      n hn
      (squareIndexVertex n hn (i.val + 1))
      (secondStageThirdTriangle n hn i)).mp
        hcenter).1
  have hremaining :
      secondStageThirdTriangle n hn i ∈
        secondStageRemainingTriangles n hn := by
    rw [← secondStageFinalTriangles_eq_remaining
      n hn]
    exact hfinal
  exact
    ((mem_secondStageRemainingTriangles_iff
      n hn
      (secondStageThirdTriangle n hn i)).mp
        hremaining).2

end MobiusTopology
