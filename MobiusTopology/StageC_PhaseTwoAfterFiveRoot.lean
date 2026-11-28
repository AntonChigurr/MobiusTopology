import MobiusTopology.StageC_MobiusRootEdgeFacts
import MobiusTopology.StageC_GraphPhaseTwoFree
import Mathlib.Tactic

/-!
C5: removal of the competing cofaces in phase II.

This module proves that once a complete first-phase schedule has removed all
root-nonedge top faces, the *only* coface obstruction in the phase-II
`graphPhaseTwo_removable` theorem disappears automatically. The theorem still
requires that the selected phase-II upper face is present in the current
complex. Proving this presence through the whole sequence, and deriving the
normal form, remain separate obligations.

No sorry, admit, or added axioms. Build is not verified locally.
-/

namespace MobiusTopology
namespace StageC

/-- The two possible non-root enlargements of the phase-II lower face are
exactly phase-I upper faces. -/
theorem phaseTwo_insert_first_eq_phaseOne_other
    (n : ℕ) (a u v : Vertex n)
    (hau : a ≠ u) (huv : u ≠ v) :
    insert u (graphPhaseTwoLower n a ({u, v} : Finset (Vertex n))) =
      graphPhaseOneUpper n a v := by
  classical
  ext x
  by_cases hx : x = u
  · subst x
    simp [graphPhaseTwoLower, graphPhaseOneUpper,
      graphOutsideRoot, hau.symm, huv]
  · simp [graphPhaseTwoLower, graphPhaseOneUpper,
      graphOutsideRoot, hx, and_comm]

/-- Symmetric enlargement, with the other vertex of the missing edge. -/
theorem phaseTwo_insert_second_eq_phaseOne_first
    (n : ℕ) (a u v : Vertex n)
    (hav : a ≠ v) (huv : u ≠ v) :
    insert v (graphPhaseTwoLower n a ({u, v} : Finset (Vertex n))) =
      graphPhaseOneUpper n a u := by
  classical
  have h := phaseTwo_insert_first_eq_phaseOne_other
    n a v u hav huv.symm
  simpa only [Finset.pair_comm] using h

/-- Every competing coface of a two-vertex phase-II lower face has been
eliminated as soon as all phase-I root upper faces are absent. -/
theorem phaseTwo_competing_absent_after_phaseOne
    (n : ℕ) (a u v : Vertex n)
    (hau : a ≠ u) (hav : a ≠ v) (huv : u ≠ v)
    (K : CutComplex n)
    (hgone : ∀ x : Vertex n, a ≠ x →
      ¬ K.IsFace (graphPhaseOneUpper n a x : Set (Vertex n))) :
    ∀ x ∈ ({u, v} : Finset (Vertex n)),
      ¬ K.IsFace
        ((insert x (graphPhaseTwoLower n a ({u, v} : Finset (Vertex n))) :
          Finset (Vertex n)) : Set (Vertex n)) := by
  intro x hx
  have hcase : x = u ∨ x = v := by
    simpa using hx
  rcases hcase with hxu | hxv
  · rw [hxu, phaseTwo_insert_first_eq_phaseOne_other n a u v hau huv]
    exact hgone v hav
  · rw [hxv, phaseTwo_insert_second_eq_phaseOne_first n a u v hav huv]
    exact hgone u hau

/-- Actual free-pair certificate in a post-phase-I complex, conditional ONLY
on the chosen upper face still being present. The competing-coface premise
is not assumed: it follows from the proven phase-I invariant. -/
noncomputable def phaseTwo_removable_from_phaseOne
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n)))
    (a u v : Vertex n)
    (hau : a ≠ u) (hav : a ≠ v) (huv : u ≠ v)
    (K : CutComplex n)
    (hchain : PairCollapseChain n (graphDualCutComplex n hn edges) K)
    (hgone : ∀ x : Vertex n, a ≠ x →
      ¬ K.IsFace (graphPhaseOneUpper n a x : Set (Vertex n)))
    (hupper : K.IsFace
      (graphPhaseTwoUpper n a ({u, v} : Finset (Vertex n)) :
        Set (Vertex n))) :
    RemovablePair n K := by
  have he : ({u, v} : Finset (Vertex n)).card = 2 :=
    Finset.card_pair huv
  have ha : a ∉ ({u, v} : Finset (Vertex n)) := by
    simp [hau, hav]
  apply graphPhaseTwo_removable n hn edges a ({u, v} : Finset (Vertex n))
    he ha K
  · intro s hs
    exact (graphDualCutComplex_face_iff n hn edges s).mp
      (hchain.face_subset _ hs)
  · exact hupper
  · intro x hx
    simpa only [Finset.coe_insert] using
      (phaseTwo_competing_absent_after_phaseOne n a u v
        hau hav huv K hgone x hx)
/-- A genuine phase-II elementary free pair for the Möbius residual graph,
once its upper face survives. No generic graph-edge assumptions remain. -/
noncomputable def mobiusPhaseTwo_removable
    (n : ℕ) (hn : 4 ≤ n)
    (L : CutComplex n)
    (hchain : PairCollapseChain n
      (graphDualCutComplex n hn (mobiusResidualEdges n)) L)
    (hgone : ∀ x : Vertex n, mobiusPlanRoot n hn ≠ x →
      ¬ L.IsFace
        (graphPhaseOneUpper n (mobiusPlanRoot n hn) x : Set (Vertex n)))
    (u v : Vertex n)
    (hau : mobiusPlanRoot n hn ≠ u)
    (hav : mobiusPlanRoot n hn ≠ v)
    (huv : u ≠ v)
    (hupper : L.IsFace
      (graphPhaseTwoUpper n (mobiusPlanRoot n hn)
        ({u, v} : Finset (Vertex n)) : Set (Vertex n))) :
    RemovablePair n L :=
  phaseTwo_removable_from_phaseOne n hn (mobiusResidualEdges n)
    (mobiusPlanRoot n hn) u v hau hav huv L hchain hgone hupper

end StageC
end MobiusTopology
