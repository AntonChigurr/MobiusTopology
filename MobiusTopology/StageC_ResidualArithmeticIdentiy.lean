import MobiusTopology.StageC_ResidualEdgeEquality
import Mathlib.Tactic

/-!
# C5 — correction of the numerical residual graph

IMPORTANT MATHEMATICAL CORRECTION.
The existing `mobiusDeletedOrdered` describes a different graph from
`fifthStageFinalEdges`.  At index 1, the actual old program chooses
`secondStageFourthLeftEdgeAdjusted`, which deletes {n,n+1}, NOT {1,n}.

This module does not overwrite any prior compiled theorem.  It gives:
* a corrected ordered arithmetic predicate;
* exact comparison with the old predicate;
* two parametric counterexamples to the old arithmetic identification;
* the corrected five non-neighbours of the root n;
* an independent edge-set definition for the corrected graph.

The remaining identification of `stageFiveDeletedEdges` with the corrected
predicate must be proved from the actual index definitions.  The existing
five-root plan must then be updated; using the former plan would be invalid.

No sorry/admit/new axioms.  UNVERIFIED in the user's pinned Lean environment.
-/

namespace MobiusTopology
namespace StageC

/-- Accurate increasing-coordinate description of edges removed by the
indexed algorithm, including the exceptional left-spoke choice at i=1. -/
def mobiusDeletedOrderedCorrected (n lo hi : ℕ) : Prop :=
  hi = lo + 2 ∨
  hi = lo + (2 * n - 2) ∨
  (hi = lo + 1 ∧ lo ≤ n) ∨
  (hi = lo + (n - 1) ∧ 2 ≤ lo ∧ lo ≤ n) ∨
  (hi = lo + (n + 1) ∧ lo < n - 1) ∨
  (lo = 0 ∧ hi = n - 1)

/-- The repaired predicate differs from the old one in EXACTLY the two
exceptional pairs.  No finite numerical tests are used in this proof. -/
theorem mobiusDeletedOrderedCorrected_iff_old_with_swap
    (n lo hi : ℕ) (hn : 4 ≤ n)
    (hordered : lo < hi) (hbound : hi < 2 * n) :
    mobiusDeletedOrderedCorrected n lo hi ↔
      (mobiusDeletedOrdered n lo hi ∧ ¬ (lo = 1 ∧ hi = n)) ∨
      (lo = n ∧ hi = n + 1) := by
  unfold mobiusDeletedOrderedCorrected mobiusDeletedOrdered
  omega

/-- The old specification wrongly deletes {1,n}. -/
theorem mobiusDeletedOrdered_old_spurious
    (n : ℕ) (hn : 4 ≤ n) :
    mobiusDeletedOrdered n 1 n := by
  unfold mobiusDeletedOrdered
  omega

/-- That spurious pair is NOT deleted by the corrected specification. -/
theorem mobiusDeletedOrdered_corrected_keeps_one_n
    (n : ℕ) (hn : 4 ≤ n) :
    ¬ mobiusDeletedOrderedCorrected n 1 n := by
  unfold mobiusDeletedOrderedCorrected
  omega

/-- The old specification wrongly keeps {n,n+1}. -/
theorem mobiusDeletedOrdered_old_misses_spoke
    (n : ℕ) (hn : 4 ≤ n) :
    ¬ mobiusDeletedOrdered n n (n + 1) := by
  unfold mobiusDeletedOrdered
  omega

/-- That missing pair IS deleted in the corrected specification. -/
theorem mobiusDeletedOrdered_corrected_removes_spoke
    (n : ℕ) (hn : 4 ≤ n) :
    mobiusDeletedOrderedCorrected n n (n + 1) := by
  unfold mobiusDeletedOrderedCorrected
  omega

/-- Symmetric deletion predicate on actual vertices. -/
def mobiusDeletedCorrected (n : ℕ) (x y : Vertex n) : Prop :=
  mobiusDeletedOrderedCorrected n (min x.val y.val) (max x.val y.val)

theorem mobiusDeletedCorrected_symm
    (n : ℕ) (x y : Vertex n) :
    mobiusDeletedCorrected n x y ↔ mobiusDeletedCorrected n y x := by
  simp [mobiusDeletedCorrected, min_comm, max_comm]

/-- The corrected residual graph is defined separately, to avoid breaking
compiled work that currently uses the old, incompatible graph. -/
noncomputable def mobiusResidualEdgesCorrected (n : ℕ) :
    Finset (Finset (Vertex n)) := by
  classical
  exact Finset.univ.filter (fun e =>
    e.card = 2 ∧
    ¬ ∃ x y : Vertex n,
      e = ({x, y} : Finset (Vertex n)) ∧
        mobiusDeletedCorrected n x y)

/-- Actual special spoke endpoints, without a numerical graph assumption.
This is the source of the correction. -/
theorem original_left_spoke_index_one
    (n : ℕ) (hn : 4 ≤ n) :
    secondStageFourthLeftEdgeAdjusted n hn
        (⟨1, by omega⟩ : Fin n) =
      ({(⟨n, by omega⟩ : Vertex n),
        (⟨n + 1, by omega⟩ : Vertex n)} :
        Finset (Vertex n)) := by
  have hcenter :
      secondStageFourthRimCenter n hn (⟨1, by omega⟩ : Fin n) =
        (⟨n + 1, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hleft :
      secondStageFourthRimLeft n hn (⟨1, by omega⟩ : Fin n) =
        (⟨n, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change (n + 1 - 1) % (2 * n) = n
    have : n + 1 - 1 = n := by omega
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  change
    ({secondStageFourthRimCenter n hn (⟨1, by omega⟩ : Fin n),
        secondStageFourthRimLeft n hn (⟨1, by omega⟩ : Fin n)} :
      Finset (Vertex n)) = _
  rw [hcenter, hleft]
  exact Finset.pair_comm _ _

/-- The genuine Stage-5 deletion set contains the exceptional pair. -/
theorem original_stageFive_deletes_special_spoke
    (n : ℕ) (hn : 4 ≤ n) :
    ({(⟨n, by omega⟩ : Vertex n),
      (⟨n + 1, by omega⟩ : Vertex n)} : Finset (Vertex n)) ∈
      stageFiveDeletedEdges n hn := by
  apply (mem_stageFiveDeletedEdges_iff n hn _).2
  right; right; right; right
  refine ⟨Sum.inl (⟨1, by omega⟩ : Fin n), ?_⟩
  simpa [fourthSpokeEdge] using
    (original_left_spoke_index_one n hn).symm

/-- Correct root-n non-neighbours; U1 must be n+1, not 1. -/
theorem mobiusCorrectedRoot_deleted_iff
    (n : ℕ) (hn : 4 ≤ n) (u : Vertex n) :
    mobiusDeletedCorrected n (mobiusPlanRoot n hn) u ↔
      u.val = n + 1 ∨ u.val = n + 2 ∨
      u.val = 2 * n - 1 ∨ u.val = n - 2 ∨
      u.val = n - 1 := by
  have hb := u.isLt
  dsimp only [mobiusDeletedCorrected, mobiusPlanRoot,
    mobiusDeletedOrderedCorrected]
  by_cases hle : u.val ≤ n
  · rw [min_eq_right hle, max_eq_left hle]
    omega
  · have hle' : n ≤ u.val := by omega
    rw [min_eq_left hle', max_eq_right hle']
    omega

/-- Arithmetic bridge still to be established for the exact indexed pairs.
An EXPLICIT hypothesis is retained: no implicit axiom or `sorry`. -/
theorem actualResidual_eq_corrected_of_indexed_arithmetic
    (n : ℕ) (hn : 4 ≤ n)
    (hindex : ∀ u v : Vertex n, u ≠ v →
      (({u, v} : Finset (Vertex n)) ∈ stageFiveDeletedEdges n hn ↔
        mobiusDeletedCorrected n u v)) :
    fifthStageFinalEdges n hn = mobiusResidualEdgesCorrected n := by
  classical
  have hpair_cases (a b x y : Vertex n) (hab : a ≠ b)
      (heq : ({a, b} : Finset (Vertex n)) = {x, y}) :
      (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    have ha : a = x ∨ a = y := by
      have hmem : a ∈ ({x, y} : Finset (Vertex n)) := by
        rw [← heq]
        simp
      simpa using hmem
    have hb : b = x ∨ b = y := by
      have hmem : b ∈ ({x, y} : Finset (Vertex n)) := by
        rw [← heq]
        simp
      simpa using hmem
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact False.elim (hab (ha.trans hb.symm))
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact False.elim (hab (ha.trans hb.symm))
  ext e
  by_cases he : e.card = 2
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he
    rw [originalTerminal_pair_mem_iff_not_index_deleted n hn _
      (Finset.card_pair huv)]
    simp only [mobiusResidualEdgesCorrected, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.card_pair huv]
    constructor
    · intro hnot
      rintro ⟨x, y, hxy, hdel⟩
      rcases hpair_cases u v x y huv hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot ((hindex u v huv).2 hdel)
      · exact hnot ((hindex u v huv).2
          ((mobiusDeletedCorrected_symm n u v).2 hdel))
    · intro hnot hindexed
      have hdel := (hindex u v huv).1 hindexed
      exact hnot ⟨u, v, rfl, hdel⟩
  · have hnotLeft : e ∉ fifthStageFinalEdges n hn := by
      intro hmem
      exact he (actualTerminalEdges_card_two n hn e hmem)
    have hnotRight : e ∉ mobiusResidualEdgesCorrected n := by
      intro hmem
      exact he (Finset.mem_filter.mp hmem).2.1
    simp [hnotLeft, hnotRight]

end StageC
end MobiusTopology
