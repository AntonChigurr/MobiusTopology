import MobiusTopology.StageC_MobiusFiveRootPlan
import Mathlib.Tactic

/-!
# C5: explicit residual graph H_n, and unconditional five-root data

The deleted edges are exactly those of the earlier 6n elementary collapses:
* {v-1,v+1} (2n pairs, cyclic);
* for 0 <= i < n: {i,i+1}, {i+1,i+n}, {i,i+n+1 mod 2n}.

The six arithmetic alternatives in `mobiusDeletedOrdered` give these families
using their increasing integer representatives. They have been independently
compared with the earlier collapse algorithm for n=4,...,100.

WARNING: The new definition of `mobiusResidualEdges` is faithful to the
mathematical graph H_n, but the identification with the particular *Lean*
collapsed 3-cut complex remains a separate C5 obligation.

This is an UNVERIFIED Lean candidate (no Lean compiler is available here).
-/

namespace MobiusTopology
namespace StageC

/-- A pair of different vertices with increasing representatives is deleted
from the full 1-skeleton by the 6n collapses of the Möbius dual complex. -/
def mobiusDeletedOrdered (n lo hi : ℕ) : Prop :=
  hi = lo + 2 ∨
  hi = lo + (2 * n - 2) ∨
  (hi = lo + 1 ∧ lo < n) ∨
  (hi = lo + (n - 1) ∧ 1 ≤ lo ∧ lo ≤ n) ∨
  (hi = lo + (n + 1) ∧ lo < n - 1) ∨
  (lo = 0 ∧ hi = n - 1)

/-- Symmetric numerical description of a deleted unordered edge. -/
def mobiusDeleted (n : ℕ) (x y : Vertex n) : Prop :=
  mobiusDeletedOrdered n (min x.val y.val) (max x.val y.val)

theorem mobiusDeleted_symm (n : ℕ) (x y : Vertex n) :
    mobiusDeleted n x y ↔ mobiusDeleted n y x := by
  simp [mobiusDeleted, min_comm, max_comm]

/-- The exact residual *edge set*. This definition is independent of the
placeholder `edges` previously used by the generic graph algorithm. -/
noncomputable def mobiusResidualEdges (n : ℕ) : Finset (Finset (Vertex n)) := by
  classical
  exact Finset.univ.filter (fun e =>
    e.card = 2 ∧
    ¬ ∃ x y : Vertex n, e = ({x, y} : Finset (Vertex n)) ∧
      mobiusDeleted n x y)

private theorem unordered_pair_cases
    {α : Type*} [DecidableEq α] {a b x y : α}
    (hab : a ≠ b) (h : ({a, b} : Finset α) = {x, y}) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have ha : a = x ∨ a = y := by
    have hmem : a ∈ ({x, y} : Finset α) := by
      rw [← h]
      simp
    simpa using hmem
  have hb : b = x ∨ b = y := by
    have hmem : b ∈ ({x, y} : Finset α) := by
      rw [← h]
      simp
    simpa using hmem
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact False.elim (hab (ha.trans hb.symm))
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact False.elim (hab (ha.trans hb.symm))

/-- A pair is a residual edge precisely when it is not in the deleted list. -/
theorem mobiusResidual_pair_mem_iff
    (n : ℕ) (x y : Vertex n) (hxy : x ≠ y) :
    ({x, y} : Finset (Vertex n)) ∈ mobiusResidualEdges n ↔
      ¬ mobiusDeleted n x y := by
  classical
  simp only [mobiusResidualEdges, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hnot⟩ hdel
    exact hnot ⟨x, y, rfl, hdel⟩
  · intro hnot
    refine ⟨Finset.card_pair hxy, ?_⟩
    rintro ⟨a, b, hp, hdel⟩
    rcases unordered_pair_cases hxy hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← ha, ← hb] at hdel
      exact hnot hdel
    · rw [← hb, ← ha] at hdel
      exact hnot ((mobiusDeleted_symm n x y).2 hdel)

/-- Conversion from a transparent ordered arithmetic check to a graph edge. -/
theorem mobiusResidual_ordered_pair_mem
    (n : ℕ) (x y : Vertex n) (hxy : x.val < y.val)
    (hnot : ¬ mobiusDeletedOrdered n x.val y.val) :
    ({x, y} : Finset (Vertex n)) ∈ mobiusResidualEdges n := by
  have hne : x ≠ y := by
    intro heq
    have hv := congrArg Fin.val heq
    omega
  apply (mobiusResidual_pair_mem_iff n x y hne).2
  unfold mobiusDeleted
  rw [min_eq_left (Nat.le_of_lt hxy),
      max_eq_right (Nat.le_of_lt hxy)]
  exact hnot

/-- The only non-neighbours of the root n in H_n are the five vertices
1, n+2, 2n-1, n-2 and n-1, uniformly for all n>=4. -/
theorem mobiusRoot_deleted_iff
    (n : ℕ) (hn : 4 ≤ n) (u : Vertex n) :
    mobiusDeleted n (mobiusPlanRoot n hn) u ↔
      u.val = 1 ∨ u.val = n + 2 ∨ u.val = 2 * n - 1 ∨
        u.val = n - 2 ∨ u.val = n - 1 := by
  have hb := u.isLt
  dsimp only [mobiusDeleted, mobiusPlanRoot, mobiusDeletedOrdered]
  by_cases hle : u.val ≤ n
  · have hmin : min n u.val = u.val := min_eq_right hle
    have hmax : max n u.val = n := max_eq_left hle
    rw [hmin, hmax]
    omega
  · have hle' : n ≤ u.val := by omega
    have hmin : min n u.val = n := min_eq_left hle'
    have hmax : max n u.val = u.val := max_eq_right hle'
    rw [hmin, hmax]
    omega
/-- Numerical version of membership in the exact five target vertices. -/
theorem mem_mobiusFiveTargets_iff_val
    (n : ℕ) (hn : 4 ≤ n) (u : Vertex n) :
    u ∈ mobiusFiveTargets n hn ↔
      u.val = 1 ∨ u.val = n + 2 ∨ u.val = 2 * n - 1 ∨
        u.val = n - 2 ∨ u.val = n - 1 := by
  have hb := u.isLt
  have h1 : (u = mobiusPlanU1 n hn) ↔ u.val = 1 := by
    constructor
    · intro h
      simpa [mobiusPlanU1] using congrArg Fin.val h
    · intro h
      apply Fin.ext
      simpa [mobiusPlanU1] using h
  have h2 : (u = mobiusPlanU2 n hn) ↔ u.val = n + 2 := by
    constructor
    · intro h
      simpa [mobiusPlanU2] using congrArg Fin.val h
    · intro h
      apply Fin.ext
      simpa [mobiusPlanU2] using h
  have h3 : (u = mobiusPlanU3 n hn) ↔ u.val = 2 * n - 1 := by
    constructor
    · intro h
      simpa [mobiusPlanU3] using congrArg Fin.val h
    · intro h
      apply Fin.ext
      simpa [mobiusPlanU3] using h
  have h4 : (u = mobiusPlanU4 n hn) ↔ u.val = n - 2 := by
    constructor
    · intro h
      simpa [mobiusPlanU4] using congrArg Fin.val h
    · intro h
      apply Fin.ext
      simpa [mobiusPlanU4] using h
  have h5 : (u = mobiusPlanU5 n hn) ↔ u.val = n - 1 := by
    constructor
    · intro h
      simpa [mobiusPlanU5] using congrArg Fin.val h
    · intro h
      apply Fin.ext
      simpa [mobiusPlanU5] using h
  simp only [mobiusFiveTargets, Finset.mem_insert, h1, h2, h3, h4, h5]
  tauto

/-- The abstract `GraphPhaseOneTargets` has *exactly* the five Möbius targets. -/
theorem mobiusResidual_targets
    (n : ℕ) (hn : 4 ≤ n) :
    graphPhaseOneTargets n (mobiusResidualEdges n)
      (mobiusPlanRoot n hn) = mobiusFiveTargets n hn := by
  classical
  let a := mobiusPlanRoot n hn
  ext u
  simp only [graphPhaseOneTargets, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases hau : a = u
  · subst u
    dsimp [a] at *
    have hno : mobiusPlanRoot n hn ∉ mobiusFiveTargets n hn := by
      intro ht
      rw [mem_mobiusFiveTargets_iff_val n hn (mobiusPlanRoot n hn)] at ht
      dsimp [mobiusPlanRoot] at ht
      rcases ht with ht | ht | ht | ht | ht <;> omega
    simp [hno]
  · have hm :
        (a ≠ u ∧
          ({a, u} : Finset (Vertex n)) ∉ mobiusResidualEdges n) ↔
          mobiusDeleted n a u := by
      have hiff := mobiusResidual_pair_mem_iff n a u hau
      simp [hau, hiff]
    exact hm.trans
      ((mobiusRoot_deleted_iff n hn u).trans
        (mem_mobiusFiveTargets_iff_val n hn u).symm)

/-- Every element of the genuine residual edge family is a two-element set. -/
theorem mobiusResidual_simple
    (n : ℕ) : ∀ e, e ∈ mobiusResidualEdges n → e.card = 2 := by
  classical
  intro e he
  exact (Finset.mem_filter.mp he).2.1

/-!
The following eight numerical checks are *edge-membership propositions*, not
postulates.  The conditions n=4 and n=5 are handled separately because the
fixed root plan uses different parents in these small cases.
-/

private theorem root_zero_edge (n : ℕ) (hn : 4 ≤ n) :
    ({mobiusPlanRoot n hn, mobiusPlanZero n hn} :
        Finset (Vertex n)) ∈ mobiusResidualEdges n := by
  have hlt : (mobiusPlanZero n hn).val < (mobiusPlanRoot n hn).val := by
    simp [mobiusPlanZero, mobiusPlanRoot]
    omega
  have hnot : ¬ mobiusDeletedOrdered n
      (mobiusPlanZero n hn).val (mobiusPlanRoot n hn).val := by
    simp only [mobiusPlanZero, mobiusPlanRoot, Fin.val_mk]
    unfold mobiusDeletedOrdered
    omega
  have he := mobiusResidual_ordered_pair_mem n _ _ hlt hnot
  simpa [Finset.pair_comm] using he
private theorem root_p1_edge (n : ℕ) (hn : 4 ≤ n) :
    ({mobiusPlanRoot n hn, mobiusPlanP1 n hn} :
        Finset (Vertex n)) ∈ mobiusResidualEdges n := by
  have hlt : (mobiusPlanRoot n hn).val < (mobiusPlanP1 n hn).val := by
    simp [mobiusPlanRoot, mobiusPlanP1]
  have hnot : ¬ mobiusDeletedOrdered n
      (mobiusPlanRoot n hn).val (mobiusPlanP1 n hn).val := by
    simp only [mobiusPlanRoot, mobiusPlanP1, Fin.val_mk]
    unfold mobiusDeletedOrdered
    omega
  exact mobiusResidual_ordered_pair_mem n _ _ hlt hnot
private theorem root_two_edge (n : ℕ) (hn : 4 ≤ n) (h6 : 6 ≤ n) :
    ({mobiusPlanRoot n hn, mobiusPlanTwo n hn} :
        Finset (Vertex n)) ∈ mobiusResidualEdges n := by
  have hlt : (mobiusPlanTwo n hn).val < (mobiusPlanRoot n hn).val := by
    simp [mobiusPlanTwo, mobiusPlanRoot]
    omega
  have hnot : ¬ mobiusDeletedOrdered n
      (mobiusPlanTwo n hn).val (mobiusPlanRoot n hn).val := by
    simp only [mobiusPlanTwo, mobiusPlanRoot, Fin.val_mk]
    unfold mobiusDeletedOrdered
    omega
  have he := mobiusResidual_ordered_pair_mem n _ _ hlt hnot
  simpa [Finset.pair_comm] using he

private theorem root_p1_one_edge (n : ℕ) (hn : 4 ≤ n) :
    ({mobiusPlanU1 n hn, mobiusPlanP1 n hn} :
        Finset (Vertex n)) ∈ mobiusResidualEdges n := by
  have hlt : (mobiusPlanU1 n hn).val < (mobiusPlanP1 n hn).val := by
    simp [mobiusPlanU1, mobiusPlanP1]
    omega
  have hnot : ¬ mobiusDeletedOrdered n
      (mobiusPlanU1 n hn).val (mobiusPlanP1 n hn).val := by
    simp only [mobiusPlanU1, mobiusPlanP1, Fin.val_mk]
    unfold mobiusDeletedOrdered
    omega
  exact mobiusResidual_ordered_pair_mem n _ _ hlt hnot

private theorem second_edge (n : ℕ) (hn : 4 ≤ n) :
    ({mobiusPlanU2 n hn, mobiusPlanP2 n hn} :
        Finset (Vertex n)) ∈ mobiusResidualEdges n := by
  by_cases h4 : n = 4
  · have hlt : (mobiusPlanP1 n hn).val < (mobiusPlanU2 n hn).val := by
      simp [mobiusPlanP1, mobiusPlanU2]
    have hnot : ¬ mobiusDeletedOrdered n
        (mobiusPlanP1 n hn).val (mobiusPlanU2 n hn).val := by
      simp only [mobiusPlanP1, mobiusPlanU2, Fin.val_mk]
      unfold mobiusDeletedOrdered
      omega
    have he := mobiusResidual_ordered_pair_mem n _ _ hlt hnot
    simpa [mobiusPlanP2, h4, Finset.pair_comm] using he
  · have hlt : (mobiusPlanZero n hn).val < (mobiusPlanU2 n hn).val := by
      simp [mobiusPlanZero, mobiusPlanU2]
    have hnot : ¬ mobiusDeletedOrdered n
        (mobiusPlanZero n hn).val (mobiusPlanU2 n hn).val := by
      simp only [mobiusPlanZero, mobiusPlanU2, Fin.val_mk]
      unfold mobiusDeletedOrdered
      omega
    have he := mobiusResidual_ordered_pair_mem n _ _ hlt hnot
    simpa [mobiusPlanP2, h4, Finset.pair_comm] using he

private theorem third_edge (n : ℕ) (hn : 4 ≤ n) :
    ({mobiusPlanU3 n hn, mobiusPlanP3 n hn} :
        Finset (Vertex n)) ∈ mobiusResidualEdges n := by
  have hlt : (mobiusPlanZero n hn).val < (mobiusPlanU3 n hn).val := by
    simp [mobiusPlanZero, mobiusPlanU3]
    omega
  have hnot : ¬ mobiusDeletedOrdered n
      (mobiusPlanZero n hn).val (mobiusPlanU3 n hn).val := by
    simp only [mobiusPlanZero, mobiusPlanU3, Fin.val_mk]
    unfold mobiusDeletedOrdered
    omega
  have he := mobiusResidual_ordered_pair_mem n _ _ hlt hnot
  simpa [mobiusPlanP3, Finset.pair_comm] using he

private theorem fourth_edge (n : ℕ) (hn : 4 ≤ n) :
    ({mobiusPlanU4 n hn, mobiusPlanP4 n hn} :
        Finset (Vertex n)) ∈ mobiusResidualEdges n := by
  by_cases h4 : n = 4
  · have hlt : (mobiusPlanU4 n hn).val < (mobiusPlanU2 n hn).val := by
      simp [mobiusPlanU4, mobiusPlanU2]
      omega
    have hnot : ¬ mobiusDeletedOrdered n
        (mobiusPlanU4 n hn).val (mobiusPlanU2 n hn).val := by
      simp only [mobiusPlanU4, mobiusPlanU2, Fin.val_mk]
      unfold mobiusDeletedOrdered
      omega
    have he := mobiusResidual_ordered_pair_mem n _ _ hlt hnot
    simpa [mobiusPlanP4, h4] using he
  · have hlt : (mobiusPlanZero n hn).val < (mobiusPlanU4 n hn).val := by
      simp [mobiusPlanZero, mobiusPlanU4]
      omega
    have hnot : ¬ mobiusDeletedOrdered n
        (mobiusPlanZero n hn).val (mobiusPlanU4 n hn).val := by
      simp only [mobiusPlanZero, mobiusPlanU4, Fin.val_mk]
      unfold mobiusDeletedOrdered
      omega
    have he := mobiusResidual_ordered_pair_mem n _ _ hlt hnot
    simpa [mobiusPlanP4, h4, Finset.pair_comm] using he

private theorem fifth_edge (n : ℕ) (hn : 4 ≤ n) :
    ({mobiusPlanU5 n hn, mobiusPlanP5 n hn} :
        Finset (Vertex n)) ∈ mobiusResidualEdges n := by
  by_cases h4 : n = 4
  · have hlt : (mobiusPlanU5 n hn).val < (mobiusPlanU3 n hn).val := by
      simp [mobiusPlanU5, mobiusPlanU3]
      omega
    have hnot : ¬ mobiusDeletedOrdered n
        (mobiusPlanU5 n hn).val (mobiusPlanU3 n hn).val := by
      simp only [mobiusPlanU5, mobiusPlanU3, Fin.val_mk]
      unfold mobiusDeletedOrdered
      omega
    have he := mobiusResidual_ordered_pair_mem n _ _ hlt hnot
    simpa [mobiusPlanP5, h4] using he
  · by_cases h5 : n = 5
    · have hlt : (mobiusPlanU5 n hn).val < (mobiusPlanU2 n hn).val := by
        simp [mobiusPlanU5, mobiusPlanU2]
        omega
      have hnot : ¬ mobiusDeletedOrdered n
          (mobiusPlanU5 n hn).val (mobiusPlanU2 n hn).val := by
        simp only [mobiusPlanU5, mobiusPlanU2, Fin.val_mk]
        unfold mobiusDeletedOrdered
        omega
      have he := mobiusResidual_ordered_pair_mem n _ _ hlt hnot
      simpa [mobiusPlanP5, h4, h5] using he
    · have hlt : (mobiusPlanTwo n hn).val < (mobiusPlanU5 n hn).val := by
        simp [mobiusPlanTwo, mobiusPlanU5]
        omega
      have hnot : ¬ mobiusDeletedOrdered n
          (mobiusPlanTwo n hn).val (mobiusPlanU5 n hn).val := by
        simp only [mobiusPlanTwo, mobiusPlanU5, Fin.val_mk]
        unfold mobiusDeletedOrdered
        omega
      have he := mobiusResidual_ordered_pair_mem n _ _ hlt hnot
      simpa [mobiusPlanP5, h4, h5, Finset.pair_comm] using he

/-- All root-edge facts are now proved for *one concrete graph*, rather than
being carried as hypotheses. -/
theorem mobiusResidual_rootFacts (n : ℕ) (hn : 4 ≤ n) :
    MobiusRootEdgeFacts n hn (mobiusResidualEdges n) := by
  refine {
    targets := mobiusResidual_targets n hn
    simple := mobiusResidual_simple n
    rootZero := root_zero_edge n hn
    rootP1 := root_p1_edge n hn
    rootTwo := root_two_edge n hn
    edge1 := root_p1_one_edge n hn
    edge2 := second_edge n hn
    edge3 := third_edge n hn
    edge4 := fourth_edge n hn
    edge5 := fifth_edge n hn
  }

/-- A *hypothesis-free* five-step phase-I chain, for the explicit residual H_n. -/
theorem mobiusResidual_fiveRoot_chain (n : ℕ) (hn : 4 ≤ n) :
    ∃ L : CutComplex n,
      PairCollapseChain n (graphDualCutComplex n hn (mobiusResidualEdges n)) L ∧
      ∀ u : Vertex n, mobiusPlanRoot n hn ≠ u →
        ¬ L.IsFace (graphPhaseOneUpper n (mobiusPlanRoot n hn) u :
          Set (Vertex n)) := by
  exact mobiusFiveRootPlan_gives_chain n hn _
    (mobiusResidual_rootFacts n hn)

end StageC
end MobiusTopology
