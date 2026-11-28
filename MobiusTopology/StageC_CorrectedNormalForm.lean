import MobiusTopology.StageC_ResidualArithmeticClosure
import MobiusTopology.StageC_CriticalFacetsSurvival
import Mathlib.Tactic

namespace MobiusTopology
namespace StageC

set_option maxHeartbeats 4000000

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
theorem correctedResidual_pair_mem_iff
    (n : ℕ) (x y : Vertex n) (hxy : x ≠ y) :
    ({x, y} : Finset (Vertex n)) ∈ mobiusResidualEdgesCorrected n ↔
      ¬ mobiusDeletedCorrected n x y := by
  classical
  simp only [mobiusResidualEdgesCorrected, Finset.mem_filter,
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
      exact hnot ((mobiusDeletedCorrected_symm n x y).2 hdel)


private theorem correctedResidual_simple (n : ℕ) :
    ∀ e, e ∈ mobiusResidualEdgesCorrected n → e.card = 2 := by
  classical
  intro e he
  exact (Finset.mem_filter.mp he).2.1

private def correctedU1 (n : ℕ) (hn : 4 ≤ n) : Vertex n :=
  ⟨n+1, by omega⟩

private def correctedTargets (n : ℕ) (hn : 4 ≤ n) : Finset (Vertex n) :=
  insert (mobiusPlanU5 n hn) (insert (mobiusPlanU4 n hn)
    (insert (mobiusPlanU3 n hn) (insert (mobiusPlanU2 n hn)
      (insert (correctedU1 n hn) ∅))))

private theorem corrected_targets (n : ℕ) (hn : 4 ≤ n) :
    graphPhaseOneTargets n (mobiusResidualEdgesCorrected n)
      (mobiusPlanRoot n hn) = correctedTargets n hn := by
  classical
  ext u
  simp only [graphPhaseOneTargets, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : mobiusPlanRoot n hn = u
  · subst u
    simp [correctedTargets, correctedU1, mobiusPlanRoot, mobiusPlanU2,
      mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, Fin.ext_iff] ; omega
  · rw [correctedResidual_pair_mem_iff n _ _ h, not_not]
    rw [mobiusCorrectedRoot_deleted_iff]
    simp only [correctedTargets, Finset.mem_insert, Finset.notMem_empty, or_false]
    simp only [correctedU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4,
      mobiusPlanU5, Fin.ext_iff]
    exact by tauto

-- Concrete arithmetic membership checks are performed before constructing
-- the plan; no graph adjacency is an extra hypothesis.
private theorem corrected_plan_exists (n : ℕ) (hn : 4 ≤ n) :
    Nonempty (GraphPhaseOnePlan n hn (mobiusResidualEdgesCorrected n)
      (mobiusPlanRoot n hn) (correctedTargets n hn)) := by
  classical
  let a := mobiusPlanRoot n hn
  let u1 := correctedU1 n hn
  let u2 := mobiusPlanU2 n hn
  let u3 := mobiusPlanU3 n hn
  let u4 := mobiusPlanU4 n hn
  let u5 := mobiusPlanU5 n hn
  let p1 := mobiusPlanU1 n hn
  let p2 := u1
  let p3 := mobiusPlanZero n hn
  let p4 := mobiusPlanP4 n hn
  let p5 := mobiusPlanP5 n hn
  have arithmeticRoot (u : Vertex n) (hne : a ≠ u) :
      ({a,u} : Finset (Vertex n)) ∉ mobiusResidualEdgesCorrected n ↔
        mobiusDeletedCorrected n a u := by
    rw [correctedResidual_pair_mem_iff n a u hne, not_not]
  let q1 : GraphPhaseOnePlan n hn (mobiusResidualEdgesCorrected n) a
      (insert u1 (∅)) := by
    refine GraphPhaseOnePlan.push (priorPlan := .empty) u1 p1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u3, u4, u5, p1, p2, p3, p4, p5,
      correctedU1, mobiusPlanRoot, h4, h5, Fin.ext_iff] <;> omega
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · apply (arithmeticRoot u1 (by by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega)).2
      change mobiusDeletedCorrected n (mobiusPlanRoot n hn) u1
      rw [mobiusCorrectedRoot_deleted_iff]
      simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5] <;> omega
    · apply (correctedResidual_pair_mem_iff n u1 p1 (by by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega)).2
      by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;>
        simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, mobiusDeletedCorrected,
          mobiusDeletedOrderedCorrected] <;> omega
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · left
      apply (correctedResidual_pair_mem_iff n a p1 (by by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega)).2
      change ¬ mobiusDeletedCorrected n (mobiusPlanRoot n hn) p1
      rw [mobiusCorrectedRoot_deleted_iff]
      simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5] <;> omega
  let q2 : GraphPhaseOnePlan n hn (mobiusResidualEdgesCorrected n) a
      (insert u2 (insert u1 (∅))) := by
    refine GraphPhaseOnePlan.push (priorPlan := q1) u2 p2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · apply (arithmeticRoot u2 (by by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega)).2
      change mobiusDeletedCorrected n (mobiusPlanRoot n hn) u2
      rw [mobiusCorrectedRoot_deleted_iff]
      simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5] <;> omega
    · apply (correctedResidual_pair_mem_iff n u2 p2 (by by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega)).2
      by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;>
        simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, mobiusDeletedCorrected,
          mobiusDeletedOrderedCorrected] <;> omega
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · right
      simp [p2]
  let q3 : GraphPhaseOnePlan n hn (mobiusResidualEdgesCorrected n) a
      (insert u3 (insert u2 (insert u1 (∅)))) := by
    refine GraphPhaseOnePlan.push (priorPlan := q2) u3 p3 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · apply (arithmeticRoot u3 (by by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega)).2
      change mobiusDeletedCorrected n (mobiusPlanRoot n hn) u3
      rw [mobiusCorrectedRoot_deleted_iff]
      simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5] <;> omega
    · apply (correctedResidual_pair_mem_iff n u3 p3 (by by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega)).2
      by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;>
        simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, mobiusDeletedCorrected,
          mobiusDeletedOrderedCorrected] <;> omega
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · left
      apply (correctedResidual_pair_mem_iff n a p3 (by by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega)).2
      change ¬ mobiusDeletedCorrected n (mobiusPlanRoot n hn) p3
      rw [mobiusCorrectedRoot_deleted_iff]
      simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5] <;> omega
  let q4 : GraphPhaseOnePlan n hn (mobiusResidualEdgesCorrected n) a
      (insert u4 (insert u3 (insert u2 (insert u1 (∅))))) := by
    refine GraphPhaseOnePlan.push (priorPlan := q3) u4 p4 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · apply (arithmeticRoot u4 (by by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega)).2
      change mobiusDeletedCorrected n (mobiusPlanRoot n hn) u4
      rw [mobiusCorrectedRoot_deleted_iff]
      simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5] <;> omega
    · apply (correctedResidual_pair_mem_iff n u4 p4 (by by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega)).2
      by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;>
        simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, mobiusDeletedCorrected,
          mobiusDeletedOrderedCorrected] <;> omega
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · by_cases h4 : n = 4
      · right
        simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4]
      · by_cases h5 : n = 5
        · left
          apply (correctedResidual_pair_mem_iff n a p4 (by by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega)).2
          change ¬ mobiusDeletedCorrected n (mobiusPlanRoot n hn) p4
          rw [mobiusCorrectedRoot_deleted_iff]
          simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5] <;> omega
        · left
          apply (correctedResidual_pair_mem_iff n a p4 (by by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega)).2
          change ¬ mobiusDeletedCorrected n (mobiusPlanRoot n hn) p4
          rw [mobiusCorrectedRoot_deleted_iff]
          simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5] <;> omega
  let q5 : GraphPhaseOnePlan n hn (mobiusResidualEdgesCorrected n) a
      (insert u5 (insert u4 (insert u3 (insert u2 (insert u1 (∅)))))) := by
    refine GraphPhaseOnePlan.push (priorPlan := q4) u5 p5 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · apply (arithmeticRoot u5 (by by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega)).2
      change mobiusDeletedCorrected n (mobiusPlanRoot n hn) u5
      rw [mobiusCorrectedRoot_deleted_iff]
      simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5] <;> omega
    · apply (correctedResidual_pair_mem_iff n u5 p5 (by by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega)).2
      by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;>
        simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, mobiusDeletedCorrected,
          mobiusDeletedOrderedCorrected] <;> omega
    · by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega
    · by_cases h4 : n = 4
      · right
        simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4]
      · by_cases h5 : n = 5
        · right
          simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5]
        · left
          apply (correctedResidual_pair_mem_iff n a p5 (by by_cases h4 : n = 4 <;> by_cases h5 : n = 5 <;> simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5, Fin.ext_iff] <;> omega)).2
          change ¬ mobiusDeletedCorrected n (mobiusPlanRoot n hn) p5
          rw [mobiusCorrectedRoot_deleted_iff]
          simp [a, u1, u2, u3, u4, u5, p1, p2, p3, p4, p5, correctedU1, mobiusPlanRoot, mobiusPlanU1, mobiusPlanU2, mobiusPlanU3, mobiusPlanU4, mobiusPlanU5, mobiusPlanZero, mobiusPlanTwo, mobiusPlanP4, mobiusPlanP5, h4, h5] <;> omega
  exact ⟨q5⟩

noncomputable def correctedCanonicalPlan (n : ℕ) (hn : 4 ≤ n) :
    GraphPhaseOnePlan n hn (mobiusResidualEdgesCorrected n)
      (mobiusPlanRoot n hn)
      (graphPhaseOneTargets n (mobiusResidualEdgesCorrected n)
        (mobiusPlanRoot n hn)) := by
  rw [corrected_targets n hn]
  exact Classical.choice (corrected_plan_exists n hn)

noncomputable def correctedConeNormalForm (n : ℕ) (hn : 4 ≤ n) :
    ConeCellsNormalForm n :=
  (correctedCanonicalPlan n hn).predictedConeNormalForm (correctedResidual_simple n)

theorem correctedResidual_normal_form (n : ℕ) (hn : 4 ≤ n) :
    ∃ L : CutComplex n,
      PairCollapseChain n (graphDualCutComplex n hn (mobiusResidualEdgesCorrected n)) L ∧
      (∀ s : Finset (Vertex n), L.IsFace (s : Set (Vertex n)) ↔
        (correctedConeNormalForm n hn).complex.IsFace (s : Set (Vertex n))) := by
  obtain ⟨L, hchain, _, hfaces⟩ :=
    (correctedCanonicalPlan n hn).exists_predicted_cone_normal_form
      (correctedResidual_simple n)
  exact ⟨L, hchain, hfaces⟩

theorem actualResidual_normal_form (n : ℕ) (hn : 4 ≤ n) :
    ∃ L : CutComplex n,
      PairCollapseChain n (graphDualCutComplex n hn (fifthStageFinalEdges n hn)) L ∧
      (∀ s : Finset (Vertex n), L.IsFace (s : Set (Vertex n)) ↔
        (correctedConeNormalForm n hn).complex.IsFace (s : Set (Vertex n))) := by
  rw [actualResidual_eq_corrected n hn]
  exact correctedResidual_normal_form n hn

-- Every endpoint used by a prefix is either processed or root-adjacent.
private theorem plan_endpoint_accounting
    {n : ℕ} {hn : 4 ≤ n} {edges : Finset (Finset (Vertex n))}
    {a : Vertex n} {D : Finset (Vertex n)}
    (plan : GraphPhaseOnePlan n hn edges a D) :
    ∀ e ∈ plan.parentEdges, ∀ v ∈ e,
      v ∈ D ∨ ({a,v} : Finset (Vertex n)) ∈ edges := by
  induction plan with
  | empty => simp [GraphPhaseOnePlan.parentEdges]
  | push u parent hau hap hup hnot hedge hnew hparent ih =>
    intro e he v hv
    dsimp only [GraphPhaseOnePlan.parentEdges] at he
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Or.inl (Finset.mem_insert_self _ _)
      · have hvp : v = parent := by simpa using hv
        subst v
        rcases hparent with h | h
        · exact Or.inr h
        · exact Or.inl (Finset.mem_insert_of_mem h)
    · rcases ih e he v hv with h | h
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · exact Or.inr h

private theorem plan_parentEdges_card
    {n : ℕ} {hn : 4 ≤ n} {edges : Finset (Finset (Vertex n))}
    {a : Vertex n} {D : Finset (Vertex n)}
    (plan : GraphPhaseOnePlan n hn edges a D) :
    plan.parentEdges.card = D.card := by
  classical
  induction plan with
  | empty => simp [GraphPhaseOnePlan.parentEdges]
  | @push D prior u parent hau hap hup hnot hedge hnew hparent ih =>
    have hfresh : ({u,parent} : Finset (Vertex n)) ∉ prior.parentEdges := by
      intro he
      rcases plan_endpoint_accounting prior _ he u (by simp) with h | h
      · exact hnew h
      · exact hnot h
    change (insert ({u,parent} : Finset (Vertex n)) prior.parentEdges).card =
      (insert u D).card
    rw [Finset.card_insert_of_notMem hfresh, Finset.card_insert_of_notMem hnew, ih]

private theorem rootStar_card_add_targets
    (n : ℕ) (edges : Finset (Finset (Vertex n))) (a : Vertex n)
    (hsimple : ∀ e, e ∈ edges → e.card = 2) :
    (graphRootStarEdges n edges a).card +
      (graphPhaseOneTargets n edges a).card + 1 = 2*n := by
  classical
  let V : Finset (Vertex n) := Finset.univ.erase a
  let D := graphPhaseOneTargets n edges a
  have hsub : D ⊆ V := by
    intro u hu
    have hne := (Finset.mem_filter.mp hu).2.1
    simp [V, Ne.symm hne]
  have hmem (u : Vertex n) : u ∈ V \ D ↔
      u ≠ a ∧ ({a,u} : Finset (Vertex n)) ∈ edges := by
    simp [V, D, graphPhaseOneTargets, ne_comm] <;> tauto
  have himage : graphRootStarEdges n edges a =
      (V \ D).image (fun u => ({a,u} : Finset (Vertex n))) := by
    ext e
    constructor
    · intro he
      obtain ⟨he, ha⟩ := Finset.mem_filter.mp he
      obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp (hsimple _ he)
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_image.mpr ⟨y, (hmem y).2 ⟨hxy.symm, he⟩, rfl⟩
      · have hay : a = y := by simpa using ha
        subst y
        exact Finset.mem_image.mpr ⟨x, (hmem x).2 ⟨hxy, by simpa [Finset.pair_comm] using he⟩,
          Finset.pair_comm _ _⟩
    · intro he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨((hmem u).1 hu).2, by simp⟩
  have hinj : Set.InjOn (fun u : Vertex n => ({a,u} : Finset (Vertex n)))
      (↑(V \ D) : Set (Vertex n)) := by
    intro x hx y hy hxy
    have hxa : x ≠ a := ((hmem x).1 hx).1
    have hya : y ≠ a := ((hmem y).1 hy).1
    have heq :
        ({a, x} : Finset (Vertex n)) = {a, y} := hxy
    have hxmem₀ : x ∈ ({a, x} : Finset (Vertex n)) := by
      simp
    have hxmem : x ∈ ({a, y} : Finset (Vertex n)) :=
      heq ▸ hxmem₀
    rcases Finset.mem_insert.mp hxmem with hxa' | hxy'
    · exact False.elim (hxa hxa')
    · exact Finset.mem_singleton.mp hxy'
  rw [himage, Finset.card_image_of_injOn hinj]
  have hcount := Finset.card_sdiff_add_card_eq_card hsub
  have hV : V.card + 1 = 2*n := by
    have h := Finset.card_erase_add_one (Finset.mem_univ a)
    simpa [V, Vertex] using h
  change (V \ D).card + D.card + 1 = 2*n
  omega

private theorem completePlan_spanning_card
    {n : ℕ} {hn : 4 ≤ n} {edges : Finset (Finset (Vertex n))}
    {a : Vertex n}
    (plan : GraphPhaseOnePlan n hn edges a (graphPhaseOneTargets n edges a))
    (hsimple : ∀ e, e ∈ edges → e.card = 2) :
    plan.spanningEdges.card + 1 = 2*n := by
  classical
  have hdis : Disjoint (graphRootStarEdges n edges a) plan.parentEdges := by
    apply Finset.disjoint_left.mpr
    intro e he hp
    exact plan.root_not_mem_parentEdges e hp (Finset.mem_filter.mp he).2
  unfold GraphPhaseOnePlan.spanningEdges
  rw [Finset.card_union_of_disjoint hdis, plan_parentEdges_card plan]
  exact rootStar_card_add_targets n edges a hsimple

theorem correctedNormalForm_critical_count (n : ℕ) (hn : 4 ≤ n) :
    (correctedConeNormalForm n hn).critical.card = 2*n*n - 8*n + 1 := by
  classical
  let E := mobiusResidualEdgesCorrected n
  let a := mobiusPlanRoot n hn
  let plan := correctedCanonicalPlan n hn
  have hgood := plan.spanningEdges_hgood (correctedResidual_simple n)
  have hinj : Set.InjOn (fun e : Finset (Vertex n) => graphPhaseTwoLower n a e)
      (↑(E \ plan.spanningEdges) : Set (Finset (Vertex n))) := by
    intro e he f hf h
    exact graphPhaseTwoLower_injective_root_free n a e f
      (hgood e he).2 (hgood f hf).2 h
  change ((E \ plan.spanningEdges).image (fun e => graphPhaseTwoLower n a e)).card = _
  rw [Finset.card_image_of_injOn hinj]
  have hsum := Finset.card_sdiff_add_card_eq_card plan.spanningEdges_subset_edges
  have htree := completePlan_spanning_card plan (correctedResidual_simple n)
  have hE : E.card = 2*n*n - 6*n := by
    change (mobiusResidualEdgesCorrected n).card = _
    rw [← actualResidual_eq_corrected n hn]
    exact (fifthStage_graph_topology n hn).2.2.1
  have hmul : 8*n ≤ 2*n*n := by
    have h := Nat.mul_le_mul_right n (show 8 ≤ 2*n by omega)
    simpa [Nat.mul_assoc] using h
  change (E \ plan.spanningEdges).card + plan.spanningEdges.card = E.card at hsum
  omega

theorem correctedNormalForm_dimension (n : ℕ) (hn : 4 ≤ n) :
    (correctedConeNormalForm n hn).dimension = 2*n-4 := rfl

#print axioms correctedResidual_normal_form
#print axioms actualResidual_normal_form
#print axioms correctedNormalForm_critical_count
#print axioms correctedNormalForm_dimension

end StageC
end MobiusTopology
