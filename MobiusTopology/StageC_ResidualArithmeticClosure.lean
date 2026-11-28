import MobiusTopology.StageC_ResidualArithmeticIdentiy
import Mathlib.Tactic

/-!
Arithmetic closure for the residual graph of the Möbius-topology construction.
-/

namespace MobiusTopology
namespace StageC

private theorem residual_pair_values {n : ℕ} (u v a b : Vertex n)
    (huv : u ≠ v) :
    ({u, v} : Finset (Vertex n)) = {a, b} ↔
      (u.val = a.val ∧ v.val = b.val) ∨
      (u.val = b.val ∧ v.val = a.val) := by
  classical
  constructor
  · intro h
    have hu : u ∈ ({a,b} : Finset (Vertex n)) := by rw [← h]; simp
    have hv : v ∈ ({a,b} : Finset (Vertex n)) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with ha | hb <;> rcases hv with hc | hd
    · exact False.elim (huv (ha.trans hc.symm))
    · exact Or.inl ⟨congrArg Fin.val ha, congrArg Fin.val hd⟩
    · exact Or.inr ⟨congrArg Fin.val hb, congrArg Fin.val hc⟩
    · exact False.elim (huv (hb.trans hd.symm))
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · rw [Fin.ext ha, Fin.ext hb]
    · rw [Fin.ext ha, Fin.ext hb]
      exact Finset.pair_comm _ _

/-- Exact indexed arithmetic, first with increasing endpoints. -/
theorem stageFiveDeletedEdges_ordered_corrected
    (n : ℕ) (hn : 4 ≤ n) (u v : Vertex n)
    (huv : u.val < v.val) :
    ({u,v} : Finset (Vertex n)) ∈ stageFiveDeletedEdges n hn ↔
      mobiusDeletedOrderedCorrected n u.val v.val := by
  classical
  have hu := u.isLt
  have hv := v.isLt
  have hne : u ≠ v := by intro h; subst v; omega
  have rot (i : Fin n) (k : ℕ) (hk : k ≤ 2) :
      (squareRotation n hn i (⟨k, by omega⟩ : Vertex n)).val = i.val + k :=
    rotated_small_vertex_val n hn i k hk
  have idx (k : ℕ) (hk : k < 2*n) : (squareIndexVertex n hn k).val = k :=
    Nat.mod_eq_of_lt hk
  have p (i : Fin n) :
      ({u,v} : Finset (Vertex n)) = secondStagePathEdge n hn i ↔
      u.val = i.val ∧ v.val = i.val + 2 := by
    unfold secondStagePathEdge
    rw [residual_pair_values u v _ _ hne, rot i 0 (by omega), rot i 2 (by omega)]
    omega
  have t (i : Fin n) :
      ({u,v} : Finset (Vertex n)) = secondStageThirdCycleEdge n hn i ↔
      u.val = i.val + 1 ∧ v.val = i.val + 2 := by
    unfold secondStageThirdCycleEdge
    rw [residual_pair_values u v _ _ hne, rot i 1 (by omega), rot i 2 (by omega)]
    omega
  have z : ({u,v} : Finset (Vertex n)) = secondStageLastEdge n hn ↔
      u.val = 0 ∧ v.val = n+1 := by
    unfold secondStageLastEdge
    rw [residual_pair_values u v _ _ hne, idx 0 (by omega), idx (n+1) (by omega)]
    omega
  have r (i : Fin n) :
      ({u,v} : Finset (Vertex n)) = secondStageFourthRimEdge n hn i ↔
      (if i.val = 0 then u.val = 1 ∧ v.val = 2*n-1
       else if i.val+1 = n then u.val = 0 ∧ v.val = 2*n-2
       else u.val = n+i.val-1 ∧ v.val = n+i.val+1) := by
    have hi := i.isLt
    unfold secondStageFourthRimEdge
    rw [residual_pair_values u v _ _ hne, secondStageFourthRimRight_val,
      secondStageFourthRimLeft_val]
    by_cases h0 : i.val = 0 <;> by_cases hl : i.val+1 = n <;>
      simp only [h0, hl, ite_true, ite_false] <;> omega
  have l (i : Fin n) :
      ({u,v} : Finset (Vertex n)) = secondStageFourthLeftEdgeAdjusted n hn i ↔
      (if i.val = 0 then u.val = n ∧ v.val = 2*n-1
       else if i.val = 1 then u.val = n ∧ v.val = n+1
       else u.val = i.val ∧ v.val = n+i.val-1) := by
    have hi := i.isLt
    by_cases h1 : i.val = 1
    · simp only [secondStageFourthLeftEdgeAdjusted, h1, ite_true]
      rw [residual_pair_values u v _ _ hne, secondStageFourthRimCenter_val,
        secondStageFourthRimLeft_val]
      simp [h1]; omega
    · simp only [secondStageFourthLeftEdgeAdjusted, h1, ite_false,
        secondStageFourthLeftEdge]
      rw [residual_pair_values u v _ _ hne, secondStageFourthRimLeft_val,
        secondStageFourthSpokeVertex_val]
      by_cases h0 : i.val = 0 <;> simp only [h0, ite_true, ite_false] <;> omega
  have s (i : Fin n) :
      ({u,v} : Finset (Vertex n)) = secondStageFourthRightEdgeAdjusted n hn i ↔
      (if i.val = 0 then u.val = 0 ∧ v.val = 1
       else if i.val+1 = n then u.val = 0 ∧ v.val = n-1
       else u.val = i.val ∧ v.val = n+i.val+1) := by
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · simp only [secondStageFourthRightEdgeAdjusted, h0, ite_true]
      rw [residual_pair_values u v _ _ hne, secondStageFourthRimCenter_val,
        secondStageFourthRimRight_val]
      simp [h0]; omega
    · simp only [secondStageFourthRightEdgeAdjusted, h0, ite_false,
        secondStageFourthRightEdge]
      rw [residual_pair_values u v _ _ hne, secondStageFourthRimRight_val,
        secondStageFourthSpokeVertex_val]
      by_cases hl : i.val+1 = n <;> simp only [h0, hl, ite_true, ite_false] <;> omega
  rw [mem_stageFiveDeletedEdges_iff]
  unfold mobiusDeletedOrderedCorrected
  constructor
  · rintro (⟨i,he⟩ | ⟨i,hi,he⟩ | he | ⟨i,he⟩ | ⟨k,he⟩)
    · have hi := i.isLt
      have hh := (p i).1 he
      omega
    · have hi' := (mem_secondStageThirdCycleIndices_iff n i).1 hi
      have hh := (t i).1 he
      omega
    · have hh := z.1 he
      omega
    · have hi := i.isLt
      have hh := (r i).1 he
      by_cases h0 : i.val = 0 <;> by_cases hl : i.val+1 = n <;>
        simp only [h0, hl, ite_true, ite_false] at hh <;> omega
    · cases k with
      | inl i =>
        have hi := i.isLt
        have hh := (l i).1 he
        by_cases h0 : i.val = 0
        · simp only [h0, ite_true] at hh
          right; right; right; left
          omega
        · by_cases h1 : i.val = 1
          · simp only [h1, ite_true] at hh
            right; right; left
            exact ⟨hh.2.trans
              (congrArg (fun k : ℕ => k + 1) hh.1.symm),
              Nat.le_of_eq hh.1⟩
          · simp only [h0, h1, ite_false] at hh
            right; right; right; left
            omega
      | inr i =>
        have hi := i.isLt
        have hh := (s i).1 he
        by_cases h0 : i.val = 0 <;> by_cases hl : i.val+1 = n <;>
          simp only [h0, hl, ite_true, ite_false] at hh <;> omega
  · rintro (hd | hd | ⟨hd, hb⟩ | ⟨hd, hlo, hhi⟩ | ⟨hd,hb⟩ | ⟨ha,hb⟩)
    · by_cases h : u.val < n
      · exact Or.inl ⟨⟨u.val,h⟩, (p _).2 ⟨rfl,hd⟩⟩
      · right; right; right; left
        let i : Fin n := ⟨u.val-n+1, by omega⟩
        refine ⟨i,(r i).2 ?_⟩
        have h0 : i.val ≠ 0 := by dsimp [i]; omega
        have hl : i.val+1 ≠ n := by dsimp [i]; omega
        simp only [h0, hl, ite_false]
        dsimp [i]
        omega
    · right; right; right; left
      by_cases h : u.val = 0
      · let i : Fin n := ⟨n-1, by omega⟩
        refine ⟨i,(r i).2 ?_⟩
        have h0 : i.val ≠ 0 := by dsimp [i]; omega
        have hl : i.val+1 = n := by dsimp [i]; omega
        simp only [h0, hl, ite_false, ite_true]
        omega
      · refine ⟨⟨0,by omega⟩,(r _).2 ?_⟩
        simp; omega
    · by_cases h0 : u.val = 0
      · right; right; right; right
        refine ⟨Sum.inr (⟨0,by omega⟩ : Fin n),(s _).2 ?_⟩
        simp [h0,hd]
      · by_cases hN : u.val = n
        · right; right; right; right
          refine ⟨Sum.inl (⟨1,by omega⟩ : Fin n),(l _).2 ?_⟩
          simp [hN,hd]
        · right; left
          let i : Fin n := ⟨u.val-1,by omega⟩
          refine ⟨i,(mem_secondStageThirdCycleIndices_iff n i).2 ?_,(t i).2 ?_⟩ <;>
            dsimp [i] <;> omega
    · right; right; right; right
      by_cases hN : u.val = n
      · refine ⟨Sum.inl (⟨0,by omega⟩ : Fin n),(l _).2 ?_⟩
        simp; omega
      · let i : Fin n := ⟨u.val,by omega⟩
        refine ⟨Sum.inl i,(l i).2 ?_⟩
        have h0 : i.val ≠ 0 := by dsimp [i]; omega
        have h1 : i.val ≠ 1 := by dsimp [i]; omega
        simp only [h0,h1,ite_false]
        dsimp [i]
        omega
    · by_cases h0 : u.val = 0
      · exact Or.inr (Or.inr (Or.inl (z.2 (by omega))))
      · right; right; right; right
        let i : Fin n := ⟨u.val,by omega⟩
        refine ⟨Sum.inr i,(s i).2 ?_⟩
        have h0' : i.val ≠ 0 := h0
        have hl : i.val+1 ≠ n := by dsimp [i]; omega
        simp only [h0',hl,ite_false]
        dsimp [i]
        omega
    · right; right; right; right
      let i : Fin n := ⟨n-1,by omega⟩
      refine ⟨Sum.inr i,(s i).2 ?_⟩
      have h0 : i.val ≠ 0 := by dsimp [i]; omega
      have hl : i.val+1 = n := by dsimp [i]; omega
      simp only [h0,hl,ite_false,ite_true]
      exact ⟨ha,hb⟩

/-- Discharges the previous explicit hindex hypothesis. -/
theorem stageFiveDeletedEdges_corrected_index
    (n : ℕ) (hn : 4 ≤ n) (u v : Vertex n) (huv : u ≠ v) :
    ({u,v} : Finset (Vertex n)) ∈ stageFiveDeletedEdges n hn ↔
      mobiusDeletedCorrected n u v := by
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · unfold mobiusDeletedCorrected
    rw [min_eq_left (Nat.le_of_lt h), max_eq_right (Nat.le_of_lt h)]
    exact stageFiveDeletedEdges_ordered_corrected n hn u v h
  · rw [Finset.pair_comm u v, mobiusDeletedCorrected_symm n u v]
    unfold mobiusDeletedCorrected
    rw [min_eq_left (Nat.le_of_lt h), max_eq_right (Nat.le_of_lt h)]
    exact stageFiveDeletedEdges_ordered_corrected n hn v u h

/-- Unconditional equality for every n >= 4. -/
theorem actualResidual_eq_corrected
    (n : ℕ) (hn : 4 ≤ n) :
    fifthStageFinalEdges n hn = mobiusResidualEdgesCorrected n :=
  actualResidual_eq_corrected_of_indexed_arithmetic n hn
    (stageFiveDeletedEdges_corrected_index n hn)

/-- The original dual collapses onto the corrected graph. -/
theorem originalDual_to_correctedResidualGraph
    (n : ℕ) (hn : 4 ≤ n) :
    Relation.ReflTransGen (OneStepCollapse n)
      (mobiusDualComplex n)
      (graphSimpleCutComplex n (mobiusResidualEdgesCorrected n)) := by
  rw [← actualResidual_eq_corrected n hn]
  exact originalDual_to_actualResidualGraph n hn

#print axioms actualResidual_eq_corrected
#print axioms originalDual_to_correctedResidualGraph

end StageC
end MobiusTopology
