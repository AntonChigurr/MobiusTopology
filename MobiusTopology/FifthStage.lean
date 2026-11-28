
/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.
-/

import MobiusTopology.SpokeCollapseSequence
import MobiusTopology.SurvivingEdgeAccounting
import MobiusTopology.DualFaceCounts

/-! ### 1. Close the previously missing chain from the original dual -/

namespace MobiusTopology

/-- Every intermediate path-complex step belongs to an actual finite chain. -/
theorem fifthStage_path_chain
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (stageComplex n hn n)
      (secondStagePathChain n hn n) := by
  have hchain :
      ∀ k : ℕ, k ≤ n →
        Relation.ReflTransGen (OneStepCollapse n)
          (secondStagePathChain n hn 0)
          (secondStagePathChain n hn k) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact Relation.ReflTransGen.refl
    | succ k ih =>
        intro hk
        have hkn : k < n := by omega
        apply Relation.ReflTransGen.tail (ih (by omega))
        refine ⟨secondStagePathEdge n hn ⟨k, hkn⟩,
          secondStagePathTriangle n hn ⟨k, hkn⟩,
          secondStagePathChain_pair n hn k hkn, ?_⟩
        exact (secondStagePathChain_step n hn k hkn).symm
  rw [← secondStagePathChain_zero n hn]
  exact hchain n le_rfl

/-- **Non-vacuous global collapse certificate**: the entire actual
Alexander dual, not just an arbitrary intermediate complex, collapses to
the terminal one-dimensional complex. -/
theorem fifthStage_dual_to_graph_chain
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (mobiusDualComplex n)
      (fourthSpokeAfter n hn Finset.univ) := by
  exact Relation.ReflTransGen.trans
    (stage_collapse_chain n hn)
    (Relation.ReflTransGen.trans
      (fifthStage_path_chain n hn)
      (Relation.ReflTransGen.trans
        (secondStageThirdCycle_reaches_final n hn)
        (fourthSpoke_chain_from_third n hn)))

/-! ### 2. Actual finite graph and its edge family -/

/-- The one-skeleton of an arbitrary face-complex on `Fin (2n)`. -/
def fifthStageSkeleton (n : ℕ) (K : CutComplex n) :
    SimpleGraph (Vertex n) where
  Adj := fun a b =>
    a ≠ b ∧ K.IsFace ({a, b} : Set (Vertex n))
  symm := ⟨by
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    simpa only [Set.pair_comm] using h.2⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

/-- The actual terminal simplicial graph. -/
noncomputable def fifthStageGraph (n : ℕ) (hn : n ≥ 4) :
    SimpleGraph (Vertex n) :=
  fifthStageSkeleton n (fourthSpokeAfter n hn Finset.univ)

theorem fifthStageGraph_adj_iff
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n) :
    (fifthStageGraph n hn).Adj a b ↔
      a ≠ b ∧
      (fourthSpokeAfter n hn Finset.univ).IsFace
        ({a, b} : Set (Vertex n)) := by
  rfl

/-- All (unordered) two-element faces of any finite face-complex. -/
noncomputable def fifthStageEdgeFaces
    (n : ℕ) (K : CutComplex n) :
    Finset (Finset (Vertex n)) := by
  classical
  exact (Finset.univ : Finset (Finset (Vertex n))).filter
    (fun e => e.card = 2 ∧ K.IsFace (e : Set (Vertex n)))

theorem mem_fifthStageEdgeFaces_iff
    (n : ℕ) (K : CutComplex n) (e : Finset (Vertex n)) :
    e ∈ fifthStageEdgeFaces n K ↔
      e.card = 2 ∧ K.IsFace (e : Set (Vertex n)) := by
  classical
  simp [fifthStageEdgeFaces]

/-- The number of unoriented edges in a simplicial complex. -/
noncomputable def fifthStageEdgeCount
    (n : ℕ) (K : CutComplex n) : ℕ :=
  (fifthStageEdgeFaces n K).card

/-- Edges of the terminal graph are exactly the terminal 2-faces. -/
noncomputable def fifthStageFinalEdges
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  fifthStageEdgeFaces n (fourthSpokeAfter n hn Finset.univ)

/-- Ambient vertex type has exactly 2n elements. Actual vertex survival
will be addressed below, rather than inferred from the ambient type. -/
theorem fifthStage_ambient_vertex_card (n : ℕ) :
    Fintype.card (Vertex n) = 2 * n := by
  simp [Vertex]

/-- The terminal complex has no simplex of cardinality 3 or more. -/
theorem fifthStage_graph_dimension_bound
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n))
    (hs : (fourthSpokeAfter n hn Finset.univ).IsFace
      (s : Set (Vertex n))) :
    s.card ≤ 2 :=
  fourthSpokeAfter_full_card_le_two n hn s hs

/-! ### 3. A general exact edge-deletion lemma -/

private theorem fifthStageEdgeFaces_collapsed
    (n : ℕ) (K : CutComplex n)
    (e t : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K e t)
    (he : e.card = 2) :
    fifthStageEdgeFaces n (collapsedComplex n K e t hp) =
      (fifthStageEdgeFaces n K).erase e := by
  classical
  have ht : t.card = 3 := by
    have hc := hp.2.2.2.2.1
    omega
  ext s
  rw [mem_fifthStageEdgeFaces_iff]
  simp only [Finset.mem_erase, mem_fifthStageEdgeFaces_iff]
  change
    (s.card = 2 ∧ K.IsFace (s : Set (Vertex n)) ∧
      (s : Set (Vertex n)) ≠ (e : Set (Vertex n)) ∧
      (s : Set (Vertex n)) ≠ (t : Set (Vertex n))) ↔
    (s ≠ e ∧ s.card = 2 ∧ K.IsFace (s : Set (Vertex n)))
  constructor
  · rintro ⟨hcard, hface, hne, _⟩
    exact ⟨by
      intro hEq
      exact hne (congrArg (fun x : Finset (Vertex n) =>
        (x : Set (Vertex n))) hEq), hcard, hface⟩
  · rintro ⟨hne, hcard, hface⟩
    refine ⟨hcard, hface, ?_, ?_⟩
    · intro hEq
      exact hne (Finset.coe_inj.mp hEq)
    · intro hEq
      have hc : s.card = t.card :=
        congrArg Finset.card (Finset.coe_inj.mp hEq)
      omega

/-- A genuine elementary collapse of an edge against a triangle removes
**exactly one** unordered edge; no additional edge is silently lost. -/
theorem fifthStageEdgeCount_collapsed
    (n : ℕ) (K : CutComplex n)
    (e t : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K e t)
    (he : e.card = 2) :
    fifthStageEdgeCount n (collapsedComplex n K e t hp) + 1 =
      fifthStageEdgeCount n K := by
  classical
  have hmem : e ∈ fifthStageEdgeFaces n K :=
    (mem_fifthStageEdgeFaces_iff n K e).2 ⟨he, hp.1⟩
  unfold fifthStageEdgeCount
  rw [fifthStageEdgeFaces_collapsed n K e t hp he]
  exact Finset.card_erase_add_one hmem

/-! ### 4. General indexing lemma for many independent collapses -/

private theorem fifthStage_indexed_edge_count
    (n : ℕ) {α : Type*} [DecidableEq α]
    (F : Finset α → CutComplex n)
    (edge coface : α → Finset (Vertex n))
    (hcard : ∀ i : α, (edge i).card = 2)
    (hpair : ∀ (S : Finset α) (i : α) (_hi : i ∉ S),
       IsElementaryCollapsePair n (F S) (edge i) (coface i))
    (hstep : ∀ (S : Finset α) (i : α) (hi : i ∉ S),
       F (insert i S) =
         collapsedComplex n (F S) (edge i) (coface i)
           (hpair S i hi))
    (S : Finset α) :
    fifthStageEdgeCount n (F S) + S.card =
      fifthStageEdgeCount n (F ∅) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hnot ih =>
      have hdrop :
          fifthStageEdgeCount n (F (insert i T)) + 1 =
            fifthStageEdgeCount n (F T) := by
        rw [hstep T i hnot]
        exact fifthStageEdgeCount_collapsed n (F T)
          (edge i) (coface i) (hpair T i hnot) (hcard i)
      have hsz : (insert i T).card = T.card + 1 :=
        Finset.card_insert_of_notMem hnot
      omega

/-! ### 5. The exact number of edges after the indexed path collapses -/

/-- All n path collapses remove exactly n edges. -/
theorem fifthStage_path_edge_count
    (n : ℕ) (hn : n ≥ 4) :
    fifthStageEdgeCount n (secondStagePathChain n hn n) + n =
      (2 * n).choose 2 := by
  classical
  have h := fifthStage_indexed_edge_count n
    (fun S : Finset (Fin n) => secondStageAfter n hn S)
    (secondStagePathEdge n hn)
    (secondStagePathTriangle n hn)
    (secondStagePathEdge_card_two n hn)
    (secondStageAfter_pair_of_not_mem n hn)
    (secondStageAfter_insert_eq_collapse n hn)
    (Finset.univ : Finset (Fin n))
  have hbase :
      fifthStageEdgeCount n (secondStageAfter n hn ∅) =
        (2 * n).choose 2 := by
    have hzero : secondStageAfter n hn ∅ =
        stageComplex n hn n := by
      simpa [secondStagePathChain, secondStageIndexPrefix_zero]
        using (secondStagePathChain_zero n hn)
    rw [hzero]
    have hfaces :
        fifthStageEdgeFaces n (stageComplex n hn n) =
          finalStagePairs n hn := by
      classical
      ext s
      rw [mem_fifthStageEdgeFaces_iff]
      simp [finalStagePairs, Finset.mem_powersetCard]
    change (fifthStageEdgeFaces n (stageComplex n hn n)).card = _
    rw [hfaces]
    exact finalStagePairs_card_choose n hn
  rw [← secondStagePathChain_full n hn] at h
  rw [hbase] at h
  simpa using h

/-! ### 6. All n third-cycle collapses also remove n distinct edges -/

/-- The pre-third-cycle edge family is the exact edge set in the
post-path complex, not a fabricated or overcounted family. -/
theorem fifthStage_third_base_edge_count
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleBaseEdges n hn).card =
      fifthStageEdgeCount n (secondStagePathChain n hn n) := by
  rfl

theorem fifthStage_third_final_edge_count
    (n : ℕ) (hn : n ≥ 4) :
    fifthStageEdgeCount n (secondStageThirdCycleFinal n hn) + n =
      fifthStageEdgeCount n (secondStagePathChain n hn n) := by
  change (secondStageThirdCycleFinalEdges n hn).card + n =
    (secondStageThirdCycleBaseEdges n hn).card
  exact secondStageThirdCycleFinalEdges_card_add n hn

/-! ### 7. All n rim collapses remove exactly n edges -/

theorem fifthStage_rim_edge_count
    (n : ℕ) (hn : n ≥ 4) :
    fifthStageEdgeCount n
      (secondStageFourthRimAfter n hn Finset.univ) + n =
    fifthStageEdgeCount n (secondStageThirdCycleFinal n hn) := by
  classical
  have h := fifthStage_indexed_edge_count n
    (fun S : Finset (Fin n) => secondStageFourthRimAfter n hn S)
    (secondStageFourthRimEdge n hn)
    (secondStageFourthRimTriangle n hn)
    (secondStageFourthRimEdge_card_two n hn)
    (secondStageFourthRimPair_after n hn)
    (secondStageFourthRimAfter_insert_eq_collapsed n hn)
    (Finset.univ : Finset (Fin n))
  rw [secondStageFourthRimAfter_empty_eq n hn] at h
  simpa using h

/-! ### 8. The final 2n spoke collapses remove 2n edges -/

theorem fifthStage_spoke_edge_count
    (n : ℕ) (hn : n ≥ 4) :
    fifthStageEdgeCount n
      (fourthSpokeAfter n hn Finset.univ) + 2 * n =
    fifthStageEdgeCount n
      (secondStageFourthRimAfter n hn Finset.univ) := by
  classical
  have h := fifthStage_indexed_edge_count n
    (fun S : Finset (fourthSpokeIndex n) => fourthSpokeAfter n hn S)
    (fourthSpokeEdge n hn)
    (fourthSpokeTriangle n hn)
    (fourthSpokeEdge_card_two n hn)
    (fourthSpokePair_after n hn)
    (fourthSpokeAfter_insert_eq_collapsed n hn)
    (Finset.univ : Finset (fourthSpokeIndex n))
  rw [fourthSpokeAfter_empty_eq n hn] at h
  rw [fourthSpokeIndex_univ_card n] at h
  exact h

/-! ### 9. The exact finite graph edge count -/

/-- There are exactly `2*n*n - 6*n` surviving unordered edges.
This derives from *five n-indexed edge-removal families*, with the
uniqueness of each deleted edge supplied by the elementary collapse proofs. -/
theorem fifthStage_final_edge_count
    (n : ℕ) (hn : n ≥ 4) :
    fifthStageEdgeCount n
      (fourthSpokeAfter n hn Finset.univ) + 6 * n =
        2 * n * n := by
  have hpath := fifthStage_path_edge_count n hn
  have hthird := fifthStage_third_final_edge_count n hn
  have hrim := fifthStage_rim_edge_count n hn
  have hspoke := fifthStage_spoke_edge_count n hn
  have hchooseNat :
      (2 * n).choose 2 = n * (2 * n - 1) := by
    rw [Nat.choose_two_right]
    have hm :
        (2 * n) * (2 * n - 1) =
          2 * (n * (2 * n - 1)) := by ring
    rw [hm]
    omega
  have hchoose : (2 * n).choose 2 + n = 2 * n * n := by
    have hpred : 2 * n - 1 + 1 = 2 * n := by omega
    calc
      (2 * n).choose 2 + n = n * (2 * n - 1) + n := by rw [hchooseNat]
      _ = n * ((2 * n - 1) + 1) := by ring
      _ = n * (2 * n) := by rw [hpred]
      _ = 2 * n * n := by ring
  omega

/-- The formula is stated without a natural-number subtraction, avoiding
unnecessary truncation at small parameters. -/
theorem fifthStage_final_edge_count_sub
    (n : ℕ) (hn : n ≥ 4) :
    fifthStageEdgeCount n
      (fourthSpokeAfter n hn Finset.univ) =
        2 * n * n - 6 * n := by
  have h := fifthStage_final_edge_count n hn
  omega

/-! ### 10. Numerical cycle rank, still to be identified with H₁ -/

/-- The Euler-cycle-rank expression of the actual terminal graph,
computed from its ambient vertex set and its actual simplicial edges. -/
noncomputable def fifthStageNumericalCycleRank
    (n : ℕ) (hn : n ≥ 4) : ℤ :=
  (fifthStageEdgeCount n
    (fourthSpokeAfter n hn Finset.univ) : ℤ) -
    (Fintype.card (Vertex n) : ℤ) + 1

/-- **Unconditional exact rank formula.** Topological identification of
this integer with graph `H₁` uses connectedness, a separate theorem. -/
theorem fifthStage_numerical_cycle_rank
    (n : ℕ) (hn : n ≥ 4) :
    fifthStageNumericalCycleRank n hn =
      2 * (n : ℤ)^2 - 8 * (n : ℤ) + 1 := by
  have he := fifthStage_final_edge_count n hn
  have hv := fifthStage_ambient_vertex_card n
  unfold fifthStageNumericalCycleRank
  rw [hv]
  rw [Nat.cast_mul]
  have hc :
    (fifthStageEdgeCount n
      (fourthSpokeAfter n hn Finset.univ) : ℤ) +
      6 * (n : ℤ) = 2 * (n : ℤ)^2 := by
    have hcNat := congrArg (fun z : ℕ => (z : ℤ)) he
    push_cast at hcNat
    nlinarith
  rw [← hc]
  ring

/-- Numerical agreement with the independently counted Euler
characteristic of the original Alexander dual. -/
theorem fifthStage_rank_matches_dual_euler
    (n : ℕ) (hn : n ≥ 4) :
    fifthStageNumericalCycleRank n hn =
      1 - dualEulerCharacteristic n hn := by
  rw [fifthStage_numerical_cycle_rank n hn,
    dualEuler_cycle_rank_formula n hn]

/-! ### 11. A substantive zero-simplex check (not ambient cardinality) -/

private theorem fifthStage_singleton_ne_of_card_ge_two
    {n : ℕ} (v : Vertex n)
    (s : Finset (Vertex n)) (hs : 2 ≤ s.card) :
    ({v} : Finset (Vertex n)) ≠ s := by
  intro heq
  have hc := congrArg Finset.card heq
  simp only [Finset.card_singleton] at hc
  omega

private theorem fifthStage_singleton_set_ne_of_card_ge_two
    {n : ℕ} (v : Vertex n)
    (s : Finset (Vertex n)) (hs : 2 ≤ s.card) :
    ({v} : Set (Vertex n)) ≠ (s : Set (Vertex n)) := by
  intro heq
  exact fifthStage_singleton_ne_of_card_ge_two v s hs
    (Finset.coe_inj.mp (by simpa only [Finset.coe_singleton] using heq))

/-- Every one-point subset is still a face of the terminal complex.
This rules out the potential mistake of counting ambient ghost vertices. -/
theorem fifthStage_all_singletons_survive
    (n : ℕ) (hn : n ≥ 4) (v : Vertex n) :
    (fourthSpokeAfter n hn Finset.univ).IsFace
      ({v} : Set (Vertex n)) := by
  classical
  have hdual : IsDualFace n ({v} : Set (Vertex n)) := by
    simpa using (pair_is_dual_face n v v)
  have hfirst : (stageComplex n hn n).IsFace
      ({v} : Set (Vertex n)) := by
    apply (final_stage_iff n hn _).2
    refine ⟨hdual, ?_⟩
    intro i
    constructor
    · exact fifthStage_singleton_set_ne_of_card_ge_two v
        (triangleAt n hn i) (by
          rw [triangleAt_card_three n hn i]
          omega)
    · exact fifthStage_singleton_set_ne_of_card_ge_two v
        (squareAt n hn i) (by
          rw [squareAt_card_four n hn i]
          omega)
  have hpath : (secondStagePathChain n hn n).IsFace
      ({v} : Set (Vertex n)) := by
    rw [secondStagePathChain_full n hn]
    apply (secondStageAfter_isFace_iff n hn Finset.univ _).2
    refine ⟨hfirst, ?_⟩
    intro i _
    constructor
    · exact fifthStage_singleton_set_ne_of_card_ge_two v
        (secondStagePathEdge n hn i) (by
          rw [secondStagePathEdge_card_two n hn i])
    · exact fifthStage_singleton_set_ne_of_card_ge_two v
        (secondStagePathTriangle n hn i)
        (by simp [secondStagePathTriangle])
  have hthird : (secondStageThirdCycleFinal n hn).IsFace
      ({v} : Set (Vertex n)) := by
    have hthirdFinset :
        (secondStageThirdCycleFinal n hn).IsFace
          (({v} : Finset (Vertex n)) : Set (Vertex n)) := by
      apply (secondStageThirdCycleFinal_isFace_iff n hn
        ({v} : Finset (Vertex n))).2
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [Finset.coe_singleton] using hpath
      · intro hmem
        obtain ⟨i, hi, he | ht⟩ :=
          (mem_secondStageThirdCycleRemoved_iff n hn
            (secondStageThirdCycleIndices n)
            ({v} : Finset (Vertex n))).1 hmem
        · exact fifthStage_singleton_ne_of_card_ge_two v
            (secondStageThirdCycleEdge n hn i)
            (by rw [secondStageThirdCycleEdge_card_two n hn i]) he
        · exact fifthStage_singleton_ne_of_card_ge_two v
            (secondStageThirdTriangle n hn i)
            (by rw [secondStageThirdTriangle_card_three n hn i]; omega) ht
      · exact fifthStage_singleton_ne_of_card_ge_two v
          (secondStageLastEdge n hn)
          (by rw [secondStageLastEdge_card_two n hn])
      · exact fifthStage_singleton_ne_of_card_ge_two v
          (secondStageThirdTriangle n hn ⟨n - 1, by omega⟩)
          (by rw [secondStageThirdTriangle_card_three n hn
            ⟨n - 1, by omega⟩]; omega)
    simpa only [Finset.coe_singleton] using hthirdFinset
  have hrim : (secondStageFourthRimAfter n hn Finset.univ).IsFace
      ({v} : Set (Vertex n)) := by
    have hrimFinset :
        (secondStageFourthRimAfter n hn Finset.univ).IsFace
          (({v} : Finset (Vertex n)) : Set (Vertex n)) := by
      apply (secondStageFourthRimAfter_isFace_iff n hn Finset.univ
        ({v} : Finset (Vertex n))).2
      refine ⟨?_, ?_⟩
      · simpa only [Finset.coe_singleton] using hthird
      · intro hmem
        obtain ⟨i, hi, he | ht⟩ :=
          (mem_secondStageFourthRimRemoved_iff n hn Finset.univ
            ({v} : Finset (Vertex n))).1 hmem
        · exact fifthStage_singleton_ne_of_card_ge_two v
            (secondStageFourthRimEdge n hn i)
            (by rw [secondStageFourthRimEdge_card_two n hn i]) he
        · exact fifthStage_singleton_ne_of_card_ge_two v
            (secondStageFourthRimTriangle n hn i)
            (by rw [secondStageFourthRimTriangle_card_three n hn i]; omega) ht
    simpa only [Finset.coe_singleton] using hrimFinset
  have hfinalFinset :
      (fourthSpokeAfter n hn Finset.univ).IsFace
        (({v} : Finset (Vertex n)) : Set (Vertex n)) := by
    apply (fourthSpokeAfter_isFace_iff n hn Finset.univ
      ({v} : Finset (Vertex n))).2
    refine ⟨?_, ?_⟩
    · simpa only [Finset.coe_singleton] using hrim
    · intro hmem
      obtain ⟨i, hi, he | ht⟩ :=
        (mem_fourthSpokeRemoved_iff n hn Finset.univ
          ({v} : Finset (Vertex n))).1 hmem
      · exact fifthStage_singleton_ne_of_card_ge_two v
          (fourthSpokeEdge n hn i)
          (by rw [fourthSpokeEdge_card_two n hn i]) he
      · exact fifthStage_singleton_ne_of_card_ge_two v
          (fourthSpokeTriangle n hn i)
          (by rw [fourthSpokeTriangle_card_three n hn i]; omega) ht
  simpa only [Finset.coe_singleton] using hfinalFinset

/-- Actual surviving zero-simplices, not just the ambient `Fin (2n)`. -/
noncomputable def fifthStageVertices
    (n : ℕ) (hn : n ≥ 4) : Finset (Vertex n) := by
  classical
  exact Finset.univ.filter (fun v =>
    (fourthSpokeAfter n hn Finset.univ).IsFace
      ({v} : Set (Vertex n)))

theorem fifthStageVertices_eq_univ
    (n : ℕ) (hn : n ≥ 4) :
    fifthStageVertices n hn = Finset.univ := by
  classical
  ext v
  simp [fifthStageVertices, fifthStage_all_singletons_survive n hn v]

theorem fifthStageVertices_card
    (n : ℕ) (hn : n ≥ 4) :
    (fifthStageVertices n hn).card = 2 * n := by
  rw [fifthStageVertices_eq_univ n hn]
  simp [Vertex]


/-! ### 12. Connectivity is preserved by the *actual* simplicial collapses -/

/-- If the lower face of a collapse has at least two vertices, every
old edge can still be joined by a walk after the collapse.  When the
removed lower face *is* an edge, the alternate two sides of its unique
triangle provide the detour. -/
private theorem fifthStage_adj_reachable_after_collapse
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (hσ : 2 ≤ σ.card)
    (a b : Vertex n)
    (hab : (fifthStageSkeleton n K).Adj a b) :
    (fifthStageSkeleton n (collapsedComplex n K σ τ hp)).Reachable
      a b := by
  classical
  have hne : a ≠ b := hab.1
  have hface : K.IsFace ({a, b} : Set (Vertex n)) := hab.2
  have hpaircard : ({a, b} : Finset (Vertex n)).card = 2 := by
    simp [hne]
  have hτcard : τ.card = σ.card + 1 := hp.2.2.2.2.1
  by_cases heq : ({a, b} : Finset (Vertex n)) = σ
  · have hσcard : σ.card = 2 := by
      rw [←heq]
      exact hpaircard
    have hsubset : σ ⊆ τ := hp.2.2.2.1.subset
    have hw : ∃ w : Vertex n, w ∈ τ ∧ w ∉ σ := by
      by_contra h
      have hreverse : τ ⊆ σ := by
        intro w hwt
        by_contra hnot
        exact h ⟨w, hwt, hnot⟩
      have hc := Finset.card_le_card hreverse
      omega
    obtain ⟨w, hwτ, hwσ⟩ := hw
    have haσ : a ∈ σ := by rw [←heq]; simp
    have hbσ : b ∈ σ := by rw [←heq]; simp
    have haτ : a ∈ τ := hsubset haσ
    have hbτ : b ∈ τ := hsubset hbσ
    have haw : a ≠ w := by
      intro haw
      exact hwσ (haw ▸ haσ)
    have hwb : w ≠ b := by
      intro hwb
      exact hwσ (hwb.symm ▸ hbσ)
    have hτthree : τ.card = 3 := by omega
    have hface_aw : K.IsFace ({a, w} : Set (Vertex n)) := by
      apply K.downward_closed (τ : Set (Vertex n))
        ({a, w} : Set (Vertex n))
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact haτ
        · exact hwτ
      · exact hp.2.1
    have hface_wb : K.IsFace ({w, b} : Set (Vertex n)) := by
      apply K.downward_closed (τ : Set (Vertex n))
        ({w, b} : Set (Vertex n))
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact hwτ
        · exact hbτ
      · exact hp.2.1
    have hne_awσ : ({a, w} : Set (Vertex n)) ≠
        (σ : Set (Vertex n)) := by
      intro hEq
      have hw_in : w ∈ (σ : Set (Vertex n)) := by
        have h : w ∈ ({a, w} : Set (Vertex n)) := by simp
        rwa [hEq] at h
      exact hwσ hw_in
    have hne_wbσ : ({w, b} : Set (Vertex n)) ≠
        (σ : Set (Vertex n)) := by
      intro hEq
      have hw_in : w ∈ (σ : Set (Vertex n)) := by
        have h : w ∈ ({w, b} : Set (Vertex n)) := by simp
        rwa [hEq] at h
      exact hwσ hw_in
    have hne_awτ : ({a, w} : Set (Vertex n)) ≠
        (τ : Set (Vertex n)) := by
      intro hEq
      have hc : ({a, w} : Finset (Vertex n)).card = τ.card :=
        congrArg Finset.card (Finset.coe_inj.mp (by simpa using hEq))
      have hp2 : ({a, w} : Finset (Vertex n)).card = 2 := by
        simp [haw]
      omega
    have hne_wbτ : ({w, b} : Set (Vertex n)) ≠
        (τ : Set (Vertex n)) := by
      intro hEq
      have hc : ({w, b} : Finset (Vertex n)).card = τ.card :=
        congrArg Finset.card (Finset.coe_inj.mp (by simpa using hEq))
      have hp2 : ({w, b} : Finset (Vertex n)).card = 2 := by
        simp [hwb]
      omega
    have hAdj_aw :
        (fifthStageSkeleton n (collapsedComplex n K σ τ hp)).Adj a w :=
      ⟨haw, ⟨hface_aw, hne_awσ, hne_awτ⟩⟩
    have hAdj_wb :
        (fifthStageSkeleton n (collapsedComplex n K σ τ hp)).Adj w b :=
      ⟨hwb, ⟨hface_wb, hne_wbσ, hne_wbτ⟩⟩
    exact (SimpleGraph.Adj.reachable hAdj_aw).trans
      (SimpleGraph.Adj.reachable hAdj_wb)
  · have hneσ : ({a, b} : Set (Vertex n)) ≠
        (σ : Set (Vertex n)) := by
      intro hEq
      exact heq (Finset.coe_inj.mp (by simpa using hEq))
    have hneτ : ({a, b} : Set (Vertex n)) ≠
        (τ : Set (Vertex n)) := by
      intro hEq
      have hc : ({a, b} : Finset (Vertex n)).card = τ.card :=
        congrArg Finset.card (Finset.coe_inj.mp (by simpa using hEq))
      omega
    have hAdj :
        (fifthStageSkeleton n (collapsedComplex n K σ τ hp)).Adj a b :=
      ⟨hne, ⟨hface, hneσ, hneτ⟩⟩
    exact SimpleGraph.Adj.reachable hAdj

/-- Extend adjacency detours to arbitrary graph walks. -/
private theorem fifthStage_reachable_after_collapse
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (hσ : 2 ≤ σ.card)
    (a b : Vertex n)
    (hab : (fifthStageSkeleton n K).Reachable a b) :
    (fifthStageSkeleton n (collapsedComplex n K σ τ hp)).Reachable
      a b := by
  have hpath :=
    (SimpleGraph.reachable_iff_reflTransGen
      (G := fifthStageSkeleton n K) a b).mp hab
  induction hpath with
  | refl =>
      exact SimpleGraph.Reachable.rfl
  | tail hprev hlast ih =>
      have hprevReachable :
          (fifthStageSkeleton n K).Reachable a _ :=
        (SimpleGraph.reachable_iff_reflTransGen
          (G := fifthStageSkeleton n K) a _).2 hprev
      exact (ih hprevReachable).trans
        (fifthStage_adj_reachable_after_collapse n K σ τ hp
          hσ _ _ hlast)

/-- Connectivity survives a collapse provided its free face is not
zero-dimensional. -/
private theorem fifthStage_connected_after_collapse
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (hσ : 2 ≤ σ.card)
    (hK : (fifthStageSkeleton n K).Connected) :
    (fifthStageSkeleton n (collapsedComplex n K σ τ hp)).Connected := by
  obtain ⟨a, hreach⟩ :=
    (SimpleGraph.connected_iff_exists_forall_reachable
      (fifthStageSkeleton n K)).1 hK
  apply (SimpleGraph.connected_iff_exists_forall_reachable
    (fifthStageSkeleton n (collapsedComplex n K σ τ hp))).2
  exact ⟨a, fun b =>
    fifthStage_reachable_after_collapse n K σ τ hp hσ a b (hreach b)⟩

/-- The starting Alexander dual has every pair as an edge; hence its
one-skeleton is connected. -/
theorem fifthStage_dual_skeleton_connected
    (n : ℕ) (hn : n ≥ 4) :
    (fifthStageSkeleton n (mobiusDualComplex n)).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable
    (fifthStageSkeleton n (mobiusDualComplex n))).2
  let a : Vertex n := ⟨0, by omega⟩
  refine ⟨a, ?_⟩
  intro b
  by_cases hab : a = b
  · subst b
    exact SimpleGraph.Reachable.rfl
  · have hAdj :
        (fifthStageSkeleton n (mobiusDualComplex n)).Adj a b := by
      exact ⟨hab, pair_is_dual_face n a b⟩
    exact SimpleGraph.Adj.reachable hAdj

/-- An elementary collapse from K to L can only delete faces; in
particular any singleton face present after the step was present before. -/
private theorem fifthStage_one_step_face_inclusion
    (n : ℕ) (K L : CutComplex n)
    (h : OneStepCollapse n K L)
    (s : Set (Vertex n))
    (hs : L.IsFace s) : K.IsFace s := by
  obtain ⟨σ, τ, hp, hEq⟩ := h
  rw [←hEq] at hs
  exact hs.1

/-- In a collapse chain whose final complex still contains every
vertex, no individual step can have removed a singleton free face.
Consequently every step preserves graph connectivity. -/
private theorem fifthStage_connected_of_collapse_chain
    (n : ℕ) (K L : CutComplex n)
    (hchain : Relation.ReflTransGen (OneStepCollapse n) K L)
    (hconnected : (fifthStageSkeleton n K).Connected) :
    (∀ v : Vertex n, L.IsFace ({v} : Set (Vertex n))) →
    (fifthStageSkeleton n L).Connected := by
  induction hchain with
  | refl =>
      intro _
      exact hconnected
  | tail hprev hstep ih =>
      intro hLvertices
      obtain ⟨σ, τ, hp, hEq⟩ := hstep
      have hMidconnected := ih (by
        intro v
        have h := hLvertices v
        rw [←hEq] at h
        exact h.1)
      have hσnonempty : 0 < σ.card := Finset.card_pos.mpr hp.2.2.1
      have hσnot_one : σ.card ≠ 1 := by
        intro hone
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hone
        have hsingle := hLvertices v
        rw [←hEq] at hsingle
        have havoid := hsingle.2.1
        apply havoid
        simp [hv]
      have hσtwo : 2 ≤ σ.card := by omega
      rw [←hEq]
      exact fifthStage_connected_after_collapse n _ σ τ hp
        hσtwo hMidconnected

/-- **Connectedness of the actual terminal graph.** No connectivity
hypothesis is added: it follows from the original complete one-skeleton,
the established collapse chain and survival of every zero-simplex. -/
theorem fifthStage_final_graph_connected
    (n : ℕ) (hn : n ≥ 4) :
    (fifthStageGraph n hn).Connected := by
  exact fifthStage_connected_of_collapse_chain n
    (mobiusDualComplex n)
    (fourthSpokeAfter n hn Finset.univ)
    (fifthStage_dual_to_graph_chain n hn)
    (fifthStage_dual_skeleton_connected n hn)
    (fifthStage_all_singletons_survive n hn)

/-! ### 12. Consolidated theorem: collapse + dimensions + f-vector + rank -/

theorem fifthStage_combinatorial_result
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (mobiusDualComplex n)
      (fourthSpokeAfter n hn Finset.univ) ∧
    (∀ s : Finset (Vertex n),
      (fourthSpokeAfter n hn Finset.univ).IsFace
        (s : Set (Vertex n)) → s.card ≤ 2) ∧
    (fifthStageVertices n hn).card = 2 * n ∧
    (fifthStageFinalEdges n hn).card + 6 * n = 2 * n * n ∧
    fifthStageNumericalCycleRank n hn =
      2 * (n : ℤ)^2 - 8 * (n : ℤ) + 1 := by
  refine ⟨fifthStage_dual_to_graph_chain n hn,
    (fun s hs => fifthStage_graph_dimension_bound n hn s hs),
    fifthStageVertices_card n hn, ?_,
    fifthStage_numerical_cycle_rank n hn⟩
  exact fifthStage_final_edge_count n hn

#print axioms fifthStage_dual_to_graph_chain
#print axioms fifthStage_final_edge_count
#print axioms fifthStage_all_singletons_survive
#print axioms fifthStage_numerical_cycle_rank
#print axioms fifthStage_combinatorial_result


/-! ### 13. The finished, connected finite graph with exact cyclomatic rank -/

/-- The graph underlying the final complex is nonempty, connected, and has
exactly the stated vertices and edges.  Its cyclomatic expression is
`E - V + 1`, here shown to equal the expected quadratic polynomial. -/
theorem fifthStage_graph_topology
    (n : ℕ) (hn : n ≥ 4) :
    (fifthStageGraph n hn).Connected ∧
    (fifthStageVertices n hn).card = 2 * n ∧
    (fifthStageFinalEdges n hn).card = 2 * n * n - 6 * n ∧
    fifthStageNumericalCycleRank n hn =
      2 * (n : ℤ)^2 - 8 * (n : ℤ) + 1 := by
  refine ⟨fifthStage_final_graph_connected n hn,
    fifthStageVertices_card n hn, ?_,
    fifthStage_numerical_cycle_rank n hn⟩
  exact fifthStage_final_edge_count_sub n hn

/-- The complete fifth-stage formal result, all with proved dependencies.
This theorem deliberately does not state an unformalized equivalence to a
bouquet: the relevant geometric realization must be defined first. -/
theorem fifthStage_complete
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (mobiusDualComplex n)
      (fourthSpokeAfter n hn Finset.univ) ∧
    (∀ s : Finset (Vertex n),
      (fourthSpokeAfter n hn Finset.univ).IsFace
        (s : Set (Vertex n)) → s.card ≤ 2) ∧
    (fifthStageGraph n hn).Connected ∧
    (fifthStageVertices n hn).card = 2 * n ∧
    (fifthStageFinalEdges n hn).card = 2 * n * n - 6 * n ∧
    fifthStageNumericalCycleRank n hn =
      2 * (n : ℤ)^2 - 8 * (n : ℤ) + 1 := by
  refine ⟨fifthStage_dual_to_graph_chain n hn,
    (fun s hs => fifthStage_graph_dimension_bound n hn s hs), ?_⟩
  exact fifthStage_graph_topology n hn

#print axioms fifthStage_final_graph_connected
#print axioms fifthStage_graph_topology
#print axioms fifthStage_complete

end MobiusTopology
