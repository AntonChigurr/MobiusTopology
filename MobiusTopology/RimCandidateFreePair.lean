import MobiusTopology.RimCandidateSurvival

/-!
# Uniqueness and elementary-collapse proof for the rim edge

Extracted from `SecondStageCollapses.lean` lines 6514-6701.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- The candidate edge belongs to only
    one triangle before the third cycle. -/
theorem secondStageFourthCycleCandidateEdge_unique_triangle_base
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hu : u ∈ secondStageFinalTriangles n hn)
    (hsub :
      secondStageFourthCycleCandidateEdge n hn ⊆ u) :
    u = secondStageFourthCycleCandidateTriangle n hn := by
  classical
  obtain ⟨v, hcenter⟩ :=
    secondStageFinalTriangles_has_center n hn u hu
  let a := squareIndexVertex n hn 1
  let b := squareIndexVertex n hn (2 * n - 1)
  let v0 := squareIndexVertex n hn 0
  have hab : a ≠ b := by
    intro h
    have hc :=
      secondStageFourthCycleCandidateEdge_card n hn
    change ({a, b} : Finset (Vertex n)).card = 2 at hc
    rw [h] at hc
    simp at hc
  have ha : a ∈ u := hsub (by
    simp only [secondStageFourthCycleCandidateEdge,
      Finset.mem_insert, Finset.mem_singleton]
    exact Or.inl rfl)
  have hb : b ∈ u := hsub (by
    simp only [secondStageFourthCycleCandidateEdge,
      Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr rfl)
  have hnonadj : ¬ Adjacent n a b :=
    secondStageFourthCycleCandidateEdge_nonadjacent n hn
  have hane : a ≠ v := by
    intro hav
    have hbne : b ≠ v := by
      intro hbv
      exact hab (hav.trans hbv.symm)
    have hvb : Adjacent n v b :=
      mobiusCenteredTriple_neighbor_of_mem
        n v b u hcenter hb hbne
    rw [← hav] at hvb
    exact hnonadj hvb
  have hbne : b ≠ v := by
    intro hbv
    have hane' : a ≠ v := by
      intro hav
      exact hab (hav.trans hbv.symm)
    have hva : Adjacent n v a :=
      mobiusCenteredTriple_neighbor_of_mem
        n v a u hcenter ha hane'
    rw [← hbv] at hva
    have habadj : Adjacent n a b := by
      unfold Adjacent at hva ⊢
      tauto
    exact hnonadj habadj
  have hva : Adjacent n v a :=
    mobiusCenteredTriple_neighbor_of_mem
      n v a u hcenter ha hane
  have hvb : Adjacent n v b :=
    mobiusCenteredTriple_neighbor_of_mem
      n v b u hcenter hb hbne
  have hv0 : v = v0 :=
    secondStageFourthCycleCandidateEdge_common_neighbor
      n hn v hva hvb
  have hvmem : v ∈ u := by
    obtain ⟨x, y, hxy, hvx, hvy, heq⟩ :=
      (centeredTriple_iff_two_neighbors n v u).mp
        hcenter
    rw [heq]
    simp
  have ht_sub :
      secondStageFourthCycleCandidateTriangle n hn ⊆
        u := by
    intro x hx
    simp only [
      secondStageFourthCycleCandidateTriangle,
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hx
    rcases hx with h | h | h
    · subst x
      change v0 ∈ u
      rw [← hv0]
      exact hvmem
    · subst x
      exact ha
    · subst x
      exact hb
  have hbase := hu
  rw [secondStageFinalTriangles_eq_remaining n hn]
    at hbase
  have hucard : u.card = 3 :=
    ((mem_secondStageRemainingTriangles_iff
      n hn u).mp hbase).1
  have htcard :=
    secondStageFourthCycleCandidateTriangle_card n hn
  have heq :=
    Finset.eq_of_subset_of_card_le ht_sub
      (by omega)
  exact heq.symm

/-- The candidate is an elementary
    collapse pair in the base complex. -/
theorem secondStageFourthCycleCandidate_base_pair
    (n : ℕ) (hn : n ≥ 4) :
    IsElementaryCollapsePair n
      (secondStagePathChain n hn n)
      (secondStageFourthCycleCandidateEdge n hn)
      (secondStageFourthCycleCandidateTriangle n hn) := by
  classical
  exact
    secondStage_free_edge_of_unique_triangle
      n hn
      (secondStageFourthCycleCandidateEdge n hn)
      (secondStageFourthCycleCandidateTriangle n hn)
      (secondStageFourthCycleCandidateEdge_card n hn)
      (secondStageFourthCycleCandidateTriangle_card n hn)
      (secondStageFourthCycleCandidateTriangle_isFace_base
        n hn)
      (secondStageFourthCycleCandidateEdge_subset n hn)
      (secondStageFourthCycleCandidateEdge_unique_triangle_base
        n hn)

/-- The elementary pair remains valid
    after the complete third cycle. -/
theorem secondStageFourthCycleCandidate_final_pair
    (n : ℕ) (hn : n ≥ 4) :
    IsElementaryCollapsePair n
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthCycleCandidateEdge n hn)
      (secondStageFourthCycleCandidateTriangle n hn) := by
  classical
  have hp :=
    secondStageFourthCycleCandidate_base_pair n hn
  rcases hp with
    ⟨he, ht, hnonempty, hproper, hcard, hunique⟩
  refine ⟨?_, ?_, hnonempty, hproper, hcard, ?_⟩
  · exact
      secondStageFourthCycleCandidateEdge_isFace_final
        n hn
  · exact
      secondStageFourthCycleCandidateTriangle_isFace_final
        n hn
  · intro ρ hρ hρe
    let u : Finset (Vertex n) :=
      Finset.univ.filter
        (fun x : Vertex n => x ∈ ρ)
    have hu_set :
        (u : Set (Vertex n)) = ρ := by
      ext x
      simp [u]
    have hρu :
        (secondStageThirdCycleFinal n hn).IsFace
          (u : Set (Vertex n)) := by
      rw [hu_set]
      exact hρ
    have hbase_u :
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)) :=
      ((secondStageThirdCycleFinal_isFace_iff
        n hn u).mp hρu).1
    have hbase :
        (secondStagePathChain n hn n).IsFace
          ρ := by
      rw [← hu_set]
      exact hbase_u
    exact hunique ρ hbase hρe

/-- The first elementary collapse
    of the next reduction stage. -/
theorem secondStageFourthCycleCandidate_one_step
    (n : ℕ) (hn : n ≥ 4) :
    OneStepCollapse n
      (secondStageThirdCycleFinal n hn)
      (collapsedComplex n
        (secondStageThirdCycleFinal n hn)
        (secondStageFourthCycleCandidateEdge n hn)
        (secondStageFourthCycleCandidateTriangle n hn)
        (secondStageFourthCycleCandidate_final_pair n hn)) := by
  classical
  refine ⟨
    secondStageFourthCycleCandidateEdge n hn,
    secondStageFourthCycleCandidateTriangle n hn,
    secondStageFourthCycleCandidate_final_pair n hn,
    ?_
  ⟩
  rfl

end MobiusTopology
