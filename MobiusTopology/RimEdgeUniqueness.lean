import MobiusTopology.RimTriangleGeometry

/-!
# Uniqueness, free pairs and injective index families
Theorems and proof bodies were transferred unchanged from the submitted
`RimCollapseCandidates_completed.lean`.
-/

namespace MobiusTopology

/-- The endpoints of every indexed rim
    edge have exactly one common neighbor:
    their designated center. -/
theorem secondStageFourthRimEdge_common_neighbor
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (v : Vertex n)
    (ha : Adjacent n v
      (secondStageFourthRimRight n hn i))
    (hb : Adjacent n v
      (secondStageFourthRimLeft n hn i)) :
    v = secondStageFourthRimCenter n hn i := by
  classical
  by_cases hzero : i.val = 0
  · have hi :
        i = (⟨0, by omega⟩ : Fin n) := by
      apply Fin.ext
      exact hzero
    rw [hi] at ha hb ⊢
    change Adjacent n v
      (squareIndexVertex n hn 1) at ha
    change Adjacent n v
      (squareIndexVertex n hn (2 * n - 1)) at hb
    change v = squareIndexVertex n hn 0
    exact
      secondStageFourthCycleCandidateEdge_common_neighbor
        n hn v ha hb
  have hcval :
      (secondStageFourthRimCenter n hn i).val =
        n + i.val := by
    change
      (if i.val = 0 then 0 else n + i.val) %
        (2 * n) = n + i.val
    rw [ite_eq_right hzero]
    exact Nat.mod_eq_of_lt (by omega)
  have hlval :
      (secondStageFourthRimLeft n hn i).val =
        n + i.val - 1 := by
    change
      (if i.val = 0 then 2 * n - 1
       else n + i.val - 1) % (2 * n) =
        n + i.val - 1
    rw [ite_eq_right hzero]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hlast : i.val + 1 = n
  · have hrval :
        (secondStageFourthRimRight n hn i).val =
          0 := by
      change
        (if i.val = 0 then 1
         else n + i.val + 1) % (2 * n) = 0
      rw [ite_eq_right hzero]
      have heq : n + i.val + 1 = 2 * n := by
        omega
      rw [heq]
      simp
    have hv : v.val = n + i.val := by
      unfold Adjacent at ha hb
      rw [hrval] at ha
      rw [hlval] at hb
      have hbound := v.isLt
      rcases ha with ⟨_, ha⟩
      rcases hb with ⟨_, hb⟩
      omega
    apply Fin.ext
    rw [hcval]
    exact hv
  · have hrval :
        (secondStageFourthRimRight n hn i).val =
          n + i.val + 1 := by
      change
        (if i.val = 0 then 1
         else n + i.val + 1) % (2 * n) =
          n + i.val + 1
      rw [ite_eq_right hzero]
      exact Nat.mod_eq_of_lt (by omega)
    have hv : v.val = n + i.val := by
      unfold Adjacent at ha hb
      rw [hrval] at ha
      rw [hlval] at hb
      have hbound := v.isLt
      rcases ha with ⟨_, ha⟩
      rcases hb with ⟨_, hb⟩
      omega
    apply Fin.ext
    rw [hcval]
    exact hv

/-- Each indexed rim edge belongs to
    exactly one triangle in the base complex. -/
theorem secondStageFourthRimEdge_unique_triangle_base
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (u : Finset (Vertex n))
    (hu : u ∈ secondStageFinalTriangles n hn)
    (hsub : secondStageFourthRimEdge n hn i ⊆ u) :
    u = secondStageFourthRimTriangle n hn i := by
  classical
  obtain ⟨v, hcenter⟩ :=
    secondStageFinalTriangles_has_center n hn u hu
  let a := secondStageFourthRimRight n hn i
  let b := secondStageFourthRimLeft n hn i
  let c := secondStageFourthRimCenter n hn i
  have hab : a ≠ b := by
    intro h
    have hc := secondStageFourthRimEdge_card_two n hn i
    change ({a, b} : Finset (Vertex n)).card = 2 at hc
    rw [h] at hc
    simp at hc
  have ha : a ∈ u := hsub (by
    change a ∈ ({a, b} : Finset (Vertex n))
    simp)
  have hb : b ∈ u := hsub (by
    change b ∈ ({a, b} : Finset (Vertex n))
    simp)
  have hnonadj : ¬ Adjacent n a b :=
    secondStageFourthRimEdge_nonadjacent n hn i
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
    exact hnonadj
      (adjacent_symmetric n b a hva)
  have hva : Adjacent n v a :=
    mobiusCenteredTriple_neighbor_of_mem
      n v a u hcenter ha hane
  have hvb : Adjacent n v b :=
    mobiusCenteredTriple_neighbor_of_mem
      n v b u hcenter hb hbne
  have hvc : v = c :=
    secondStageFourthRimEdge_common_neighbor
      n hn i v hva hvb
  have hvmem : v ∈ u := by
    obtain ⟨x, y, hxy, hvx, hvy, heq⟩ :=
      (centeredTriple_iff_two_neighbors n v u).mp
        hcenter
    rw [heq]
    simp
  have ht_sub :
      secondStageFourthRimTriangle n hn i ⊆ u := by
    intro x hx
    change x ∈ ({c, a, b} : Finset (Vertex n)) at hx
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hx
    rcases hx with h | h | h
    · subst x
      rw [← hvc]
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
  have htcard :
      (secondStageFourthRimTriangle n hn i).card = 3 :=
    mobiusCenteredTriple_card_three
      n hn c
      (secondStageFourthRimTriangle n hn i)
      (secondStageFourthRimTriangle_centered n hn i)
  have heq :=
    Finset.eq_of_subset_of_card_le ht_sub
      (by omega)
  exact heq.symm

/-- Every indexed rim edge determines
    an elementary collapse in the
    complex before the third cycle. -/
theorem secondStageFourthRimEdge_base_pair
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    IsElementaryCollapsePair n
      (secondStagePathChain n hn n)
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i) := by
  classical
  exact
    secondStage_free_edge_of_unique_triangle
      n hn
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i)
      (secondStageFourthRimEdge_card_two n hn i)
      (mobiusCenteredTriple_card_three
        n hn
        (secondStageFourthRimCenter n hn i)
        (secondStageFourthRimTriangle n hn i)
        (secondStageFourthRimTriangle_centered n hn i))
      (secondStageFourthRimTriangle_isFace_base
        n hn i)
      (secondStageFourthRimEdge_subset n hn i)
      (secondStageFourthRimEdge_unique_triangle_base
        n hn i)

/-- Every indexed rim pair is still an
    elementary collapse pair after
    the complete third cycle. -/
theorem secondStageFourthRimEdge_final_pair
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    IsElementaryCollapsePair n
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i) := by
  classical
  have hsub :
      ∀ s : Set (Vertex n),
        (secondStageThirdCycleFinal n hn).IsFace s →
        (secondStagePathChain n hn n).IsFace s := by
    intro s hs
    let u : Finset (Vertex n) :=
      Finset.univ.filter (fun x : Vertex n => x ∈ s)
    have hu : (u : Set (Vertex n)) = s := by
      ext x
      simp [u]
    have hf :
        (secondStageThirdCycleFinal n hn).IsFace
          (u : Set (Vertex n)) := by
      rw [hu]
      exact hs
    have hb :=
      ((secondStageThirdCycleFinal_isFace_iff
        n hn u).mp hf).1
    rw [hu] at hb
    exact hb
  exact
    elementaryCollapsePair_of_face_inclusion
      n
      (secondStagePathChain n hn n)
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i)
      (secondStageFourthRimEdge_base_pair n hn i)
      hsub
      (secondStageFourthRimEdge_isFace_final n hn i)
      (secondStageFourthRimTriangle_isFace n hn i)

/-- Exact index of every fourth-stage
    rim center. -/
theorem secondStageFourthRimCenter_val
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimCenter n hn i).val =
      if i.val = 0 then 0 else n + i.val := by
  change
    (if i.val = 0 then 0 else n + i.val) %
      (2 * n) =
    if i.val = 0 then 0 else n + i.val
  by_cases hi : i.val = 0
  · simp [hi]
  · simp only [ite_eq_right hi]
    exact Nat.mod_eq_of_lt (by omega)

/-- Different indices determine
    different rim centers. -/
theorem secondStageFourthRimCenter_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStageFourthRimCenter n hn) := by
  intro i j hij
  have h := congrArg Fin.val hij
  rw [
    secondStageFourthRimCenter_val n hn i,
    secondStageFourthRimCenter_val n hn j
  ] at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- The indexed rim triangles
    all have cardinality three. -/
theorem secondStageFourthRimTriangle_card_three
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimTriangle n hn i).card =
      3 := by
  exact
    mobiusCenteredTriple_card_three
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimTriangle n hn i)
      (secondStageFourthRimTriangle_centered n hn i)

/-- Different indices determine
    different rim triangles. -/
theorem secondStageFourthRimTriangle_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStageFourthRimTriangle n hn) := by
  intro i j hij
  have hi :
      secondStageFourthRimTriangle n hn i ∈
        mobiusCenteredTriples n
          (secondStageFourthRimCenter n hn i) :=
    secondStageFourthRimTriangle_centered n hn i
  have hj :
      secondStageFourthRimTriangle n hn i ∈
        mobiusCenteredTriples n
          (secondStageFourthRimCenter n hn j) := by
    rw [hij]
    exact secondStageFourthRimTriangle_centered
      n hn j
  have hc :
      secondStageFourthRimCenter n hn i =
        secondStageFourthRimCenter n hn j :=
    mobiusCenteredTriple_unique_center
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimCenter n hn j)
      (secondStageFourthRimTriangle n hn i)
      hi hj
  exact
    secondStageFourthRimCenter_injective
      n hn hc

/-- Removing one indexed rim pair
    preserves the elementary-collapse
    property of every other indexed pair. -/
theorem secondStageFourthRimPairs_compatible
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n)
    (hij : i ≠ j) :
    IsElementaryCollapsePair n
      (collapsedComplex n
        (secondStageThirdCycleFinal n hn)
        (secondStageFourthRimEdge n hn j)
        (secondStageFourthRimTriangle n hn j)
        (secondStageFourthRimEdge_final_pair n hn j))
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i) := by
  classical
  have htri :
      secondStageFourthRimTriangle n hn i ≠
        secondStageFourthRimTriangle n hn j := by
    intro heq
    exact hij
      (secondStageFourthRimTriangle_injective
        n hn heq)
  exact
    edge_triangle_pairs_compatible
      n
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i)
      (secondStageFourthRimEdge n hn j)
      (secondStageFourthRimTriangle n hn j)
      (secondStageFourthRimEdge_final_pair n hn i)
      (secondStageFourthRimEdge_final_pair n hn j)
      (secondStageFourthRimEdge_card_two n hn i)
      (secondStageFourthRimTriangle_card_three n hn i)
      (secondStageFourthRimEdge_card_two n hn j)
      (secondStageFourthRimTriangle_card_three n hn j)
      htri

/-- Different indices select different
    free rim edges. -/
theorem secondStageFourthRimEdge_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStageFourthRimEdge n hn) := by
  classical
  intro i j heq
  by_contra hij
  have htne :
      secondStageFourthRimTriangle n hn j ≠
        secondStageFourthRimTriangle n hn i := by
    intro h
    exact hij
      ((secondStageFourthRimTriangle_injective
        n hn h).symm)
  have hsub :
      (secondStageFourthRimEdge n hn i :
        Set (Vertex n)) ⊆
      (secondStageFourthRimTriangle n hn j :
        Set (Vertex n)) := by
    intro x hx
    have hxj :
        x ∈ secondStageFourthRimEdge n hn j := by
      rw [← heq]
      exact hx
    exact secondStageFourthRimEdge_subset
      n hn j hxj
  have hface :=
    secondStageFourthRimTriangle_isFace n hn j
  have hp :=
    secondStageFourthRimEdge_final_pair n hn i
  rcases hp.2.2.2.2.2
    (secondStageFourthRimTriangle n hn j :
      Set (Vertex n)) hface hsub with h | h
  · have hc :=
      congrArg Finset.card
        (Finset.coe_inj.mp h.symm)
    rw [
      secondStageFourthRimEdge_card_two n hn i,
      secondStageFourthRimTriangle_card_three n hn j
    ] at hc
    omega
  · exact htne (Finset.coe_inj.mp h)

/-- There are exactly n distinct
    indexed rim triangles. -/
theorem secondStageFourthRimTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFourthRimTriangles n hn).card =
      n := by
  classical
  unfold secondStageFourthRimTriangles
  rw [Finset.card_image_of_injective _
    (secondStageFourthRimTriangle_injective n hn)]
  simp

/-- There are exactly n distinct
    indexed rim edges. -/
theorem secondStageFourthRimEdges_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFourthRimEdges n hn).card =
      n := by
  classical
  unfold secondStageFourthRimEdges
  rw [Finset.card_image_of_injective _
    (secondStageFourthRimEdge_injective n hn)]
  simp

end MobiusTopology
