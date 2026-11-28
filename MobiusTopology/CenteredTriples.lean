import MobiusTopology.MobiusNeighborSets

/-!
# All centered triples and their uniqueness

Extracted from the original `SequentialCollapses.lean`.
Original declaration identifiers and proof bodies are unchanged.
-/

namespace MobiusTopology

/-- Three-vertex sets formed by a center
    and an unordered pair of its neighbors. -/
noncomputable def mobiusCenteredTriples
    (n : ℕ) (v : Vertex n) :
    Finset (Finset (Vertex n)) :=
  (mobiusNeighborPairs n v).image
    (fun s => insert v s)

/-- A centered triple consists of the center
    and a pair of its neighbors. -/
theorem mem_mobiusCenteredTriples_iff
    (n : ℕ)
    (v : Vertex n)
    (t : Finset (Vertex n)) :
    t ∈ mobiusCenteredTriples n v ↔
      ∃ s : Finset (Vertex n),
        s ∈ mobiusNeighborPairs n v ∧
        t = insert v s := by
  classical
  simp only [
    mobiusCenteredTriples,
    Finset.mem_image
  ]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩

#check mobiusCenteredTriples
#check mem_mobiusCenteredTriples_iff

/-- Adding the center is injective
    on unordered pairs of its neighbors. -/
theorem mobius_center_insert_injective
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (s t : Finset (Vertex n))
    (hs : s ∈ mobiusNeighborPairs n v)
    (ht : t ∈ mobiusNeighborPairs n v)
    (heq : insert v s = insert v t) :
    s = t := by
  classical
  have hvs : v ∉ s := by
    intro hv
    have hsub :=
      ((mem_mobiusNeighborPairs_iff n v s).mp hs).2
    exact (mobiusNeighbors_self_not_mem n hn v)
      (hsub hv)
  have hvt : v ∉ t := by
    intro hv
    have hsub :=
      ((mem_mobiusNeighborPairs_iff n v t).mp ht).2
    exact (mobiusNeighbors_self_not_mem n hn v)
      (hsub hv)
  ext x
  by_cases hx : x = v
  · subst x
    simp [hvs, hvt]
  · have hmem :=
      congrArg
        (fun u : Finset (Vertex n) => x ∈ u)
        heq
    simpa [Finset.mem_insert, hx] using hmem

#check mobius_center_insert_injective

/-- Every center determines exactly
    three distinct centered triples. -/
theorem mobiusCenteredTriples_card_three
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    (mobiusCenteredTriples n v).card = 3 := by
  classical
  have hinj :
      Set.InjOn
        (fun s : Finset (Vertex n) => insert v s)
        (↑(mobiusNeighborPairs n v) :
          Set (Finset (Vertex n))) := by
    intro s hs t ht heq
    exact mobius_center_insert_injective
      n hn v s t hs ht heq
  unfold mobiusCenteredTriples
  rw [Finset.card_image_of_injOn hinj]
  exact mobiusNeighborPairs_card_three n hn v

#check mobiusCenteredTriples_card_three

/-- All centered triples over every
    vertex of the Mobius ladder. -/
noncomputable def allMobiusCenteredTriples
    (n : ℕ) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    (Finset.univ : Finset (Vertex n)).biUnion
      (fun v => mobiusCenteredTriples n v)

/-- Membership in the union of all
    centered triple families. -/
theorem mem_allMobiusCenteredTriples_iff
    (n : ℕ)
    (t : Finset (Vertex n)) :
    t ∈ allMobiusCenteredTriples n ↔
      ∃ v : Vertex n,
        t ∈ mobiusCenteredTriples n v := by
  classical
  simp [allMobiusCenteredTriples]

#check allMobiusCenteredTriples
#check mem_allMobiusCenteredTriples_iff

/-- Every centered triple has
    exactly three distinct vertices. -/
theorem mobiusCenteredTriple_card_three
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (t : Finset (Vertex n))
    (ht : t ∈ mobiusCenteredTriples n v) :
    t.card = 3 := by
  classical
  obtain ⟨s, hs, rfl⟩ :=
    (mem_mobiusCenteredTriples_iff n v t).mp ht
  have hpair :=
    (mem_mobiusNeighborPairs_iff n v s).mp hs
  have hv : v ∉ s := by
    intro h
    exact (mobiusNeighbors_self_not_mem n hn v)
      (hpair.2 h)
  rw [Finset.card_insert_of_notMem hv]
  rw [hpair.1]

#check mobiusCenteredTriple_card_three

#check mem_mobiusCenteredTriples_iff
#check mem_mobiusNeighborPairs_iff
#check dualFace_iff_no_disconnected_triple
#check not_disconnected_triple_iff_two_edges
#check mobiusCenteredTriple_card_three

/-- Every centered triple is a face
    of the Mobius Alexander dual. -/
theorem mobiusCenteredTriple_is_dual_face
    (n : ℕ) (_hn : n ≥ 4)
    (v : Vertex n)
    (t : Finset (Vertex n))
    (ht : t ∈ mobiusCenteredTriples n v) :
    IsDualFace n (t : Set (Vertex n)) := by
  classical
  obtain ⟨s, hs, rfl⟩ :=
    (mem_mobiusCenteredTriples_iff n v t).mp ht
  obtain ⟨hcard, hsub⟩ :=
    (mem_mobiusNeighborPairs_iff n v s).mp hs
  obtain ⟨a, b, hab, rfl⟩ :=
    Finset.card_eq_two.mp hcard
  have hva : Adjacent n v a := by
    apply (mem_mobiusNeighbors_iff n v a).mp
    exact hsub (by simp)
  have hvb : Adjacent n v b := by
    apply (mem_mobiusNeighbors_iff n v b).mp
    exact hsub (by simp)
  have hav : Adjacent n a v := by
    unfold Adjacent at hva ⊢
    tauto
  have hbv : Adjacent n b v := by
    unfold Adjacent at hvb ⊢
    tauto
  change IsDualFace n (({v, a, b} : Finset (Vertex n)) : Set (Vertex n))
  apply (dualFace_iff_no_disconnected_triple n
    (({v, a, b} : Finset (Vertex n)) : Set (Vertex n))).2
  intro x y z hdisc hmem
  obtain ⟨hx, hy, hz⟩ := hmem
  simp only [
    Finset.mem_coe,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hx hy hz
  rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    simp_all [IsDisconnectedTriple]

#check mobiusCenteredTriple_is_dual_face

/-- Every centered triple belongs to
    the family of dual three-vertex faces. -/
theorem allMobiusCenteredTriples_subset_dualTriangles
    (n : ℕ) (hn : n ≥ 4) :
    allMobiusCenteredTriples n ⊆
      dualTriangles n hn := by
  intro t ht
  obtain ⟨v, hv⟩ :=
    (mem_allMobiusCenteredTriples_iff n t).mp ht
  apply (mem_dualTriangles_iff n hn t).2
  constructor
  · exact mobiusCenteredTriple_card_three
      n hn v t hv
  · exact mobiusCenteredTriple_is_dual_face
      n hn v t hv

#check allMobiusCenteredTriples_subset_dualTriangles

/-- Every dual three-vertex face
    is a centered triple. -/
theorem dualTriangles_subset_allMobiusCenteredTriples
    (n : ℕ) (hn : n ≥ 4) :
    dualTriangles n hn ⊆
      allMobiusCenteredTriples n := by
  classical
  have hsymm (x y : Vertex n)
      (h : Adjacent n x y) :
      Adjacent n y x := by
    unfold Adjacent at h ⊢
    tauto
  have hcenter
      (v x z : Vertex n)
      (hxz : x ≠ z)
      (hvx : Adjacent n v x)
      (hvz : Adjacent n v z) :
      ({v, x, z} : Finset (Vertex n)) ∈
        allMobiusCenteredTriples n := by
    apply (mem_allMobiusCenteredTriples_iff n _).2
    refine ⟨v, ?_⟩
    apply (mem_mobiusCenteredTriples_iff n v _).2
    refine ⟨{x, z}, ?_, rfl⟩
    apply (mem_mobiusNeighborPairs_iff n v _).2
    constructor
    · exact Finset.card_pair hxz
    · intro w hw
      simp only [
        Finset.mem_insert,
        Finset.mem_singleton
      ] at hw
      rcases hw with hw | hw
      · simpa [hw] using (mem_mobiusNeighbors_iff n v x).2 hvx
      · simpa [hw] using (mem_mobiusNeighbors_iff n v z).2 hvz
  intro t ht
  obtain ⟨hcard, hdual⟩ :=
    (mem_dualTriangles_iff n hn t).mp ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
    Finset.card_eq_three.mp hcard
  rcases dual_three_has_two_edges
      n a b c hab hbc hac (by simpa using hdual) with
    h | h | h
  · exact hcenter a b c hbc h.1 h.2
  · have hmem :
        ({b, a, c} : Finset (Vertex n)) ∈
          allMobiusCenteredTriples n :=
      hcenter b a c hac
        (hsymm a b h.1) h.2
    have heq :
        ({a, b, c} : Finset (Vertex n)) =
        ({b, a, c} : Finset (Vertex n)) := by
      ext w
      simp only [
        Finset.mem_insert,
        Finset.mem_singleton
      ]
      tauto
    rw [heq]
    exact hmem
  · have hmem :
        ({c, a, b} : Finset (Vertex n)) ∈
          allMobiusCenteredTriples n :=
      hcenter c a b hab
        (hsymm a c h.1)
        (hsymm b c h.2)
    have heq :
        ({a, b, c} : Finset (Vertex n)) =
        ({c, a, b} : Finset (Vertex n)) := by
      ext w
      simp only [
        Finset.mem_insert,
        Finset.mem_singleton
      ]
      tauto
    rw [heq]
    exact hmem

#check dualTriangles_subset_allMobiusCenteredTriples

/-- All dual three-vertex faces are
    exactly the centered triples. -/
theorem dualTriangles_eq_allMobiusCenteredTriples
    (n : ℕ) (hn : n ≥ 4) :
    dualTriangles n hn =
      allMobiusCenteredTriples n := by
  apply Finset.Subset.antisymm
  · exact dualTriangles_subset_allMobiusCenteredTriples
      n hn
  · exact allMobiusCenteredTriples_subset_dualTriangles
      n hn

#check dualTriangles_eq_allMobiusCenteredTriples

/-- Every non-central vertex of a centered
    triple is adjacent to its center. -/
theorem mobiusCenteredTriple_neighbor_of_mem
    (n : ℕ)
    (v w : Vertex n)
    (t : Finset (Vertex n))
    (ht : t ∈ mobiusCenteredTriples n v)
    (hw : w ∈ t)
    (hne : w ≠ v) :
    Adjacent n v w := by
  obtain ⟨s, hs, rfl⟩ :=
    (mem_mobiusCenteredTriples_iff n v t).mp ht
  have hsw : w ∈ s := by
    rcases Finset.mem_insert.mp hw with heq | hmem
    · exact False.elim (hne heq)
    · exact hmem
  have hsub :=
    ((mem_mobiusNeighborPairs_iff n v s).mp hs).2
  exact (mem_mobiusNeighbors_iff n v w).mp
    (hsub hsw)

#check mobiusCenteredTriple_neighbor_of_mem

/-- A centered triple has a unique center. -/
theorem mobiusCenteredTriple_unique_center
    (n : ℕ) (hn : n ≥ 4)
    (v w : Vertex n)
    (t : Finset (Vertex n))
    (hv : t ∈ mobiusCenteredTriples n v)
    (hw : t ∈ mobiusCenteredTriples n w) :
    v = w := by
  classical
  by_contra hne
  obtain ⟨s, hs, ht⟩ :=
    (mem_mobiusCenteredTriples_iff n v t).mp hv
  obtain ⟨hcard, hsub⟩ :=
    (mem_mobiusNeighborPairs_iff n v s).mp hs
  obtain ⟨a, b, hab, hpair⟩ :=
    Finset.card_eq_two.mp hcard
  have haS : a ∈ s := by
    rw [hpair]
    simp
  have hbS : b ∈ s := by
    rw [hpair]
    simp
  have hva : Adjacent n v a :=
    (mem_mobiusNeighbors_iff n v a).mp
      (hsub haS)
  have hvb : Adjacent n v b :=
    (mem_mobiusNeighbors_iff n v b).mp
      (hsub hbS)
  obtain ⟨r, hr, hrt⟩ :=
    (mem_mobiusCenteredTriples_iff n w t).mp hw
  have hwmem : w ∈ t := by
    rw [hrt]
    exact Finset.mem_insert_self w r
  have hcases : w = v ∨ w = a ∨ w = b := by
    rw [ht, hpair] at hwmem
    simpa only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] using hwmem
  rcases hcases with heq | heq | heq
  · exact hne heq.symm
  · subst w
    have hba : Adjacent n a b :=
      mobiusCenteredTriple_neighbor_of_mem
        n a b t hw
        (by rw [ht, hpair]; simp)
        hab.symm
    have hbv : Adjacent n b v := by
      unfold Adjacent at hvb ⊢
      tauto
    exact mobius_no_three_cycles
      n hn v a b hva hba hbv
  · subst w
    have hba : Adjacent n b a :=
      mobiusCenteredTriple_neighbor_of_mem
        n b a t hw
        (by rw [ht, hpair]; simp)
        hab
    have hav : Adjacent n a v := by
      unfold Adjacent at hva ⊢
      tauto
    exact mobius_no_three_cycles
      n hn v b a hvb hba hav

#check mobiusCenteredTriple_unique_center

/-- Centered triple families with distinct
    centers are pairwise disjoint. -/
theorem mobiusCenteredTriples_disjoint_of_ne
    (n : ℕ) (hn : n ≥ 4)
    (v w : Vertex n)
    (hvw : v ≠ w) :
    Disjoint
      (mobiusCenteredTriples n v)
      (mobiusCenteredTriples n w) := by
  apply Finset.disjoint_left.mpr
  intro t htv htw
  have heq :=
    mobiusCenteredTriple_unique_center
      n hn v w t htv htw
  exact hvw heq

#check mobiusCenteredTriples_disjoint_of_ne

/-- The Mobius dual complex has exactly
    6n three-vertex faces. -/
theorem dualTriangles_card_six_mul
    (n : ℕ) (hn : n ≥ 4) :
    (dualTriangles n hn).card = 6 * n := by
  classical
  rw [dualTriangles_eq_allMobiusCenteredTriples n hn]
  have hdisj :
      ((Finset.univ : Finset (Vertex n)) :
        Set (Vertex n)).PairwiseDisjoint
          (fun v => mobiusCenteredTriples n v) := by
    intro v _ w _ hne
    exact mobiusCenteredTriples_disjoint_of_ne
      n hn v w hne
  unfold allMobiusCenteredTriples
  rw [Finset.card_biUnion hdisj]
  simp_rw [mobiusCenteredTriples_card_three n hn]
  simp [Vertex]; omega

#check dualTriangles_card_six_mul

/-- The final collapsed Mobius dual complex
    has exactly 5n three-vertex faces. -/
theorem survivingTriangles_card_five_mul
    (n : ℕ) (hn : n ≥ 4) :
    (survivingTriangles n hn).card = 5 * n := by
  have hcount :=
    dualTriangles_card_eq_surviving_add n hn
  rw [dualTriangles_card_six_mul n hn] at hcount
  omega

#check survivingTriangles_card_five_mul

end MobiusTopology
