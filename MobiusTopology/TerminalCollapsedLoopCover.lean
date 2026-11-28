import MobiusTopology.TerminalEdgeInteriorGeometry

/-!
# Stage 6 — The collapsed terminal graph is covered by non-tree edge loops

We prove a GLOBAL coverage statement, not another conditional criterion:
`TerminalCollapsedLoopCover n hn`.

Key points:
* a terminal barycentric point not in the selected spanning tree
  must have support of size exactly two;
* its support is an actual edge of G and NOT an edge of T;
* the classically chosen orientation used by the existing loop family
  may differ from an arbitrary enumeration of its endpoints;
* a point on that edge has a legal barycentric parameter in [0,1];
* points of the tree map to the basepoint, which belongs to the image
  because the non-tree-edge index is nonempty for n >= 4.

No axioms and no proof placeholders are introduced.  As with any newly
prepared module, the Lean build is the final verification.
-/

namespace MobiusTopology

noncomputable def coverEdgeFirst
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) : Vertex n :=
  Classical.choose (fifthStageNonTreeEdge_endpoints n hn e.val e.property)

noncomputable def coverEdgeSecond
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) : Vertex n :=
  Classical.choose (Classical.choose_spec
    (fifthStageNonTreeEdge_endpoints n hn e.val e.property))

theorem coverEdge_spec
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    e.val = s(coverEdgeFirst n hn e, coverEdgeSecond n hn e) ∧
    (fifthStageGraph n hn).Adj
       (coverEdgeFirst n hn e) (coverEdgeSecond n hn e) ∧
    ¬ (fifthStageSpanningTree n hn).Adj
       (coverEdgeFirst n hn e) (coverEdgeSecond n hn e) := by
  exact Classical.choose_spec (Classical.choose_spec
    (fifthStageNonTreeEdge_endpoints n hn e.val e.property))

/-- The previously defined based loop is exactly the image of the
chosen oriented barycentric segment under the tree-collapse projection. -/
theorem terminalCollapsedLoopSource_as_edge
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn)
    (t : Set.Icc (0 : ℝ) 1) :
    terminalBouquetLoopSource n hn ⟨e, t⟩ =
      terminalTreeCollapseProjection n hn
        (terminalEdgePath n hn
          (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
          (coverEdge_spec n hn e).2.1 t) := by
  rfl

/-- A realized terminal point outside the tree has exactly two vertices
in its support, and those vertices form a non-tree graph edge. -/
theorem terminal_outside_tree_support_is_nontree_edge
    (n : ℕ) (hn : n ≥ 4)
    (w : terminalRealization n hn)
    (hnot : w ∉ terminalTreeCarrier n hn) :
    ∃ a b : Vertex n,
      (fifthStageGraph n hn).Adj a b ∧
      ¬ (fifthStageSpanningTree n hn).Adj a b ∧
      barycentricSupport n w.1 = {a, b} := by
  classical
  let s : Finset (Vertex n) := barycentricSupport n w.1
  have hpos : 0 < s.card :=
    Finset.card_pos.mpr (barycentricSupport_nonempty n w.1 w.property.1)
  have hle : s.card ≤ 2 :=
    final_realization_support_card_le_two n hn w.1 w.property
  have hcases : s.card = 1 ∨ s.card = 2 := by omega
  rcases hcases with hone | htwo
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hone
    have htree : w ∈ terminalTreeCarrier n hn := by
      change (terminalTreeComplex n hn).IsFace ((s : Finset (Vertex n)) : Set (Vertex n))
      exact Or.inl ⟨a, by rw [ha]; intro x hx; simpa using hx⟩
    exact False.elim (hnot htree)
  · obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp htwo
    have hsset :
        ((s : Finset (Vertex n)) : Set (Vertex n)) =
          ({a, b} : Set (Vertex n)) := by
      ext x
      simp [hpair]
    have hfaceS :
        (fourthSpokeAfter n hn Finset.univ).IsFace
          ((s : Finset (Vertex n)) : Set (Vertex n)) := by
      exact w.property.2
    have hface :
        (fourthSpokeAfter n hn Finset.univ).IsFace
          ({a, b} : Set (Vertex n)) := by
      rw [← hsset]
      exact hfaceS
    have hadj : (fifthStageGraph n hn).Adj a b :=
      (fifthStageGraph_adj_iff n hn a b).2 ⟨hab, hface⟩
    have hnotadj :
        ¬ (fifthStageSpanningTree n hn).Adj a b := by
      intro ht
      apply hnot
      change (terminalTreeComplex n hn).IsFace
        ((s : Finset (Vertex n)) : Set (Vertex n))
      apply Or.inr
      refine ⟨a, b, ht, ?_⟩
      rw [hsset]
    exact ⟨a, b, hadj, hnotadj, hpair⟩


/-- Package an actual non-tree adjacency as a member of the exact
non-tree-edge index used in the bouquet. -/
theorem terminal_pair_mem_bouquet_index
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageGraph n hn).Adj a b)
    (hnot : ¬ (fifthStageSpanningTree n hn).Adj a b) :
    s(a,b) ∈ fifthStageNonTreeEdges n hn := by
  classical
  unfold fifthStageNonTreeEdges
  apply Finset.mem_sdiff.mpr
  constructor
  · apply (mem_fifthStageFiniteEdges_iff n _ _).mpr
    exact (SimpleGraph.mem_edgeSet _).mpr hab
  · intro he
    have ht : (fifthStageSpanningTree n hn).Adj a b :=
      (SimpleGraph.mem_edgeSet _).mp
        ((mem_fifthStageFiniteEdges_iff n _ _).mp he)
    exact hnot ht

/-- The chosen orientation really has the unordered endpoint set of
its index. Hence an existing point supported on that edge may be
parametrized using exactly the chosen orientation. -/
theorem terminal_edge_pair_matches_choice
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn)
    (a b : Vertex n)
    (he : e.val = s(a, b)) :
    ({a, b} : Finset (Vertex n)) =
      {coverEdgeFirst n hn e, coverEdgeSecond n hn e} := by
  have h := congrArg Sym2.toFinset
    (he.symm.trans (coverEdge_spec n hn e).1)
  simpa only [Sym2.toFinset_mk_eq] using h

/-- Every point OUTSIDE the tree has a representative in the family
of non-tree loops. This is the substantial geometric part of coverage. -/
theorem terminal_outside_tree_covered
    (n : ℕ) (hn : n ≥ 4)
    (w : terminalRealization n hn)
    (hnot : w ∉ terminalTreeCarrier n hn) :
    ∃ z : terminalBouquetIntervals n hn,
      terminalBouquetLoopSource n hn z =
        terminalTreeCollapseProjection n hn w := by
  obtain ⟨a, b, hab, hnotadj, hs⟩ :=
    terminal_outside_tree_support_is_nontree_edge n hn w hnot
  let e : terminalBouquetIndex n hn :=
    ⟨s(a,b), terminal_pair_mem_bouquet_index n hn a b hab hnotadj⟩
  have hpair : barycentricSupport n w.1 ⊆
      {coverEdgeFirst n hn e, coverEdgeSecond n hn e} := by
    rw [hs, terminal_edge_pair_matches_choice n hn e a b rfl]
  obtain ⟨t, ht⟩ := terminal_point_on_supported_edge n hn w
    (coverEdgeFirst n hn e) (coverEdgeSecond n hn e)
    (coverEdge_spec n hn e).2.1 hpair
  refine ⟨⟨e,t⟩, ?_⟩
  rw [terminalCollapsedLoopSource_as_edge n hn e t, ht]

/-- The number of edges outside the spanning tree is positive for n≥4.
This is needed to exhibit an endpoint representing the collapsed tree. -/
theorem terminal_nonTreeEdges_nonempty
    (n : ℕ) (hn : n ≥ 4) :
    (fifthStageNonTreeEdges n hn).Nonempty := by
  have hcount := fifthStageNonTreeEdges_card_int n hn
  have hn0 : (0:ℤ) ≤ (n:ℤ) := by exact_mod_cast Nat.zero_le n
  have hn4 : (4:ℤ) ≤ (n:ℤ) := by exact_mod_cast hn
  have hprod : 0 ≤ (n:ℤ) * ((n:ℤ)-4) :=
    mul_nonneg hn0 (sub_nonneg.mpr hn4)
  have hpos : (0:ℤ) < ((fifthStageNonTreeEdges n hn).card:ℤ) := by
    nlinarith [hprod]
  apply Finset.card_pos.mp
  exact_mod_cast hpos

/-- Even the collapsed basepoint is the image of a constituent
interval endpoint, since the bouquet index has a member. -/
theorem terminal_basepoint_covered
    (n : ℕ) (hn : n ≥ 4) :
    ∃ z : terminalBouquetIntervals n hn,
      terminalBouquetLoopSource n hn z = terminalCollapseBasepoint n hn := by
  obtain ⟨e, he⟩ := terminal_nonTreeEdges_nonempty n hn
  refine ⟨⟨⟨e, he⟩, ⟨0, by norm_num⟩⟩, ?_⟩
  exact terminalBouquetLoopSource_endpoint n hn _ (Or.inl rfl)

/-- UNCONDITIONAL global coverage of the graph quotient by the real
non-tree-edge loops, using the verified barycentric geometry. -/
theorem terminalCollapsedLoopCover_proved
    (n : ℕ) (hn : n ≥ 4) :
    TerminalCollapsedLoopCover n hn := by
  intro q
  refine Quotient.inductionOn q ?_
  intro w
  by_cases htree : w ∈ terminalTreeCarrier n hn
  · obtain ⟨z, hz⟩ := terminal_basepoint_covered n hn
    refine ⟨z, ?_⟩
    calc
      terminalBouquetLoopSource n hn z = terminalCollapseBasepoint n hn := hz
      _ = terminalTreeCollapseProjection n hn w :=
        ((terminalCollapseProjection_eq_basepoint_iff n hn w).2 htree).symm
  · exact terminal_outside_tree_covered n hn w htree

/-- Consequence: the existing continuous map from the finite bouquet to
the tree-collapsed terminal graph is surjective. -/
theorem terminalBouquetToCollapsed_surjective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Surjective (terminalBouquetToCollapsed n hn) :=
  (terminalBouquetToCollapsed_surjective_iff n hn).2
    (terminalCollapsedLoopCover_proved n hn)

#check terminal_outside_tree_support_is_nontree_edge
#check terminal_outside_tree_covered
#check terminalCollapsedLoopCover_proved
#check terminalBouquetToCollapsed_surjective

#print axioms terminal_outside_tree_covered
#print axioms terminalCollapsedLoopCover_proved
#print axioms terminalBouquetToCollapsed_surjective

end MobiusTopology
