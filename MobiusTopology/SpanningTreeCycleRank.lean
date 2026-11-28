import MobiusTopology.CollapseChainHomotopyEquiv
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Stage 6: spanning tree and non-tree edges of the terminal graph

All finite edge sets are defined through a single canonical finite
representation of the actual `edgeSet`, using the ambient finite vertex type.
This avoids asking for a `Fintype G.edgeSet` in a theorem *statement*.
No topology or wedge-of-circles equivalence is asserted by this module.
-/

namespace MobiusTopology

/-! ## 1. A finite representation of an arbitrary graph's edges -/

/-- The *actual* edges of a graph on `Vertex n`, counted as unordered pairs.
The membership test is classically decidable because `Vertex n` is finite. -/
noncomputable def fifthStageFiniteEdges
    (n : ℕ) (G : SimpleGraph (Vertex n)) :
    Finset (Sym2 (Vertex n)) := by
  classical
  exact Finset.univ.filter (fun e => e ∈ G.edgeSet)

@[simp] theorem mem_fifthStageFiniteEdges_iff
    (n : ℕ) (G : SimpleGraph (Vertex n)) (e : Sym2 (Vertex n)) :
    e ∈ fifthStageFiniteEdges n G ↔ e ∈ G.edgeSet := by
  classical
  simp [fifthStageFiniteEdges]

/-- Our finite representation agrees with Mathlib's `edgeFinset`.
This equality is proved by membership, not by identifying decider instances. -/
theorem fifthStageFiniteEdges_eq_edgeFinset
    (n : ℕ) (G : SimpleGraph (Vertex n))
    [Fintype G.edgeSet] :
    fifthStageFiniteEdges n G = G.edgeFinset := by
  classical
  ext e
  simp only [mem_fifthStageFiniteEdges_iff, SimpleGraph.mem_edgeFinset]

/-! ## 2. The actual graph edges are exactly the terminal 2-faces -/

/-- Converting the actual graph edges to two-element finsets gives
precisely the two-dimensional *cardinality-2* faces of the complex. -/
theorem fifthStageSkeleton_edgeFinset_image
    (n : ℕ) (K : CutComplex n) :
    (fifthStageFiniteEdges n (fifthStageSkeleton n K)).image Sym2.toFinset =
      fifthStageEdgeFaces n K := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    have he' : e ∈ (fifthStageSkeleton n K).edgeSet :=
      (mem_fifthStageFiniteEdges_iff n _ e).mp he
    revert he'
    refine Sym2.inductionOn e ?_
    intro a b he'
    have hab : (fifthStageSkeleton n K).Adj a b :=
      (SimpleGraph.mem_edgeSet _).mp he'
    rw [Sym2.toFinset_mk_eq]
    apply (mem_fifthStageEdgeFaces_iff n K ({a, b} : Finset (Vertex n))).2
    constructor
    · exact Finset.card_pair hab.1
    · simpa using hab.2
  · intro hs
    obtain ⟨hcard, hface⟩ := (mem_fifthStageEdgeFaces_iff n K s).mp hs
    obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hcard
    subst s
    apply Finset.mem_image.mpr
    refine ⟨s(a, b), ?_, ?_⟩
    · apply (mem_fifthStageFiniteEdges_iff n _ _).mpr
      apply (SimpleGraph.mem_edgeSet _).mpr
      refine ⟨hab, ?_⟩
      simpa using hface
    · exact Sym2.toFinset_mk_eq

/-- On `Sym2`, the support finset determines the unordered pair.
The original injectivity proof is independent of any graph data. -/
theorem fifthStage_sym2_toFinset_injective
    (n : ℕ) :
    Function.Injective (Sym2.toFinset : Sym2 (Vertex n) → Finset (Vertex n)) := by
  classical
  intro e f hef
  have hmem : ∀ v : Vertex n, v ∈ e ↔ v ∈ f := by
    intro v
    calc
      v ∈ e ↔ v ∈ e.toFinset := Sym2.mem_toFinset.symm
      _ ↔ v ∈ f.toFinset := (Finset.ext_iff.mp hef) v
      _ ↔ v ∈ f := Sym2.mem_toFinset
  apply SetLike.coe_injective
  exact Set.ext hmem

/-- Exact graph-edge count, without an extra `Fintype` parameter or
an implicit `DecidableRel` carried into the theorem statement. -/
theorem fifthStageGraph_edgeFinset_card
    (n : ℕ) (hn : n ≥ 4) :
    (fifthStageFiniteEdges n (fifthStageGraph n hn)).card =
      (fifthStageFinalEdges n hn).card := by
  classical
  have hmap :
      (fifthStageFiniteEdges n (fifthStageGraph n hn)).image Sym2.toFinset =
        fifthStageFinalEdges n hn := by
    simpa only [fifthStageGraph, fifthStageFinalEdges] using
      (fifthStageSkeleton_edgeFinset_image n
        (fourthSpokeAfter n hn Finset.univ))
  have hinj :
      ((fifthStageFiniteEdges n (fifthStageGraph n hn)).image
          Sym2.toFinset).card =
        (fifthStageFiniteEdges n (fifthStageGraph n hn)).card := by
    exact Finset.card_image_of_injective _ (fifthStage_sym2_toFinset_injective n)
  calc
    (fifthStageFiniteEdges n (fifthStageGraph n hn)).card =
        ((fifthStageFiniteEdges n (fifthStageGraph n hn)).image
          Sym2.toFinset).card := hinj.symm
    _ = (fifthStageFinalEdges n hn).card := congrArg Finset.card hmap

/-- The final graph has `2*n*n - 6*n` edges, in subtraction-free form. -/
theorem fifthStageGraph_edgeFinset_count
    (n : ℕ) (hn : n ≥ 4) :
    (fifthStageFiniteEdges n (fifthStageGraph n hn)).card + 6 * n =
      2 * n * n := by
  rw [fifthStageGraph_edgeFinset_card n hn]
  exact fifthStage_final_edge_count n hn

/-! ## 3. A spanning tree in the actual connected graph -/

/-- Connectedness of our graph yields a spanning tree. -/
theorem fifthStage_exists_spanningTree
    (n : ℕ) (hn : n ≥ 4) :
    ∃ T : SimpleGraph (Vertex n),
      T ≤ fifthStageGraph n hn ∧ T.IsTree := by
  exact (fifthStage_final_graph_connected n hn).exists_isTree_le

noncomputable def fifthStageSpanningTree
    (n : ℕ) (hn : n ≥ 4) : SimpleGraph (Vertex n) :=
  Classical.choose (fifthStage_exists_spanningTree n hn)

theorem fifthStageSpanningTree_le
    (n : ℕ) (hn : n ≥ 4) :
    fifthStageSpanningTree n hn ≤ fifthStageGraph n hn :=
  (Classical.choose_spec (fifthStage_exists_spanningTree n hn)).1

theorem fifthStageSpanningTree_isTree
    (n : ℕ) (hn : n ≥ 4) :
    (fifthStageSpanningTree n hn).IsTree :=
  (Classical.choose_spec (fifthStage_exists_spanningTree n hn)).2

/-- A tree on `2*n` vertices has `2*n - 1` edges.
No `Fintype` instance is part of the statement. -/
theorem fifthStageSpanningTree_edge_count
    (n : ℕ) (hn : n ≥ 4) :
    (fifthStageFiniteEdges n (fifthStageSpanningTree n hn)).card + 1 =
      2 * n := by
  classical
  let : Fintype (fifthStageSpanningTree n hn).edgeSet :=
    Fintype.ofFinite _
  have htree :
      (fifthStageSpanningTree n hn).edgeFinset.card + 1 =
        Fintype.card (Vertex n) :=
    (fifthStageSpanningTree_isTree n hn).card_edgeFinset
  have hfinite := fifthStageFiniteEdges_eq_edgeFinset n
    (fifthStageSpanningTree n hn)
  rw [← hfinite] at htree
  exact htree.trans (fifthStage_ambient_vertex_card n)

/-- Tree-edge membership is contained in actual graph-edge membership. -/
theorem fifthStageSpanningTree_edges_subset
    (n : ℕ) (hn : n ≥ 4) :
    fifthStageFiniteEdges n (fifthStageSpanningTree n hn) ⊆
      fifthStageFiniteEdges n (fifthStageGraph n hn) := by
  intro e he
  apply (mem_fifthStageFiniteEdges_iff n _ _).mpr
  have ht : e ∈ (fifthStageSpanningTree n hn).edgeSet :=
    (mem_fifthStageFiniteEdges_iff n _ e).mp he
  revert ht
  refine Sym2.inductionOn e ?_
  intro a b ht
  have hAdj : (fifthStageSpanningTree n hn).Adj a b :=
    (SimpleGraph.mem_edgeSet _).mp ht
  exact (SimpleGraph.mem_edgeSet _).mpr
    ((fifthStageSpanningTree_le n hn) hAdj)

/-! ## 4. Edges outside the chosen spanning tree -/

noncomputable def fifthStageNonTreeEdges
    (n : ℕ) (hn : n ≥ 4) : Finset (Sym2 (Vertex n)) := by
  classical
  exact fifthStageFiniteEdges n (fifthStageGraph n hn) \
    fifthStageFiniteEdges n (fifthStageSpanningTree n hn)

/-- The graph is partitioned into its tree and non-tree edges. -/
theorem fifthStageNonTreeEdges_partition
    (n : ℕ) (hn : n ≥ 4) :
    (fifthStageNonTreeEdges n hn).card +
      (fifthStageFiniteEdges n (fifthStageSpanningTree n hn)).card =
      (fifthStageFiniteEdges n (fifthStageGraph n hn)).card := by
  classical
  unfold fifthStageNonTreeEdges
  exact Finset.card_sdiff_add_card_eq_card
    (fifthStageSpanningTree_edges_subset n hn)

/-- Number of edges outside the tree (no truncated subtraction). -/
theorem fifthStageNonTreeEdges_card_add
    (n : ℕ) (hn : n ≥ 4) :
    (fifthStageNonTreeEdges n hn).card + 8 * n =
      2 * n * n + 1 := by
  have hpart := fifthStageNonTreeEdges_partition n hn
  have htree := fifthStageSpanningTree_edge_count n hn
  have hgraph := fifthStageGraph_edgeFinset_count n hn
  omega

/-- Exact surplus-edge count, over the integers. -/
theorem fifthStageNonTreeEdges_card_int
    (n : ℕ) (hn : n ≥ 4) :
    ((fifthStageNonTreeEdges n hn).card : ℤ) =
      2 * (n : ℤ)^2 - 8 * (n : ℤ) + 1 := by
  have h := fifthStageNonTreeEdges_card_add n hn
  have hc := congrArg (fun x : ℕ => (x : ℤ)) h
  push_cast at hc
  nlinarith

#print axioms fifthStageGraph_edgeFinset_card
#print axioms fifthStageSpanningTree_isTree
#print axioms fifthStageNonTreeEdges_card_add
#print axioms fifthStageNonTreeEdges_card_int

end MobiusTopology
