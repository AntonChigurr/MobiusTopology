import MobiusTopology.TerminalRestrictedLeafRetraction

/-!
# Stage 6: first certified pruning step and a strict termination measure

This module proves two non-vacuous combinatorial facts about the ACTUAL
chosen spanning tree.

1. Given any selected root, there is a leaf different from the root,
   so a root-preserving pruning step exists from the full vertex set.
2. Every valid pruning step decreases the number of active vertices by one.

The stronger assertion that such steps can be iterated all the way to
`{root}` still requires a separate induction preserving connectedness
of the induced subgraph on the active vertices. No claim of a full
pruning chain or tree contractibility is made in this module.
-/

namespace MobiusTopology

/-- Every admissible deletion removes exactly one active vertex. -/
theorem terminalPruningStep_card
    (n : ℕ) (hn : n ≥ 4)
    (S T : Finset (Vertex n))
    (h : TerminalPruningStep n hn S T) :
    T.card + 1 = S.card := by
  rcases h with ⟨v, u, hleaf, rfl⟩
  have hv : v ∈ S := hleaf.1
  exact Finset.card_erase_add_one hv

/-- Cardinality strictly decreases, so a sequence cannot remove leaves forever. -/
theorem terminalPruningStep_strict_card
    (n : ℕ) (hn : n ≥ 4)
    (S T : Finset (Vertex n))
    (h : TerminalPruningStep n hn S T) :
    T.card < S.card := by
  have hcard := terminalPruningStep_card n hn S T h
  omega

/-- A nontrivial finite tree has a leaf different from any designated root.
This uses two distinct leaves rather than assuming the root is not a leaf. -/
theorem fifthStageSpanningTree_exists_leaf_ne_root
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n) :
    ∃ v u : Vertex n,
      v ≠ root ∧
      TerminalRestrictedLeaf n hn Finset.univ v u := by
  classical
  let G : SimpleGraph (Vertex n) := fifthStageSpanningTree n hn
  have htwo : 1 < Fintype.card (Vertex n) := by
    rw [fifthStage_ambient_vertex_card]
    omega
  let : Nontrivial (Vertex n) :=
    Fintype.one_lt_card_iff_nontrivial.mp htwo
  let : DecidableRel G.Adj := Classical.decRel _
  let : G.LocallyFinite := inferInstance
  let : Finite G.edgeSet := inferInstance
  obtain ⟨v₁, v₂, hdiff, hdeg₁, hdeg₂⟩ :=
    (fifthStageSpanningTree_isTree n hn).exists_ne_and_degree_eq_one
  have hchoose :
      ∃ v : Vertex n, v ≠ root ∧ G.degree v = 1 := by
    by_cases hvroot : v₁ = root
    · exact ⟨v₂, by intro h; exact hdiff (hvroot.trans h.symm), hdeg₂⟩
    · exact ⟨v₁, hvroot, hdeg₁⟩
  obtain ⟨v, hvroot, hdeg⟩ := hchoose
  have huniq : ∃! u : Vertex n, G.Adj v u :=
    (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hdeg
  obtain ⟨u, hadj, hunique⟩ := huniq
  refine ⟨v, u, hvroot, ?_⟩
  change v ∈ (Finset.univ : Finset (Vertex n)) ∧
    u ∈ (Finset.univ : Finset (Vertex n)) ∧
    (fifthStageSpanningTree n hn).Adj v u ∧
    ∀ x : Vertex n, x ∈ (Finset.univ : Finset (Vertex n)) →
      (fifthStageSpanningTree n hn).Adj v x → x = u
  refine ⟨Finset.mem_univ _, Finset.mem_univ _, hadj, ?_⟩
  intro x _ hx
  exact hunique x hx

/-- Concrete, root-preserving *first* pruning step of the actual tree. -/
theorem terminalPruningStep_from_univ_preserves_root
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n) :
    ∃ S : Finset (Vertex n),
      TerminalPruningStep n hn Finset.univ S ∧ root ∈ S := by
  obtain ⟨v, u, hvroot, hleaf⟩ :=
    fifthStageSpanningTree_exists_leaf_ne_root n hn root
  refine ⟨Finset.univ.erase v, ⟨v, u, hleaf, rfl⟩, ?_⟩
  exact Finset.mem_erase.mpr ⟨Ne.symm hvroot, Finset.mem_univ root⟩

#check terminalPruningStep_card
#check terminalPruningStep_strict_card
#check fifthStageSpanningTree_exists_leaf_ne_root
#check terminalPruningStep_from_univ_preserves_root

#print axioms terminalPruningStep_card
#print axioms terminalPruningStep_strict_card
#print axioms fifthStageSpanningTree_exists_leaf_ne_root
#print axioms terminalPruningStep_from_univ_preserves_root

end MobiusTopology
