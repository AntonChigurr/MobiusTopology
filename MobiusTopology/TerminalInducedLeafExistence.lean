import MobiusTopology.TerminalRootPruningTermination
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Stage 6 — leaf selection in an arbitrary CONNECTED active subtree

Unlike the previous first-step theorem, this theorem works for *any*
subset `S` whose induced graph is connected. This is the genuine local
existence result needed to construct the full pruning chain.

We do not claim arbitrary subsets are connected; the next module must
prove that connectedness is preserved by a rooted pruning step.

No `sorry`, `admit`, `axiom`, or `opaque` declarations.
-/

namespace MobiusTopology

/-- The induced graph of the ORIGINAL selected spanning tree on the
CURRENT set of active vertices. -/
noncomputable abbrev terminalInducedTree (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) : SimpleGraph (S : Set (Vertex n)) :=
  SimpleGraph.induce (S : Set (Vertex n)) (fifthStageSpanningTree n hn)

/-- Any induced subgraph of the fixed spanning tree is acyclic. -/
theorem terminalInducedTree_isAcyclic
    (n : ℕ) (hn : n ≥ 4) (S : Finset (Vertex n)) :
    (terminalInducedTree n hn S).IsAcyclic := by
  exact (fifthStageSpanningTree_isTree n hn).isAcyclic.induce
    (S : Set (Vertex n))

/-- A connected active subset is itself a tree because acyclicity
is inherited from the original spanning tree. -/
theorem terminalInducedTree_isTree_of_connected
    (n : ℕ) (hn : n ≥ 4) (S : Finset (Vertex n))
    (hc : (terminalInducedTree n hn S).Connected) :
    (terminalInducedTree n hn S).IsTree := by
  exact ⟨hc, terminalInducedTree_isAcyclic n hn S⟩

/-- Every connected induced subtree containing the chosen root, with
at least two vertices, has a leaf DIFFERENT from the root. The leaf
is certified relative to the actual active set `S` (not only the
original whole tree). -/
theorem terminalInducedTree_exists_leaf_ne_root
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) (root : Vertex n)
    (hroot : root ∈ S)
    (hconn : (terminalInducedTree n hn S).Connected)
    (hne : S ≠ {root}) :
    ∃ v u : Vertex n,
      v ≠ root ∧ TerminalRestrictedLeaf n hn S v u := by
  classical
  let G : SimpleGraph (Vertex n) := fifthStageSpanningTree n hn
  let H : SimpleGraph (S : Set (Vertex n)) := terminalInducedTree n hn S
  have hcard : 1 < S.card := by
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨root, hroot⟩
    by_contra hnot
    have hcardone : S.card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcardone
    have hrootx : root = x := by
      have hr := hroot
      rw [hx] at hr
      simpa using hr
    apply hne
    simpa [hrootx] using hx
  have htwo : 1 < Fintype.card (S : Set (Vertex n)) := by
    simpa using hcard
  let : Nontrivial (S : Set (Vertex n)) :=
    Fintype.one_lt_card_iff_nontrivial.mp htwo
  let : DecidableRel H.Adj := Classical.decRel _
  let : H.LocallyFinite := inferInstance
  let : Finite H.edgeSet := inferInstance
  have htree : H.IsTree :=
    terminalInducedTree_isTree_of_connected n hn S hconn
  obtain ⟨v₁, v₂, hdiff, hdeg₁, hdeg₂⟩ :=
    htree.exists_ne_and_degree_eq_one
  let rootS : (S : Set (Vertex n)) := ⟨root, hroot⟩
  have hchoose :
      ∃ v : (S : Set (Vertex n)),
        v ≠ rootS ∧ H.degree v = 1 := by
    by_cases hr : v₁ = rootS
    · exact ⟨v₂, (fun h => hdiff (hr.trans h.symm)), hdeg₂⟩
    · exact ⟨v₁, hr, hdeg₁⟩
  obtain ⟨v, hvroot, hdeg⟩ := hchoose
  have hunique : ∃! u : (S : Set (Vertex n)), H.Adj v u :=
    (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hdeg
  obtain ⟨u, hadj, huniq⟩ := hunique
  refine ⟨v.1, u.1, ?_, ?_⟩
  · intro heq
    apply hvroot
    exact Subtype.ext heq
  · change v.1 ∈ S ∧ u.1 ∈ S ∧ G.Adj v.1 u.1 ∧
      ∀ x : Vertex n, x ∈ S → G.Adj v.1 x → x = u.1
    refine ⟨v.2, u.2, hadj, ?_⟩
    intro x hxS hxAdj
    have hxH : H.Adj v ⟨x, hxS⟩ := hxAdj
    exact congrArg Subtype.val (huniq ⟨x, hxS⟩ hxH)

/-- Given CONNECTEDNESS of the current induced subgraph, there is an
actual certified pruning step that preserves the designated root.
No claim is made here that connectedness survives repeated steps. -/
theorem terminalInducedTree_has_root_pruning_step
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) (root : Vertex n)
    (hroot : root ∈ S)
    (hconn : (terminalInducedTree n hn S).Connected)
    (hne : S ≠ {root}) :
    ∃ T : Finset (Vertex n),
      TerminalRootPruningStep n hn root S T := by
  obtain ⟨v, u, hvroot, hleaf⟩ :=
    terminalInducedTree_exists_leaf_ne_root n hn S root hroot hconn hne
  refine ⟨S.erase v, ⟨⟨v, u, hleaf, rfl⟩, ?_⟩⟩
  exact Finset.mem_erase.mpr ⟨(Ne.symm hvroot), hroot⟩

#check terminalInducedTree_isAcyclic
#check terminalInducedTree_isTree_of_connected
#check terminalInducedTree_exists_leaf_ne_root
#check terminalInducedTree_has_root_pruning_step

#print axioms terminalInducedTree_exists_leaf_ne_root
#print axioms terminalInducedTree_has_root_pruning_step

end MobiusTopology
