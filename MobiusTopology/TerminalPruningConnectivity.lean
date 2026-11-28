import MobiusTopology.TerminalInducedLeafExistence
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Stage 6: connectivity after rooted leaf deletion

We use the genuine induced subgraph on the CURRENT set of active vertices.
The Mathlib theorem `SimpleGraph.Connected.induce_compl_singleton_of_degree_eq_one`
proves that removing a leaf leaves a connected graph.  Since the vertex
set of the resulting graph is expressed as a nested subtype, we explicitly
identify it with the induced graph on `S.erase v` via a graph isomorphism.

No `sorry`, `admit`, new axioms or unsupplied progress hypotheses occur in
the final progress theorem. The file still requires kernel compilation.

This source must be checked with the user's installed Lean/Mathlib version.
-/

namespace MobiusTopology

/-! ## 1. Compare two descriptions of the graph after vertex deletion. -/

/-- Equivalence of the two vertex types obtained by deleting `v` from
`S`: (1) the complement of the subtype vertex `v` inside `S`, and
(2) the subtype corresponding to `S.erase v` in the ambient vertex type. -/
private def terminalEraseVertexEquiv
    (n : ℕ) (S : Finset (Vertex n))
    (v : Vertex n) (hv : v ∈ S) :
    {x : (S : Set (Vertex n)) | x ≠ (⟨v, hv⟩ : (S : Set (Vertex n)))} ≃
      (S.erase v : Set (Vertex n)) where
  toFun := fun x =>
    ⟨x.1.1, Finset.mem_erase.mpr ⟨by
      intro hxv
      exact x.2 (Subtype.ext hxv), x.1.2⟩⟩
  invFun := fun x =>
    ⟨⟨x.1, (Finset.mem_erase.mp x.2).2⟩, by
      intro heq
      have hvx : x.1 = v := congrArg Subtype.val heq
      exact (Finset.mem_erase.mp x.2).1 hvx⟩
  left_inv := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv := by
    intro x
    apply Subtype.ext
    rfl

/-- Deleting a vertex from the induced graph is isomorphic to inducing
on the original vertex set after erasing the vertex. This eliminates the
nested-subtype mismatch in the standard Mathlib connectivity lemma. -/
private def terminalEraseInducedIso
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n))
    (v : Vertex n) (hv : v ∈ S) :
    (SimpleGraph.induce
      ({(⟨v, hv⟩ : (S : Set (Vertex n)))}ᶜ)
      (terminalInducedTree n hn S)) ≃g
      terminalInducedTree n hn (S.erase v) where
  toEquiv := terminalEraseVertexEquiv n S v hv
  map_rel_iff' := by
    intro x y
    rfl

/-! ## 2. Degree one is established directly within the connectedness proof.

The `degree` notation requires a local `Fintype` instance for the
neighbor set. Keeping that instance inside the main proof avoids
introducing an invalid implicit instance in a theorem signature. -/

/-! ## 3. The leaf-erased active graph is connected. -/

/-- Removing a *relative* leaf from a connected induced subtree
preserves connectedness. No assumption about other inactive vertices is
made: connectivity is a property of the induced graph on the active set. -/
theorem terminalInducedTree_connected_erase
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) (v u : Vertex n)
    (hconn : (terminalInducedTree n hn S).Connected)
    (hleaf : TerminalRestrictedLeaf n hn S v u) :
    (terminalInducedTree n hn (S.erase v)).Connected := by
  classical
  let H : SimpleGraph (S : Set (Vertex n)) := terminalInducedTree n hn S
  let vS : (S : Set (Vertex n)) := ⟨v, hleaf.1⟩
  let : DecidableRel H.Adj := Classical.decRel _
  let : H.LocallyFinite := inferInstance
  let : Fintype (H.neighborSet vS) := Fintype.ofFinite _
  have hvdeg : H.degree vS = 1 := by
    apply (SimpleGraph.degree_eq_one_iff_existsUnique_adj).2
    refine ⟨(⟨u, hleaf.2.1⟩ : (S : Set (Vertex n))), ?_, ?_⟩
    · exact hleaf.2.2.1
    · intro x hx
      exact Subtype.ext (hleaf.2.2.2 x.1 x.2 hx)
  have hconnRest : (SimpleGraph.induce ({vS}ᶜ) H).Connected :=
    SimpleGraph.Connected.induce_compl_singleton_of_degree_eq_one
      hconn hvdeg
  let e : (SimpleGraph.induce ({vS}ᶜ) H) ≃g
      terminalInducedTree n hn (S.erase v) :=
    terminalEraseInducedIso n hn S v hleaf.1
  exact (SimpleGraph.Iso.connected_iff e).1 hconnRest

/-- The erased graph is again a tree (acyclicity was inherited from the
original spanning tree and connectedness was just established). -/
theorem terminalInducedTree_isTree_erase
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) (v u : Vertex n)
    (hconn : (terminalInducedTree n hn S).Connected)
    (hleaf : TerminalRestrictedLeaf n hn S v u) :
    (terminalInducedTree n hn (S.erase v)).IsTree := by
  exact terminalInducedTree_isTree_of_connected n hn (S.erase v)
    (terminalInducedTree_connected_erase n hn S v u hconn hleaf)

/-! ## 4. Connectivity and root membership along the ACTUAL pruning chain. -/

/-- The full induced graph is connected because it is isomorphic to the
chosen spanning tree. -/
theorem terminalInducedTree_univ_connected
    (n : ℕ) (hn : n ≥ 4) :
    (terminalInducedTree n hn Finset.univ).Connected := by
  have htree : (fifthStageSpanningTree n hn).Connected :=
    (fifthStageSpanningTree_isTree n hn).1
  have h := (SimpleGraph.Iso.connected_iff
    ((fifthStageSpanningTree n hn).induceUnivIso)).2 htree
  have huniv :
      ((Finset.univ : Finset (Vertex n)) : Set (Vertex n)) = Set.univ := by
    ext x
    simp
  change ((fifthStageSpanningTree n hn).induce
    ((Finset.univ : Finset (Vertex n)) : Set (Vertex n))).Connected
  rw [huniv]
  exact h

/-- A root-preserving leaf deletion preserves connectedness. -/
theorem terminalRootPruningStep_connected
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n)
    (S T : Finset (Vertex n))
    (hconn : (terminalInducedTree n hn S).Connected)
    (hstep : TerminalRootPruningStep n hn root S T) :
    (terminalInducedTree n hn T).Connected := by
  obtain ⟨v, u, hleaf, hT⟩ := hstep.1
  subst T
  exact terminalInducedTree_connected_erase n hn S v u hconn hleaf

/-- Every active vertex set reached by the genuine rooted pruning
relation still induces a connected graph. -/
theorem terminalRootPruningChain_connected
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n)
    (S : Finset (Vertex n))
    (hchain : Relation.ReflTransGen
      (TerminalRootPruningStep n hn root) Finset.univ S) :
    (terminalInducedTree n hn S).Connected := by
  induction hchain with
  | refl =>
      exact terminalInducedTree_univ_connected n hn
  | tail _ hstep ih =>
      exact terminalRootPruningStep_connected n hn root _ _ ih hstep

/-! ## 5. Close the previously explicit progress obligation. -/

/-- **Unconditional progress theorem.** Every root-preserving reachable
active set, other than the singleton root, admits another valid rooted
leaf deletion. This is the missing hypothesis of the preceding module,
now derived from preservation of connectedness. -/
theorem terminalRootPruning_progress
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n) :
    TerminalRootPruningProgress n hn root := by
  intro S hreach hnot
  exact terminalInducedTree_has_root_pruning_step n hn S root
    (terminalRootPruningChain_root_mem n hn root S hreach)
    (terminalRootPruningChain_connected n hn root S hreach)
    hnot

/-- A complete chain now exists, without assuming an abstract
progress hypothesis. -/
theorem terminalRootPruning_chain_to_singleton
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n) :
    Relation.ReflTransGen
      (TerminalRootPruningStep n hn root) Finset.univ {root} := by
  exact terminalRootPruningChain_to_singleton_of_progress n hn root
    (terminalRootPruning_progress n hn root)

/-- The previously constructed leaf homotopy equivalences now compose
unconditionally, for the original concrete selected spanning tree. -/
theorem terminalTree_homotopyEquiv_singleton
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (terminalRestrictedTreeSpace n hn Finset.univ)
      (terminalRestrictedTreeSpace n hn {root})) := by
  exact terminalRootPruning_realizations_equiv_of_progress n hn root
    (terminalRootPruning_progress n hn root)

#check terminalInducedTree_connected_erase
#check terminalRootPruning_progress
#check terminalRootPruning_chain_to_singleton
#check terminalTree_homotopyEquiv_singleton

#print axioms terminalInducedTree_connected_erase
#print axioms terminalRootPruning_progress
#print axioms terminalRootPruning_chain_to_singleton
#print axioms terminalTree_homotopyEquiv_singleton

end MobiusTopology
