import MobiusTopology.TerminalStage6Complete
import MobiusTopology.TerminalCollapsedLoopSeparation

/-!
# Stage 6: reduce the remaining seams to vertex tracks

This module proves geometric overlap statements that do not depend on
any choice of homotopy:

* An actual non-tree geometric edge meets the spanning tree only at
  parameter 0 or 1.
* Two distinct non-tree closed edge carriers can meet only within the
  spanning tree.
* Consequently edge/edge patch agreement follows from tree/edge
  patch agreement; it is NOT a separate analytic obligation.

It also reduces tree/edge patch agreement to two explicit vertex-track
identities for the already constructed free squares. The resulting
`HomotopyEquiv` is conditional on these identities. This file does not
pretend that their proofs are automatic.

NO sorry, admit, or new axioms are declared here. Compile the file with
your actual pinned Lean/Mathlib toolchain before treating it as checked.
-/

namespace MobiusTopology

private abbrev SeamI := Set.Icc (0 : ℝ) 1

/-- Any point where a non-tree geometric edge meets the tree must be
one of its two endpoint parameters. -/
theorem terminalStage6_edge_on_tree_is_endpoint
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) (s : SeamI)
    (hs : terminalNonTreeGeometricEdge n hn e s ∈
      terminalTreeCarrier n hn) :
    (s : ℝ) = 0 ∨ (s : ℝ) = 1 := by
  have hbase : terminalTreeCollapseProjection n hn
      (terminalNonTreeGeometricEdge n hn e s) =
      terminalCollapseBasepoint n hn :=
    (terminalCollapseProjection_eq_basepoint_iff n hn _).2 hs
  have hloop : terminalBouquetLoopSource n hn ⟨e, s⟩ =
      terminalCollapseBasepoint n hn := by
    calc
      terminalBouquetLoopSource n hn ⟨e, s⟩ =
          terminalTreeCollapseProjection n hn
            (terminalNonTreeGeometricEdge n hn e s) :=
        terminalCollapsedLoopSource_as_edge n hn e s
      _ = terminalCollapseBasepoint n hn := hbase
  exact (terminal_nonTreeLoop_basepoint_iff n hn e s).1 hloop

/-- Conversely, either endpoint of a non-tree edge is in the actual
spanning-tree carrier (because it collapses to the basepoint). -/
theorem terminalStage6_endpoint_in_tree
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) (s : SeamI)
    (hs : (s : ℝ) = 0 ∨ (s : ℝ) = 1) :
    terminalNonTreeGeometricEdge n hn e s ∈
      terminalTreeCarrier n hn := by
  apply (terminalCollapseProjection_eq_basepoint_iff n hn _).1
  calc
    terminalTreeCollapseProjection n hn
        (terminalNonTreeGeometricEdge n hn e s) =
        terminalBouquetLoopSource n hn ⟨e, s⟩ :=
      (terminalCollapsedLoopSource_as_edge n hn e s).symm
    _ = terminalCollapseBasepoint n hn :=
      terminalBouquetLoopSource_endpoint n hn ⟨e, s⟩ hs

/-- Distinct non-tree closed carriers cannot intersect away from the tree.
This follows from the previously verified quotient-loop separation,
not from an extra geometric separation axiom. -/
theorem terminalStage6_carrier_intersection_eq_or_tree
    (n : ℕ) (hn : n ≥ 4)
    (e f : terminalBouquetIndex n hn)
    (x : terminalRealization n hn)
    (he : x ∈ terminalGraphCellCarrier n hn (some e))
    (hf : x ∈ terminalGraphCellCarrier n hn (some f)) :
    e = f ∨ x ∈ terminalTreeCarrier n hn := by
  by_cases htree : x ∈ terminalTreeCarrier n hn
  · exact Or.inr htree
  · left
    change x ∈ Set.range (terminalNonTreeGeometricEdge n hn e) at he
    change x ∈ Set.range (terminalNonTreeGeometricEdge n hn f) at hf
    rcases he with ⟨s, hs⟩
    rcases hf with ⟨t, ht⟩
    have hq : terminalBouquetLoopSource n hn ⟨e, s⟩ =
        terminalBouquetLoopSource n hn ⟨f, t⟩ := by
      calc
        terminalBouquetLoopSource n hn ⟨e, s⟩ =
            terminalTreeCollapseProjection n hn
              (terminalNonTreeGeometricEdge n hn e s) :=
          terminalCollapsedLoopSource_as_edge n hn e s
        _ = terminalTreeCollapseProjection n hn
              (terminalNonTreeGeometricEdge n hn f t) := by
          exact congrArg (terminalTreeCollapseProjection n hn)
            (hs.trans ht.symm)
        _ = terminalBouquetLoopSource n hn ⟨f, t⟩ :=
          (terminalCollapsedLoopSource_as_edge n hn f t).symm
    rcases terminalCollapsedLoopSeparation_proved n hn
      ⟨e, s⟩ ⟨f, t⟩ hq with hEq | hEnds
    · exact congrArg Sigma.fst hEq
    · exfalso
      have hbase : terminalBouquetLoopSource n hn ⟨e, s⟩ =
          terminalCollapseBasepoint n hn :=
        (terminal_nonTreeLoop_basepoint_iff n hn e s).2 hEnds.1
      apply htree
      apply (terminalCollapseProjection_eq_basepoint_iff n hn x).1
      calc
        terminalTreeCollapseProjection n hn x =
            terminalBouquetLoopSource n hn ⟨e, s⟩ := by
          rw [← hs]
          exact (terminalCollapsedLoopSource_as_edge n hn e s).symm
        _ = terminalCollapseBasepoint n hn := hbase

/-- The edge/edge seam is a CONSEQUENCE of the tree/edge seam.
So only ONE family of time-dependent compatibility statements is needed. -/
theorem terminalStage6_edge_edge_of_tree_edge
    (n : ℕ) (hn : n ≥ 4)
    (hTree : ∀ (e : terminalBouquetIndex n hn)
      (z : SeamI × terminalRealization n hn)
      (ht : z ∈ terminalGraphCellPrism n hn none)
      (he : z ∈ terminalGraphCellPrism n hn (some e)),
      terminalStage6SyncedTreeCellPrism n hn ⟨z, ht⟩ =
        terminalStage6CarrierSquare n hn e ⟨z, he⟩) :
    ∀ (e f : terminalBouquetIndex n hn)
      (z : SeamI × terminalRealization n hn)
      (he : z ∈ terminalGraphCellPrism n hn (some e))
      (hf : z ∈ terminalGraphCellPrism n hn (some f)),
      terminalStage6CarrierSquare n hn e ⟨z, he⟩ =
        terminalStage6CarrierSquare n hn f ⟨z, hf⟩ := by
  intro e f z he hf
  rcases terminalStage6_carrier_intersection_eq_or_tree n hn
    e f z.2 he hf with hef | htree
  · subst f
    rfl
  · have ht : z ∈ terminalGraphCellPrism n hn none := htree
    exact (hTree e z ht he).symm.trans (hTree f z ht hf)

/-- Having verified the tree/edge seam suffices for the *entire*
closed-cover gluing structure. -/
noncomputable def terminalStage6Seams_of_tree_edge
    (n : ℕ) (hn : n ≥ 4)
    (hTree : ∀ (e : terminalBouquetIndex n hn)
      (z : SeamI × terminalRealization n hn)
      (ht : z ∈ terminalGraphCellPrism n hn none)
      (he : z ∈ terminalGraphCellPrism n hn (some e)),
      terminalStage6SyncedTreeCellPrism n hn ⟨z, ht⟩ =
        terminalStage6CarrierSquare n hn e ⟨z, he⟩) :
    TerminalStage6Seams n hn where
  tree_edge := hTree
  edge_edge := terminalStage6_edge_edge_of_tree_edge n hn hTree

/-! ### Minimal last obligation: two paths on the endpoints of each edge.

The geometric intersection lemmas above ensure that it suffices to check
the square along parameters 0 and 1. The relevant tree points and their
carrier proofs are already available by `terminalStage6_endpoint_in_tree`.
-/

/-- EXACT remaining trace identities, for every non-tree edge, using
its actual free square and the synchronized tree prism. These are
mathematical conditions, NOT asserted to hold without proof here. -/
structure TerminalStage6VertexTraces (n : ℕ) (hn : n ≥ 4) : Type where
  first : ∀ (e : terminalBouquetIndex n hn) (t : SeamI),
    terminalStage6FreeNonTreeSquare n hn e (t, (0 : SeamI)) =
      terminalStage6SyncedTreeCellPrism n hn
        ⟨(t, terminalNonTreeGeometricEdge n hn e (0 : SeamI)),
          terminalStage6_endpoint_in_tree n hn e (0 : SeamI) (Or.inl rfl)⟩
  second : ∀ (e : terminalBouquetIndex n hn) (t : SeamI),
    terminalStage6FreeNonTreeSquare n hn e (t, (1 : SeamI)) =
      terminalStage6SyncedTreeCellPrism n hn
        ⟨(t, terminalNonTreeGeometricEdge n hn e (1 : SeamI)),
          terminalStage6_endpoint_in_tree n hn e (1 : SeamI) (Or.inr rfl)⟩

/-- Universal reduction from arbitrary tree/edge intersections to
endpoint identities. No continuity or edge-intersection hypothesis
is required beyond the already proved ones. -/
theorem terminalStage6_tree_edge_of_vertex_traces
    (n : ℕ) (hn : n ≥ 4)
    (V : TerminalStage6VertexTraces n hn) :
    ∀ (e : terminalBouquetIndex n hn)
      (z : SeamI × terminalRealization n hn)
      (ht : z ∈ terminalGraphCellPrism n hn none)
      (he : z ∈ terminalGraphCellPrism n hn (some e)),
      terminalStage6SyncedTreeCellPrism n hn ⟨z, ht⟩ =
        terminalStage6CarrierSquare n hn e ⟨z, he⟩ := by
  intro e z ht he
  rcases z with ⟨t, x⟩
  change x ∈ terminalTreeCarrier n hn at ht
  change x ∈ Set.range (terminalNonTreeGeometricEdge n hn e) at he
  rcases he with ⟨s, hs⟩
  have htree : terminalNonTreeGeometricEdge n hn e s ∈
      terminalTreeCarrier n hn := by
    rw [hs]
    exact ht
  rcases terminalStage6_edge_on_tree_is_endpoint n hn e s htree with h0 | h1
  · have hs0 : s = (0 : SeamI) := Subtype.ext h0
    subst s
    subst x
    calc
      terminalStage6SyncedTreeCellPrism n hn
          ⟨(t, terminalNonTreeGeometricEdge n hn e (0 : SeamI)), ht⟩ =
          terminalStage6FreeNonTreeSquare n hn e (t, (0 : SeamI)) :=
        (V.first e t).symm
      _ = terminalStage6CarrierSquare n hn e
          ⟨(t, terminalNonTreeGeometricEdge n hn e (0 : SeamI)),
            ⟨(0 : SeamI), rfl⟩⟩ :=
        (terminalStage6CarrierSquare_on_edge n hn e t (0 : SeamI)).symm
  · have hs1 : s = (1 : SeamI) := Subtype.ext h1
    subst s
    subst x
    calc
      terminalStage6SyncedTreeCellPrism n hn
          ⟨(t, terminalNonTreeGeometricEdge n hn e (1 : SeamI)), ht⟩ =
          terminalStage6FreeNonTreeSquare n hn e (t, (1 : SeamI)) :=
        (V.second e t).symm
      _ = terminalStage6CarrierSquare n hn e
          ⟨(t, terminalNonTreeGeometricEdge n hn e (1 : SeamI)),
            ⟨(1 : SeamI), rfl⟩⟩ :=
        (terminalStage6CarrierSquare_on_edge n hn e t (1 : SeamI)).symm

/-- All previously required gluing compatibilities, from ONLY the
fixed endpoint-track identities. -/
noncomputable def terminalStage6Seams_of_vertex_traces
    (n : ℕ) (hn : n ≥ 4) (V : TerminalStage6VertexTraces n hn) :
    TerminalStage6Seams n hn :=
  terminalStage6Seams_of_tree_edge n hn
    (terminalStage6_tree_edge_of_vertex_traces n hn V)

/-- End-to-end assembly, explicitly conditional on the ONE remaining
family of vertex trace identities. No false completion claim. -/
noncomputable def terminalStage6FinalEquiv_of_vertex_traces
    (n : ℕ) (hn : n ≥ 4) (V : TerminalStage6VertexTraces n hn) :
    ContinuousMap.HomotopyEquiv
      (terminalRealization n hn) (terminalBouquetSpace n hn) :=
  terminalStage6FinalEquiv_of_seams n hn
    (terminalStage6Seams_of_vertex_traces n hn V)

#check terminalStage6_edge_on_tree_is_endpoint
#check terminalStage6_endpoint_in_tree
#check terminalStage6_carrier_intersection_eq_or_tree
#check terminalStage6_edge_edge_of_tree_edge
#check terminalStage6_tree_edge_of_vertex_traces
#check terminalStage6Seams_of_vertex_traces
#check terminalStage6FinalEquiv_of_vertex_traces

#print axioms terminalStage6_carrier_intersection_eq_or_tree
#print axioms terminalStage6_tree_edge_of_vertex_traces
#print axioms terminalStage6FinalEquiv_of_vertex_traces

end MobiusTopology
