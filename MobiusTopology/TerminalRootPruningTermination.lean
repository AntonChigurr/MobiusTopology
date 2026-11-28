import MobiusTopology.TerminalPruningCombinatorics

/-!
# Stage 6 — A termination principle for rooted leaf pruning

This module does NOT assume that arbitrary subsets admit a leaf.
That assertion is false for disconnected subsets.

Instead, progress is required ONLY for sets actually reachable
from the original full vertex set by root-preserving pruning steps.

The current outstanding graph-theoretic obligation is to prove
`terminalRootPruning_progress` for those reachable sets, using the
connectedness of the induced graph and preservation of connectedness
when a leaf is removed.

No extra axioms or proof placeholders are introduced.
-/

namespace MobiusTopology

/-- A leaf deletion that leaves the selected root in the active set. -/
def TerminalRootPruningStep
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n)
    (S T : Finset (Vertex n)) : Prop :=
  TerminalPruningStep n hn S T ∧ root ∈ T

/-- Root-preserving pruning genuinely removes a vertex. -/
theorem terminalRootPruningStep_strict_card
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n)
    (S T : Finset (Vertex n))
    (h : TerminalRootPruningStep n hn root S T) :
    T.card < S.card :=
  terminalPruningStep_strict_card n hn S T h.1

/-- The root is explicitly protected by a certified step. -/
theorem terminalRootPruningStep_root_mem
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n)
    (S T : Finset (Vertex n))
    (h : TerminalRootPruningStep n hn root S T) :
    root ∈ T := h.2

/-- The checked first-step theorem supplies a root-preserving step. -/
theorem terminalRootPruningStep_first
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n) :
    ∃ T : Finset (Vertex n),
      TerminalRootPruningStep n hn root Finset.univ T := by
  obtain ⟨T, hstep, hroot⟩ :=
    terminalPruningStep_from_univ_preserves_root n hn root
  exact ⟨T, hstep, hroot⟩

/-- Every vertex set reached by this relation contains the root. -/
theorem terminalRootPruningChain_root_mem
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n)
    (S : Finset (Vertex n))
    (h : Relation.ReflTransGen
      (TerminalRootPruningStep n hn root) Finset.univ S) :
    root ∈ S := by
  induction h with
  | refl =>
      exact Finset.mem_univ root
  | tail _ hstep _ =>
      exact hstep.2

/-- Forgetting root preservation gives an actual sequence of certified
geometric leaf retractions. -/
theorem terminalRootPruningChain_to_pruningChain
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n)
    (S T : Finset (Vertex n))
    (h : Relation.ReflTransGen
      (TerminalRootPruningStep n hn root) S T) :
    Relation.ReflTransGen (TerminalPruningStep n hn) S T := by
  induction h with
  | refl =>
      exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih hstep.1

/-- The exact remaining progress obligation.  It is restricted to
vertex subsets reachable by legitimate pruning from the full tree,
rather than arbitrary, potentially disconnected subsets. -/
def TerminalRootPruningProgress
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n) : Prop :=
  ∀ S : Finset (Vertex n),
    Relation.ReflTransGen
      (TerminalRootPruningStep n hn root) Finset.univ S →
    S ≠ {root} →
    ∃ T : Finset (Vertex n),
      TerminalRootPruningStep n hn root S T

/-- Once genuine progress on reachable subsets is available, the
strictly decreasing cardinality measure forces the process to reach
exactly the singleton root.  No leaf existence claim is hidden in
this theorem: it is precisely the explicit `hprogress` hypothesis. -/
theorem terminalRootPruningChain_to_singleton_of_progress
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n)
    (hprogress : TerminalRootPruningProgress n hn root) :
    Relation.ReflTransGen
      (TerminalRootPruningStep n hn root) Finset.univ {root} := by
  let R := TerminalRootPruningStep n hn root
  have extend :
      ∀ k : ℕ, ∀ S : Finset (Vertex n),
        S.card = k →
        Relation.ReflTransGen R Finset.univ S →
        Relation.ReflTransGen R S {root} := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro S hcard hreach
        by_cases heq : S = {root}
        · subst S
          exact Relation.ReflTransGen.refl
        · obtain ⟨T, hstep⟩ := hprogress S hreach heq
          have hsmall : T.card < k := by
            rw [← hcard]
            exact terminalRootPruningStep_strict_card n hn root S T hstep
          have hreachT : Relation.ReflTransGen R Finset.univ T :=
            Relation.ReflTransGen.tail hreach hstep
          exact Relation.ReflTransGen.head hstep
            (ih T.card hsmall T rfl hreachT)
  exact extend Finset.univ.card Finset.univ rfl
    Relation.ReflTransGen.refl

/-- Under that same explicit progress obligation, the existing
composition theorem supplies the homotopy equivalence of the whole
tree with the root-supported subspace. -/
theorem terminalRootPruning_realizations_equiv_of_progress
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n)
    (hprogress : TerminalRootPruningProgress n hn root) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (terminalRestrictedTreeSpace n hn Finset.univ)
      (terminalRestrictedTreeSpace n hn {root})) := by
  apply terminalPruningChain_hasHomotopyEquiv n hn
    Finset.univ {root}
  apply terminalRootPruningChain_to_pruningChain n hn root
  exact terminalRootPruningChain_to_singleton_of_progress
    n hn root hprogress

#check terminalRootPruningStep_first
#check terminalRootPruningChain_root_mem
#check terminalRootPruningChain_to_singleton_of_progress
#check terminalRootPruning_realizations_equiv_of_progress

#print axioms terminalRootPruningChain_to_singleton_of_progress
#print axioms terminalRootPruning_realizations_equiv_of_progress

end MobiusTopology
