import MobiusTopology.TerminalPruningConnectivity
import Mathlib.Topology.Homotopy.Contractible

/-!
# Stage 6: contractibility of the actual spanning-tree realization

The already verified pruning theorem gives a homotopy equivalence
from the full tree realization to the subspace supported on one root.
Here we prove that this latter subspace has exactly one point,
construct its homeomorphism to `Unit`, and conclude that the full
geometric tree is contractible.

This theorem concerns the TREE. It does not yet prove that collapsing
the tree INSIDE the ambient graph is a homotopy equivalence, nor that
the resulting quotient is a wedge of circles.

There are no sorry/admit/axiom declarations in this file.
-/

namespace MobiusTopology

/-- Every coordinate outside the chosen root vanishes in the
root-supported realization. -/
theorem terminalRestrictedSingleton_zero_other
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n)
    (w : terminalRestrictedTreeSpace n hn ({root} : Finset (Vertex n)))
    (x : Vertex n) (hx : x ≠ root) :
    w.1.1 x = 0 := by
  apply w.2 x
  simpa only [Finset.mem_singleton] using hx

/-- Since the coordinates sum to one, the weight at the only
remaining vertex must be exactly one. -/
theorem terminalRestrictedSingleton_weight_root
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n)
    (w : terminalRestrictedTreeSpace n hn ({root} : Finset (Vertex n))) :
    w.1.1 root = 1 := by
  classical
  have hsum : (∑ x : Vertex n, w.1.1 x) = 1 := w.1.2.1.2
  have hsingle : (∑ x : Vertex n, w.1.1 x) = w.1.1 root := by
    apply Finset.sum_eq_single root
    · intro x hx hne
      exact terminalRestrictedSingleton_zero_other n hn root w x hne
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ root))
  rw [hsingle] at hsum
  exact hsum

/-- The only possible barycentric coordinate vector in the
root-supported space is the canonical vertex vector. -/
theorem terminalRestrictedSingleton_coordinates
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n)
    (w : terminalRestrictedTreeSpace n hn ({root} : Finset (Vertex n))) :
    w.1.1 = barycentricVertex n root := by
  funext x
  by_cases hx : x = root
  · subst x
    simpa only [barycentricVertex_apply_self] using
      (terminalRestrictedSingleton_weight_root n hn root w)
  · simpa only [barycentricVertex_apply_other n root x hx] using
      (terminalRestrictedSingleton_zero_other n hn root w x hx)

/-- The canonical barycentric point of the root, viewed in the
space supported only at that root. -/
noncomputable def terminalRestrictedRootPoint
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n) :
    terminalRestrictedTreeSpace n hn ({root} : Finset (Vertex n)) := by
  refine ⟨terminalTreeVertex n hn root, ?_⟩
  intro x hx
  have hne : x ≠ root := by
    intro heq
    apply hx
    simp [heq]
  change barycentricVertex n root x = 0
  exact barycentricVertex_apply_other n root x hne

/-- No two different points can exist in the singleton-supported
realization. -/
theorem terminalRestrictedSingleton_subsingleton
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n) :
    Subsingleton
      (terminalRestrictedTreeSpace n hn ({root} : Finset (Vertex n))) := by
  constructor
  intro w z
  apply Subtype.ext
  apply Subtype.ext
  exact (terminalRestrictedSingleton_coordinates n hn root w).trans
    (terminalRestrictedSingleton_coordinates n hn root z).symm

/-- The singleton-supported realization is not just contractible:
it is HOMEOMORPHIC to the one-point space `Unit`. -/
noncomputable def terminalRestrictedSingletonHomeomorph
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n) :
    terminalRestrictedTreeSpace n hn ({root} : Finset (Vertex n)) ≃ₜ Unit where
  toFun := fun _ => ()
  invFun := fun _ => terminalRestrictedRootPoint n hn root
  left_inv := by
    intro w
    have := terminalRestrictedSingleton_subsingleton n hn root
    exact Subsingleton.elim _ _
  right_inv := by
    intro y
    cases y
    rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- Actual Mathlib homotopy equivalence between the chosen spanning
tree's geometric realization and a point. This composes the already
checked root-preserving pruning chain with the singleton homeomorphism. -/
noncomputable def terminalTreeHomotopyEquivUnit
    (n : ℕ) (hn : n ≥ 4) (root : Vertex n) :
    ContinuousMap.HomotopyEquiv (terminalTreeRealization n hn) Unit := by
  let e0 := (terminalRestrictedUnivHomeomorph n hn).symm.toHomotopyEquiv
  let e1 := Classical.choice (terminalTree_homotopyEquiv_singleton n hn root)
  let e2 := (terminalRestrictedSingletonHomeomorph n hn root).toHomotopyEquiv
  exact e0.trans (e1.trans e2)

/-- **The geometric realization of our actual chosen spanning tree
is contractible for every n >= 4.** -/
theorem terminalTree_contractible
    (n : ℕ) (hn : n ≥ 4) :
    ContractibleSpace (terminalTreeRealization n hn) := by
  let root : Vertex n := ⟨0, by omega⟩
  exact (terminalTreeHomotopyEquivUnit n hn root).contractibleSpace

#check terminalRestrictedSingleton_coordinates
#check terminalRestrictedSingletonHomeomorph
#check terminalTreeHomotopyEquivUnit
#check terminalTree_contractible

#print axioms terminalRestrictedSingletonHomeomorph
#print axioms terminalTreeHomotopyEquivUnit
#print axioms terminalTree_contractible

end MobiusTopology
