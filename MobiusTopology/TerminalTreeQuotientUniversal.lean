import MobiusTopology.TerminalTreeContractible
import Mathlib.Topology.Maps.Basic

/-!
# Stage 6 — Universal property of contracting the spanning tree

This module works with the REAL quotient already defined in
`TerminalTreeSubcomplex`, not with an invented surrogate.

It proves:
* exactly which pairs of points are identified by the projection;
* precisely the fiber over the collapsed tree;
* injectivity of the quotient projection away from the tree;
* surjectivity;
* existence, continuity, and uniqueness of descent for maps
  constant on the whole tree;
* a necessary and sufficient factorization criterion for
  continuous maps out of the terminal graph.

This is groundwork for constructing the quotient as a bouquet of
circles.  It does NOT assert a homotopy equivalence from the graph
to the quotient.  That requires the separate cofibration/HEP argument.

All proof obligations are explicit; no proof placeholders or new axioms.
-/

namespace MobiusTopology

universe u

/-- A point in the original spanning-tree carrier. -/
noncomputable def terminalCollapseTreeWitness
    (n : ℕ) (hn : n ≥ 4) :
    terminalRealization n hn :=
  Classical.choose (terminalTreeCarrier_nonempty n hn)

/-- The chosen representative really belongs to the tree. -/
theorem terminalCollapseTreeWitness_mem
    (n : ℕ) (hn : n ≥ 4) :
    terminalCollapseTreeWitness n hn ∈ terminalTreeCarrier n hn :=
  Classical.choose_spec (terminalTreeCarrier_nonempty n hn)

/-- The distinguished point obtained by collapsing the entire tree. -/
noncomputable def terminalCollapseBasepoint
    (n : ℕ) (hn : n ≥ 4) :
    terminalTreeCollapsedSpace n hn :=
  terminalTreeCollapseProjection n hn
    (terminalCollapseTreeWitness n hn)

/-- Exact equality criterion for classes of the actual quotient. -/
theorem terminalCollapseProjection_eq_iff
    (n : ℕ) (hn : n ≥ 4)
    (x y : terminalRealization n hn) :
    terminalTreeCollapseProjection n hn x =
        terminalTreeCollapseProjection n hn y ↔
      x = y ∨
        (x ∈ terminalTreeCarrier n hn ∧
         y ∈ terminalTreeCarrier n hn) := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

/-- A point projects to the collapsed basepoint exactly when it
belongs to the geometric spanning tree. -/
theorem terminalCollapseProjection_eq_basepoint_iff
    (n : ℕ) (hn : n ≥ 4)
    (x : terminalRealization n hn) :
    terminalTreeCollapseProjection n hn x =
      terminalCollapseBasepoint n hn ↔
      x ∈ terminalTreeCarrier n hn := by
  constructor
  · intro h
    have hrel :=
      (terminalCollapseProjection_eq_iff n hn
        x (terminalCollapseTreeWitness n hn)).mp h
    rcases hrel with heq | ⟨hx, _⟩
    · rw [heq]
      exact terminalCollapseTreeWitness_mem n hn
    · exact hx
  · intro hx
    exact terminalTreeCollapseProjection_eq_of_mem
      n hn x (terminalCollapseTreeWitness n hn)
      hx (terminalCollapseTreeWitness_mem n hn)

/-- No two DISTINCT points outside the tree are collapsed together. -/
theorem terminalCollapseProjection_injOn_compl
    (n : ℕ) (hn : n ≥ 4) :
    Set.InjOn (terminalTreeCollapseProjection n hn)
      (terminalTreeCarrier n hn)ᶜ := by
  intro x hx y hy hxy
  rcases (terminalCollapseProjection_eq_iff n hn x y).mp hxy with
    h | ⟨hxt, _⟩
  · exact h
  · exact False.elim (hx hxt)

/-- The quotient projection is onto. -/
theorem terminalCollapseProjection_surjective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Surjective (terminalTreeCollapseProjection n hn) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨x, rfl⟩

/-- A function constant on the spanning tree descends to the
set-theoretic quotient; no continuity is required here. -/
def terminalCollapseLift
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type u}
    (f : terminalRealization n hn → Y)
    (hconstant : ∀ x y : terminalRealization n hn,
      x ∈ terminalTreeCarrier n hn →
      y ∈ terminalTreeCarrier n hn →
      f x = f y) :
    terminalTreeCollapsedSpace n hn → Y :=
  Quotient.lift f (by
    intro x y h
    rcases h with hxy | ⟨hx, hy⟩
    · exact congrArg f hxy
    · exact hconstant x y hx hy)

/-- Descending through the quotient does not change the original map. -/
theorem terminalCollapseLift_comp_projection
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type u}
    (f : terminalRealization n hn → Y)
    (hconstant : ∀ x y : terminalRealization n hn,
      x ∈ terminalTreeCarrier n hn →
      y ∈ terminalTreeCarrier n hn →
      f x = f y)
    (x : terminalRealization n hn) :
    terminalCollapseLift n hn f hconstant
      (terminalTreeCollapseProjection n hn x) = f x := by
  rfl

/-- The descended function is uniquely determined by its values
before quotienting.  No special topology on the codomain is needed. -/
theorem terminalCollapseLift_unique
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type u}
    (f : terminalRealization n hn → Y)
    (hconstant : ∀ x y : terminalRealization n hn,
      x ∈ terminalTreeCarrier n hn →
      y ∈ terminalTreeCarrier n hn →
      f x = f y)
    (g : terminalTreeCollapsedSpace n hn → Y)
    (hg : ∀ x : terminalRealization n hn,
      g (terminalTreeCollapseProjection n hn x) = f x) :
    g = terminalCollapseLift n hn f hconstant := by
  funext q
  refine Quotient.inductionOn q ?_
  intro x
  exact (hg x).trans
    (terminalCollapseLift_comp_projection n hn f hconstant x).symm

/-- The quotient topology gives continuity of every descended
continuous map that is constant on the whole geometric tree. -/
theorem terminalCollapseLift_continuous
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type u} [TopologicalSpace Y]
    (f : terminalRealization n hn → Y)
    (hf : Continuous f)
    (hconstant : ∀ x y : terminalRealization n hn,
      x ∈ terminalTreeCarrier n hn →
      y ∈ terminalTreeCarrier n hn →
      f x = f y) :
    Continuous (terminalCollapseLift n hn f hconstant) := by
  apply (terminalTreeCollapseProjection_isQuotientMap n hn).continuous_iff.mpr
  change Continuous f
  exact hf

/-- The descended continuous map as an actual Mathlib `ContinuousMap`. -/
noncomputable def terminalCollapseContinuousLift
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type u} [TopologicalSpace Y]
    (f : C(terminalRealization n hn, Y))
    (hconstant : ∀ x y : terminalRealization n hn,
      x ∈ terminalTreeCarrier n hn →
      y ∈ terminalTreeCarrier n hn →
      f x = f y) :
    C(terminalTreeCollapsedSpace n hn, Y) :=
  ⟨terminalCollapseLift n hn f hconstant,
    terminalCollapseLift_continuous n hn f f.continuous hconstant⟩

/-- Universal property: a continuous function on the terminal graph
factors through its tree-collapse quotient if and only if its values
agree at every pair of points of the spanning tree. -/
theorem terminalCollapseContinuous_factors_iff
    (n : ℕ) (hn : n ≥ 4)
    {Y : Type u} [TopologicalSpace Y]
    (f : C(terminalRealization n hn, Y)) :
    (∃ g : C(terminalTreeCollapsedSpace n hn, Y),
      ∀ x : terminalRealization n hn,
        g (terminalTreeCollapseProjection n hn x) = f x) ↔
    (∀ x y : terminalRealization n hn,
      x ∈ terminalTreeCarrier n hn →
      y ∈ terminalTreeCarrier n hn →
      f x = f y) := by
  constructor
  · rintro ⟨g, hg⟩ x y hx hy
    calc
      f x = g (terminalTreeCollapseProjection n hn x) := (hg x).symm
      _ = g (terminalTreeCollapseProjection n hn y) := by
        congr 1
        exact terminalTreeCollapseProjection_eq_of_mem n hn x y hx hy
      _ = f y := hg y
  · intro hc
    refine ⟨terminalCollapseContinuousLift n hn f hc, ?_⟩
    intro x
    exact terminalCollapseLift_comp_projection n hn f hc x

#check terminalCollapseProjection_eq_iff
#check terminalCollapseProjection_eq_basepoint_iff
#check terminalCollapseProjection_injOn_compl
#check terminalCollapseLift_continuous
#check terminalCollapseContinuous_factors_iff

#print axioms terminalCollapseProjection_eq_basepoint_iff
#print axioms terminalCollapseProjection_injOn_compl
#print axioms terminalCollapseLift_continuous
#print axioms terminalCollapseContinuous_factors_iff

end MobiusTopology
