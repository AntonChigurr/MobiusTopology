import MobiusTopology.StageC_GraphPhaseOneSchedule
import Mathlib.Tactic

/-!
# C5 — assembling an entire first-phase schedule

This module converts a finite, proof-carrying parent-first schedule into a
single certified `PairCollapseChain`.  It uses the already compiled
`GraphPhaseOneState.step`: it does not assume a `RemovablePair` at any step.

The schedule is explicit data, not an axiom.  A later module must CONSTRUCT a
complete schedule for the particular Möbius residual graph Hₙ.  In particular,
this file alone does not prove that such a schedule exists for arbitrary edges.

No `sorry`, `admit`, or new axioms; Lean compilation is not yet verified.
-/

namespace MobiusTopology
namespace StageC

/-- All and only the vertices whose root-nonedge upper faces must be removed
in phase I of the graph-dual collapse. -/
def graphPhaseOneTargets
    (n : ℕ) (edges : Finset (Finset (Vertex n)))
    (a : Vertex n) : Finset (Vertex n) :=
  Finset.univ.filter (fun u =>
    a ≠ u ∧ ({a, u} : Finset (Vertex n)) ∉ edges)

/-- A finite rooted, parent-first schedule.  The `push` constructor records the
actual edge from each new vertex to its parent and verifies that the parent
is already processed or is immediately adjacent to the root.

This is stronger than merely listing candidate pairs: bad orders cannot be
represented without supplying an impossible proof. -/
inductive GraphPhaseOnePlan
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n))) (a : Vertex n) :
    Finset (Vertex n) → Type where
  | empty : GraphPhaseOnePlan n hn edges a ∅
  | push {D : Finset (Vertex n)}
      {priorPlan : GraphPhaseOnePlan n hn edges a D}
      (u parent : Vertex n)
      (hau : a ≠ u)
      (hap : a ≠ parent)
      (hup : u ≠ parent)
      (hnot : ({a, u} : Finset (Vertex n)) ∉ edges)
      (hedge : ({u, parent} : Finset (Vertex n)) ∈ edges)
      (hnew : u ∉ D)
      (hparent :
        ({a, parent} : Finset (Vertex n)) ∈ edges ∨ parent ∈ D) :
      GraphPhaseOnePlan n hn edges a (insert u D)

namespace GraphPhaseOnePlan

/-- All scheduled vertices genuinely belong to the phase-I target set. -/
theorem done_subset_targets
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    {D : Finset (Vertex n)}
    (plan : GraphPhaseOnePlan n hn edges a D) :
    D ⊆ graphPhaseOneTargets n edges a := by
  induction plan with
  | empty =>
      intro u hu
      simp at hu
  | push u parent hau hap hup hnot hedge hnew hparent ih =>
      intro v hv
      rcases Finset.mem_insert.mp hv with hEq | hOld
      · subst v
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_, ?_⟩
        · exact hau
        · exact hnot
      · exact ih hOld

/-- The central schedule theorem: every proof-carrying finite plan produces a
real collapse chain, and the resulting state's `done` field matches the plan.
This is proved by induction, applying `GraphPhaseOneState.step` at each stage. -/
noncomputable def execute
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    {D : Finset (Vertex n)}
    (plan : GraphPhaseOnePlan n hn edges a D) :
    { S : GraphPhaseOneState n hn edges a // S.done = D } := by
  induction plan with
  | empty =>
      exact ⟨GraphPhaseOneState.start n hn edges a, rfl⟩
  | push u parent hau hap hup hnot hedge hnew hparent ih =>
      have hnew' : u ∉ ih.1.done := by
        rw [ih.2]
        exact hnew
      have hparent' :
          ({a, parent} : Finset (Vertex n)) ∈ edges ∨
            parent ∈ ih.1.done := by
        rcases hparent with hroot | hdone
        · exact Or.inl hroot
        · apply Or.inr
          rw [ih.2]
          exact hdone
      let S' : GraphPhaseOneState n hn edges a :=
        ih.1.step u parent hau hap hup hnot hedge hnew' hparent'
      refine ⟨S', ?_⟩
      have hdone : S'.done = insert u ih.1.done := rfl
      rw [hdone, ih.2]

/-- The prefix chain starts in the dual graph and ends in the current complex.
Unlike a list of asserted steps, it has been checked by the inductive
`RemovablePair` certificates constructed in `GraphPhaseOneState.step`. -/
theorem execute_gives_chain
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    {D : Finset (Vertex n)}
    (plan : GraphPhaseOnePlan n hn edges a D) :
    PairCollapseChain n (graphDualCutComplex n hn edges)
      (plan.execute.1.K) :=
  plan.execute.1.chain

/-- A complete plan eliminates all phase-I upper faces, including the
root-edge candidates (which were never present in the dual graph). -/
theorem all_phaseOne_uppers_absent
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (plan : GraphPhaseOnePlan n hn edges a
      (graphPhaseOneTargets n edges a))
    (u : Vertex n) (hau : a ≠ u) :
    ¬ plan.execute.1.K.IsFace
      (graphPhaseOneUpper n a u : Set (Vertex n)) := by
  by_cases hedge : ({a, u} : Finset (Vertex n)) ∈ edges
  · intro hs
    have hOld : (graphDualCutComplex n hn edges).IsFace
        (graphPhaseOneUpper n a u : Set (Vertex n)) :=
      plan.execute.1.chain.face_subset _ hs
    exact (graphPhaseOne_root_edge_absent n hn edges a u hau hedge) hOld
  · have htarget : u ∈ graphPhaseOneTargets n edges a := by
      simp [graphPhaseOneTargets, hau, hedge]
    have hdone : u ∈ plan.execute.1.done := by
      rw [plan.execute.2]
      exact htarget
    exact plan.execute.1.gone u hdone

/-- A complete phase-I schedule has an honest first-phase collapse chain. -/
theorem full_phaseOne_chain
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (plan : GraphPhaseOnePlan n hn edges a
      (graphPhaseOneTargets n edges a)) :
    PairCollapseChain n (graphDualCutComplex n hn edges)
      plan.execute.1.K :=
  plan.execute_gives_chain

end GraphPhaseOnePlan
end StageC
end MobiusTopology
