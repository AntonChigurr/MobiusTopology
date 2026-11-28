import MobiusTopology.StageC_GraphPhaseOneFullSchedule
import Mathlib.Tactic

/-!
# C5 — explicit five-vertex first-phase schedule at root n

The residual graph H_n of the Mobius-ladder dual-collapse algorithm has,
for root a=n, exactly five non-neighbours:
  1, n+2, 2*n-1, n-2, n-1.

This file constructs an ACTUAL `GraphPhaseOnePlan` with those five vertices
in that order. The exceptional parents for n=4 and n=5 are built into the
schedule. The only assumptions are checkable adjacency facts about `edges`
and an exact description of the five root non-neighbours.

IMPORTANT: This file does not yet prove those adjacency facts for the residual
Mobius graph H_n. That is the next independent, finite-combinatorial theorem.
There are no new axioms, sorry, or admit.
-/

namespace MobiusTopology
namespace StageC

-- All numbers below are ordinary Fin representatives; n >= 4 guarantees bounds.
def mobiusPlanRoot (n : ℕ) (hn : 4 ≤ n) : Vertex n :=
  ⟨n, by omega⟩
def mobiusPlanZero (n : ℕ) (hn : 4 ≤ n) : Vertex n :=
  ⟨0, by omega⟩
def mobiusPlanTwo (n : ℕ) (hn : 4 ≤ n) : Vertex n :=
  ⟨2, by omega⟩
def mobiusPlanU1 (n : ℕ) (hn : 4 ≤ n) : Vertex n :=
  ⟨1, by omega⟩
def mobiusPlanU2 (n : ℕ) (hn : 4 ≤ n) : Vertex n :=
  ⟨n + 2, by omega⟩
def mobiusPlanU3 (n : ℕ) (hn : 4 ≤ n) : Vertex n :=
  ⟨2 * n - 1, by omega⟩
def mobiusPlanU4 (n : ℕ) (hn : 4 ≤ n) : Vertex n :=
  ⟨n - 2, by omega⟩
def mobiusPlanU5 (n : ℕ) (hn : 4 ≤ n) : Vertex n :=
  ⟨n - 1, by omega⟩

-- Parent of U1 is always n+1.
def mobiusPlanP1 (n : ℕ) (hn : 4 ≤ n) : Vertex n :=
  ⟨n + 1, by omega⟩
-- For n=4, U2=n+2 has parent n+1; otherwise its parent is 0.
def mobiusPlanP2 (n : ℕ) (hn : 4 ≤ n) : Vertex n :=
  if n = 4 then mobiusPlanP1 n hn else mobiusPlanZero n hn
-- U3=2*n-1 always has parent 0.
def mobiusPlanP3 (n : ℕ) (hn : 4 ≤ n) : Vertex n :=
  mobiusPlanZero n hn
-- For n=4, U4=n-2 has parent U2; otherwise parent 0.
def mobiusPlanP4 (n : ℕ) (hn : 4 ≤ n) : Vertex n :=
  if n = 4 then mobiusPlanU2 n hn else mobiusPlanZero n hn
-- For n=4, U5=n-1 has parent U3;
-- for n=5, it has parent U2; otherwise parent 2.
def mobiusPlanP5 (n : ℕ) (hn : 4 ≤ n) : Vertex n :=
  if n = 4 then mobiusPlanU3 n hn else
  if n = 5 then mobiusPlanU2 n hn else mobiusPlanTwo n hn

/-- The exact set of five target vertices, ordered as they are processed. -/
def mobiusFiveTargets (n : ℕ) (hn : 4 ≤ n) : Finset (Vertex n) :=
  insert (mobiusPlanU5 n hn)
    (insert (mobiusPlanU4 n hn)
      (insert (mobiusPlanU3 n hn)
        (insert (mobiusPlanU2 n hn)
          (insert (mobiusPlanU1 n hn) ∅))))

/-- Explicit, testable edge information needed for the root-n plan.
For H_n these conditions follow from the concrete list of removed edges;
they are NOT postulated as global axioms. -/
structure MobiusRootEdgeFacts (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n))) : Prop where
  targets :
    graphPhaseOneTargets n edges (mobiusPlanRoot n hn) =
      mobiusFiveTargets n hn
  simple : ∀ e, e ∈ edges → e.card = 2
  rootZero :
    ({mobiusPlanRoot n hn, mobiusPlanZero n hn} :
      Finset (Vertex n)) ∈ edges
  rootP1 :
    ({mobiusPlanRoot n hn, mobiusPlanP1 n hn} :
      Finset (Vertex n)) ∈ edges
  rootTwo : 6 ≤ n →
    ({mobiusPlanRoot n hn, mobiusPlanTwo n hn} :
      Finset (Vertex n)) ∈ edges
  edge1 :
    ({mobiusPlanU1 n hn, mobiusPlanP1 n hn} :
      Finset (Vertex n)) ∈ edges
  edge2 :
    ({mobiusPlanU2 n hn, mobiusPlanP2 n hn} :
      Finset (Vertex n)) ∈ edges
  edge3 :
    ({mobiusPlanU3 n hn, mobiusPlanP3 n hn} :
      Finset (Vertex n)) ∈ edges
  edge4 :
    ({mobiusPlanU4 n hn, mobiusPlanP4 n hn} :
      Finset (Vertex n)) ∈ edges
  edge5 :
    ({mobiusPlanU5 n hn, mobiusPlanP5 n hn} :
      Finset (Vertex n)) ∈ edges

/-- A complete five-step phase-I schedule, uniform for n >= 4, provided
that the residual graph has the explicitly listed edge pattern.
No free-pair hypothesis is assumed: `GraphPhaseOnePlan.execute` supplies
all five actual `RemovablePair` certificates. -/
theorem mobiusFiveRootPlan
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n)))
    (facts : MobiusRootEdgeFacts n hn edges) :
    Nonempty (GraphPhaseOnePlan n hn edges (mobiusPlanRoot n hn)
      (graphPhaseOneTargets n edges (mobiusPlanRoot n hn))) := by
  classical
  let a := mobiusPlanRoot n hn
  let u1 := mobiusPlanU1 n hn
  let u2 := mobiusPlanU2 n hn
  let u3 := mobiusPlanU3 n hn
  let u4 := mobiusPlanU4 n hn
  let u5 := mobiusPlanU5 n hn
  let p1 := mobiusPlanP1 n hn
  let p2 := mobiusPlanP2 n hn
  let p3 := mobiusPlanP3 n hn
  let p4 := mobiusPlanP4 n hn
  let p5 := mobiusPlanP5 n hn

  have target (u : Vertex n) (hu : u ∈ mobiusFiveTargets n hn) :
      a ≠ u ∧ ({a, u} : Finset (Vertex n)) ∉ edges := by
    have hu' : u ∈ graphPhaseOneTargets n edges a := by
      rw [facts.targets]
      exact hu
    simpa [graphPhaseOneTargets] using hu'

  have t1 : a ≠ u1 ∧ ({a, u1} : Finset (Vertex n)) ∉ edges :=
    target u1 (by simp [u1, mobiusFiveTargets])
  have t2 : a ≠ u2 ∧ ({a, u2} : Finset (Vertex n)) ∉ edges :=
    target u2 (by simp [u2, mobiusFiveTargets])
  have t3 : a ≠ u3 ∧ ({a, u3} : Finset (Vertex n)) ∉ edges :=
    target u3 (by simp [u3, mobiusFiveTargets])
  have t4 : a ≠ u4 ∧ ({a, u4} : Finset (Vertex n)) ∉ edges :=
    target u4 (by simp [u4, mobiusFiveTargets])
  have t5 : a ≠ u5 ∧ ({a, u5} : Finset (Vertex n)) ∉ edges :=
    target u5 (by simp [u5, mobiusFiveTargets])

  have edge_ne (x y : Vertex n)
      (hxy : ({x, y} : Finset (Vertex n)) ∈ edges) : x ≠ y := by
    intro heq
    subst y
    have hc := facts.simple _ hxy
    simp at hc

  have hp1 : a ≠ p1 := edge_ne a p1 facts.rootP1
  have hp2 : a ≠ p2 := by
    by_cases h4 : n = 4
    · have h : a ≠ mobiusPlanP1 n hn := edge_ne _ _ facts.rootP1
      simpa [p2, mobiusPlanP2, h4] using h
    · have h : a ≠ mobiusPlanZero n hn := edge_ne _ _ facts.rootZero
      simpa [p2, mobiusPlanP2, h4] using h
  have hp3 : a ≠ p3 := edge_ne a p3 facts.rootZero
  have hp4 : a ≠ p4 := by
    by_cases h4 : n = 4
    · simpa [p4, mobiusPlanP4, h4] using t2.1
    · have h : a ≠ mobiusPlanZero n hn := edge_ne _ _ facts.rootZero
      simpa [p4, mobiusPlanP4, h4] using h
  have hp5 : a ≠ p5 := by
    by_cases h4 : n = 4
    · simpa [p5, mobiusPlanP5, h4] using t3.1
    · by_cases h5 : n = 5
      · simpa [p5, mobiusPlanP5, h4, h5] using t2.1
      · have h6 : 6 ≤ n := by omega
        have h : a ≠ mobiusPlanTwo n hn := edge_ne _ _ (facts.rootTwo h6)
        simpa [p5, mobiusPlanP5, h4, h5] using h
  have hUp1 : u1 ≠ p1 := edge_ne u1 p1 facts.edge1
  have hUp2 : u2 ≠ p2 := edge_ne u2 p2 facts.edge2
  have hUp3 : u3 ≠ p3 := edge_ne u3 p3 facts.edge3
  have hUp4 : u4 ≠ p4 := edge_ne u4 p4 facts.edge4
  have hUp5 : u5 ≠ p5 := edge_ne u5 p5 facts.edge5

  -- All five vertices are distinct, including the small cases n=4,5.
  have new2 : u2 ∉ insert u1 (∅ : Finset (Vertex n)) := by
    intro h
    have heq : u2 = u1 := by simpa using h
    have hv := congrArg Fin.val heq
    dsimp [u2, u1, mobiusPlanU2, mobiusPlanU1] at hv
    omega
  have new3 : u3 ∉ insert u2 (insert u1 (∅ : Finset (Vertex n))) := by
    intro h
    have hh : u3 = u2 ∨ u3 = u1 := by simpa using h
    rcases hh with heq | heq
    · have hv := congrArg Fin.val heq
      dsimp [u3, u2, mobiusPlanU3, mobiusPlanU2] at hv
      omega
    · have hv := congrArg Fin.val heq
      dsimp [u3, u1, mobiusPlanU3, mobiusPlanU1] at hv
      omega
  have new4 : u4 ∉ insert u3 (insert u2 (insert u1
      (∅ : Finset (Vertex n)))) := by
    intro h
    have hh : u4 = u3 ∨ u4 = u2 ∨ u4 = u1 := by simpa using h
    rcases hh with heq | heq | heq
    · have hv := congrArg Fin.val heq
      dsimp [u4, u3, mobiusPlanU4, mobiusPlanU3] at hv
      omega
    · have hv := congrArg Fin.val heq
      dsimp [u4, u2, mobiusPlanU4, mobiusPlanU2] at hv
      omega
    · have hv := congrArg Fin.val heq
      dsimp [u4, u1, mobiusPlanU4, mobiusPlanU1] at hv
      omega
  have new5 : u5 ∉ insert u4 (insert u3 (insert u2 (insert u1
      (∅ : Finset (Vertex n))))) := by
    intro h
    have hh : u5 = u4 ∨ u5 = u3 ∨ u5 = u2 ∨ u5 = u1 := by
      simpa using h
    rcases hh with heq | heq | heq | heq
    · have hv := congrArg Fin.val heq
      dsimp [u5, u4, mobiusPlanU5, mobiusPlanU4] at hv
      omega
    · have hv := congrArg Fin.val heq
      dsimp [u5, u3, mobiusPlanU5, mobiusPlanU3] at hv
      omega
    · have hv := congrArg Fin.val heq
      dsimp [u5, u2, mobiusPlanU5, mobiusPlanU2] at hv
      omega
    · have hv := congrArg Fin.val heq
      dsimp [u5, u1, mobiusPlanU5, mobiusPlanU1] at hv
      omega

  have parent2 :
      ({a, p2} : Finset (Vertex n)) ∈ edges ∨
        p2 ∈ insert u1 (∅ : Finset (Vertex n)) := by
    by_cases h4 : n = 4
    · left
      simpa [p2, mobiusPlanP2, h4] using facts.rootP1
    · left
      simpa [p2, mobiusPlanP2, h4] using facts.rootZero
  have parent3 :
      ({a, p3} : Finset (Vertex n)) ∈ edges ∨
        p3 ∈ insert u2 (insert u1 (∅ : Finset (Vertex n))) :=
    Or.inl facts.rootZero
  have parent4 :
      ({a, p4} : Finset (Vertex n)) ∈ edges ∨
        p4 ∈ insert u3 (insert u2 (insert u1 (∅ : Finset (Vertex n)))) := by
    by_cases h4 : n = 4
    · right
      simp [p4, mobiusPlanP4, h4, u2]
    · left
      simpa [p4, mobiusPlanP4, h4] using facts.rootZero
  have parent5 :
      ({a, p5} : Finset (Vertex n)) ∈ edges ∨
        p5 ∈ insert u4 (insert u3 (insert u2 (insert u1
          (∅ : Finset (Vertex n))))) := by
    by_cases h4 : n = 4
    · right
      simp [p5, mobiusPlanP5, h4, u1, u2, u3, u4]
    · by_cases h5 : n = 5
      · right
        simp [p5, mobiusPlanP5, h5, u1, u2, u3, u4]
      · left
        have h6 : 6 ≤ n := by omega
        simpa [p5, mobiusPlanP5, h4, h5] using facts.rootTwo h6
  have q1 : GraphPhaseOnePlan n hn edges a
      (insert u1 (∅ : Finset (Vertex n))) :=
    GraphPhaseOnePlan.push (priorPlan := GraphPhaseOnePlan.empty)
      u1 p1 t1.1 hp1 hUp1 t1.2
      facts.edge1 (by simp) (Or.inl facts.rootP1)
  have q2 : GraphPhaseOnePlan n hn edges a
      (insert u2 (insert u1 (∅ : Finset (Vertex n)))) :=
    GraphPhaseOnePlan.push (priorPlan := q1) u2 p2 t2.1 hp2 hUp2 t2.2
      facts.edge2 new2 parent2
  have q3 : GraphPhaseOnePlan n hn edges a
      (insert u3 (insert u2 (insert u1 (∅ : Finset (Vertex n))))) :=
    GraphPhaseOnePlan.push (priorPlan := q2) u3 p3 t3.1 hp3 hUp3 t3.2
      facts.edge3 new3 parent3
  have q4 : GraphPhaseOnePlan n hn edges a
      (insert u4 (insert u3 (insert u2 (insert u1
        (∅ : Finset (Vertex n)))))) :=
    GraphPhaseOnePlan.push (priorPlan := q3) u4 p4 t4.1 hp4 hUp4 t4.2
      facts.edge4 new4 parent4
  have q5 : GraphPhaseOnePlan n hn edges a (mobiusFiveTargets n hn) := by
    exact GraphPhaseOnePlan.push (priorPlan := q4) u5 p5 t5.1 hp5 hUp5 t5.2
      facts.edge5 new5 parent5
  exact ⟨by simpa [facts.targets] using q5⟩

/-- Immediately obtain a genuine free-pair chain through all phase-I steps. -/
theorem mobiusFiveRootPlan_gives_chain
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n)))
    (facts : MobiusRootEdgeFacts n hn edges) :
    ∃ L : CutComplex n,
      PairCollapseChain n (graphDualCutComplex n hn edges) L ∧
      ∀ u : Vertex n, mobiusPlanRoot n hn ≠ u →
        ¬ L.IsFace (graphPhaseOneUpper n (mobiusPlanRoot n hn) u :
          Set (Vertex n)) := by
  classical
  obtain ⟨plan⟩ := mobiusFiveRootPlan n hn edges facts
  refine ⟨plan.execute.1.K, plan.full_phaseOne_chain, ?_⟩
  intro u hu
  exact plan.all_phaseOne_uppers_absent u hu

end StageC
end MobiusTopology
