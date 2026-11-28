import MobiusTopology.StageC_PhaseTwoAfterFiveRoot
import MobiusTopology.StageC_GraphPhaseOneSchedule
import Mathlib.Tactic

/-!
# C5: all phase-II graph-dual collapses, in an arbitrary order

The invariant is that (i) all phase-I upper facets are absent; (ii) every
unprocessed phase-II upper facet is still present; and (iii) each processed
phase-II upper facet has been deleted.  Every step is certified by an actual
`RemovablePair` from the compiled phase-II theorem.

The module is intentionally conditional on the phase-I initial `active`
invariant. The remaining Möbius-specific proof must establish that condition
for the five-step phase-I chain, and then identify the resulting normal form.

No `sorry`, `admit`, or new axioms. This file has not been run through the
user's pinned Lean/mathlib build.
-/

namespace MobiusTopology
namespace StageC

/-- Every two-element nonedge avoiding the chosen root. -/
def graphPhaseTwoTargets
    (n : ℕ) (edges : Finset (Finset (Vertex n))) (a : Vertex n) :
    Finset (Finset (Vertex n)) := by
  classical
  exact Finset.univ.filter (fun e =>
    e.card = 2 ∧ a ∉ e ∧ e ∉ edges)

/-- All phase-II upper facets have cardinality `2n-2`. -/
theorem graphPhaseTwo_upper_card_exact
    (n : ℕ) (hn : 4 ≤ n) (a : Vertex n)
    (e : Finset (Vertex n)) (he : e.card = 2) (ha : a ∉ e) :
    (graphPhaseTwoUpper n a e).card = 2 * n - 2 := by
  have hlow := graphPhaseTwoLower_card n hn a e he ha
  have hhigh := graphPhaseTwo_upper_card n a e
  omega

/-- The map from a two-element root-free nonedge to its upper facet is
injective. This guarantees no earlier phase-II collapse removes a different
unprocessed upper facet. -/
theorem graphPhaseTwo_upper_injective
    (n : ℕ) (a : Vertex n)
    (e f : Finset (Vertex n)) (hae : a ∉ e) (haf : a ∉ f)
    (hef : e ≠ f) :
    graphPhaseTwoUpper n a e ≠ graphPhaseTwoUpper n a f := by
  intro hEq
  have hComp := congrArg
    (fun s : Finset (Vertex n) => Finset.univ \ s) hEq
  rw [graphPhaseTwo_complement n a e hae,
      graphPhaseTwo_complement n a f haf] at hComp
  exact hef hComp

/-- A certified prefix of phase II, starting from the graph Alexander dual.
`done` contains processed nonedges; `active` preserves all other relevant
upper facets, while `gone` records the processed ones. -/
structure GraphPhaseTwoState
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n))) (a : Vertex n) where
  K : CutComplex n
  done : Finset (Finset (Vertex n))
  chain : PairCollapseChain n (graphDualCutComplex n hn edges) K
  rootGone : ∀ x : Vertex n, a ≠ x →
    ¬ K.IsFace (graphPhaseOneUpper n a x : Set (Vertex n))
  active : ∀ e : Finset (Vertex n),
    e ∈ graphPhaseTwoTargets n edges a → e ∉ done →
      K.IsFace (graphPhaseTwoUpper n a e : Set (Vertex n))
  gone : ∀ e : Finset (Vertex n), e ∈ done →
    ¬ K.IsFace (graphPhaseTwoUpper n a e : Set (Vertex n))

/-- The empty phase-II prefix. The only nontrivial input is the statement
that phase I did not remove any phase-II upper facet. -/
noncomputable def GraphPhaseTwoState.start
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n))) (a : Vertex n)
    (K : CutComplex n)
    (hchain : PairCollapseChain n (graphDualCutComplex n hn edges) K)
    (hroot : ∀ x : Vertex n, a ≠ x →
      ¬ K.IsFace (graphPhaseOneUpper n a x : Set (Vertex n)))
    (hactive : ∀ e : Finset (Vertex n),
      e ∈ graphPhaseTwoTargets n edges a →
        K.IsFace (graphPhaseTwoUpper n a e : Set (Vertex n))) :
    GraphPhaseTwoState n hn edges a where
  K := K
  done := ∅
  chain := hchain
  rootGone := hroot
  active := by
    intro e he _
    exact hactive e he
  gone := by
    intro e he
    simp at he

/-- An actual elementary collapse for any unprocessed nonedge of phase II.
The entire invariant, including preservation of other candidate upper faces,
is maintained by this construction. -/
noncomputable def GraphPhaseTwoState.step
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (S : GraphPhaseTwoState n hn edges a)
    (e : Finset (Vertex n))
    (htarget : e ∈ graphPhaseTwoTargets n edges a)
    (hnew : e ∉ S.done) :
    GraphPhaseTwoState n hn edges a := by
  classical
  have he : e.card = 2 :=
    (Finset.mem_filter.mp htarget).2.1
  have ha : a ∉ e :=
    (Finset.mem_filter.mp htarget).2.2.1
  have hmissing : e ∉ edges :=
    (Finset.mem_filter.mp htarget).2.2.2
  -- Extract witnesses constructively from a proof in Prop: this definition
  -- returns data, so `rcases` on an existential cannot be used here.
  let u : Vertex n := Classical.choose (Finset.card_eq_two.mp he)
  let v : Vertex n :=
    Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp he))
  have huv : u ≠ v :=
    (Classical.choose_spec
      (Classical.choose_spec (Finset.card_eq_two.mp he))).1
  have heq : e = ({u, v} : Finset (Vertex n)) :=
    (Classical.choose_spec
      (Classical.choose_spec (Finset.card_eq_two.mp he))).2
  have htargetPair : ({u, v} : Finset (Vertex n)) ∈
      graphPhaseTwoTargets n edges a := by
    simpa [heq] using htarget
  have hnewPair : ({u, v} : Finset (Vertex n)) ∉ S.done := by
    simpa [heq] using hnew
  have haPair : a ∉ ({u, v} : Finset (Vertex n)) := by
    simpa [heq] using ha
  have hPairCard : ({u, v} : Finset (Vertex n)).card = 2 := by
    simpa [heq] using he
  have hau : a ≠ u := by
    intro h
    apply ha
    rw [heq, h]
    exact Finset.mem_insert_self u ({v} : Finset (Vertex n))
  have hav : a ≠ v := by
    intro h
    apply ha
    rw [heq, h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have hUpper : S.K.IsFace
      (graphPhaseTwoUpper n a ({u, v} : Finset (Vertex n)) : Set (Vertex n)) :=
    S.active _ htargetPair hnewPair
  let q : RemovablePair n S.K :=
    phaseTwo_removable_from_phaseOne n hn edges a u v
      hau hav huv S.K S.chain S.rootGone hUpper
  refine {
    K := q.after
    done := insert e S.done
    chain := S.chain.snoc q
    rootGone := ?_
    active := ?_
    gone := ?_
  }
  · intro x hax hs
    exact (S.rootGone x hax) (q.after_face_subset _ hs)
  · intro f hfTarget hfNotDone
    have hfNotOld : f ∉ S.done := by
      intro hfOld
      exact hfNotDone (Finset.mem_insert_of_mem hfOld)
    have hfNotPair : f ≠ ({u, v} : Finset (Vertex n)) := by
      intro hEq
      exact hfNotDone (Finset.mem_insert.mpr (Or.inl (hEq.trans heq.symm)))
    have hfCard : f.card = 2 :=
      (Finset.mem_filter.mp hfTarget).2.1
    have hfA : a ∉ f :=
      (Finset.mem_filter.mp hfTarget).2.2.1
    have hfFace := S.active f hfTarget hfNotOld
    have hfNe : graphPhaseTwoUpper n a f ≠ q.upper := by
      change graphPhaseTwoUpper n a f ≠
        graphPhaseTwoUpper n a ({u, v} : Finset (Vertex n))
      exact graphPhaseTwo_upper_injective n a f _ hfA haPair hfNotPair
    have hfEqCard : (graphPhaseTwoUpper n a f).card = q.upper.card := by
      change (graphPhaseTwoUpper n a f).card =
        (graphPhaseTwoUpper n a ({u, v} : Finset (Vertex n))).card
      rw [graphPhaseTwo_upper_card_exact n hn a f hfCard hfA,
        graphPhaseTwo_upper_card_exact n hn a
          ({u, v} : Finset (Vertex n)) hPairCard haPair]
    exact q.after_preserve_top _ hfFace hfEqCard hfNe
  · intro f hfDone
    rcases Finset.mem_insert.mp hfDone with hEq | hOld
    · subst f
      rw [heq]
      exact q.after_not_upper
    · intro hs
      exact (S.gone f hOld) (q.after_face_subset _ hs)

/-- Starting from *any* certified phase-II state with no processed nonedges,
all remaining nonedges can be removed in a finite sequence, without a
separately supplied ordering or freeness hypotheses. -/
theorem GraphPhaseTwoState.runAll
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (S0 : GraphPhaseTwoState n hn edges a)
    (h0 : S0.done = ∅) :
    ∃ S : GraphPhaseTwoState n hn edges a,
      S.done = graphPhaseTwoTargets n edges a := by
  classical
  let targets := graphPhaseTwoTargets n edges a
  have aux : ∀ D : Finset (Finset (Vertex n)),
      D ⊆ targets →
      ∃ S : GraphPhaseTwoState n hn edges a, S.done = D := by
    intro D
    induction D using Finset.induction with
    | empty =>
        intro _
        exact ⟨S0, h0⟩
    | @insert e D hnew ih =>
        intro hsubset
        have hDsub : D ⊆ targets :=
          (Finset.subset_insert e D).trans hsubset
        obtain ⟨S, hS⟩ := ih hDsub
        have heTarget : e ∈ targets := hsubset (Finset.mem_insert_self e D)
        have heNew : e ∉ S.done := by
          rw [hS]
          exact hnew
        refine ⟨S.step e heTarget heNew, ?_⟩
        -- Unfold the step before projecting its `done` field.
        dsimp only [GraphPhaseTwoState.step]
        exact congrArg (fun done => insert e done) hS
  exact aux targets (Finset.Subset.refl targets)

/-- The result of a completed phase-II schedule contains no unprocessed
missing-edge upper facets. -/
theorem GraphPhaseTwoState.runAll_upper_absent
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (S0 : GraphPhaseTwoState n hn edges a)
    (h0 : S0.done = ∅) :
    ∃ S : GraphPhaseTwoState n hn edges a,
      S.done = graphPhaseTwoTargets n edges a ∧
      ∀ e, e ∈ graphPhaseTwoTargets n edges a →
        ¬ S.K.IsFace (graphPhaseTwoUpper n a e : Set (Vertex n)) := by
  obtain ⟨S, hS⟩ := S0.runAll h0
  refine ⟨S, hS, ?_⟩
  intro e he
  apply S.gone e
  rw [hS]
  exact he

end StageC
end MobiusTopology
