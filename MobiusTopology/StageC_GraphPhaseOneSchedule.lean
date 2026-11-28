import MobiusTopology.StageC_GraphPhaseOneFree
import MobiusTopology.StageC_GraphCollapse
import Mathlib.Tactic

/-!
# C5 — phase-I schedule invariant

This module constructs an actual chain of elementary collapses incrementally.
The state records which phase-I upper faces have already been removed,
and proves that all other root-nonedge upper faces are still present.

The `step` operation does NOT assume freeness or the existence of the
current upper face; it derives both from the maintained invariant and the
parent-order condition. The remaining theorem needed for Mobius is that an
explicit rooted-tree order satisfies these conditions at every step.

No proof placeholders or added axioms. Compilation requires the user's
pinned Lean/mathlib project.
-/

namespace MobiusTopology
namespace StageC

/-- A collapse chain cannot create a new face on the collapsing side. -/
theorem PairCollapseChain.face_subset
    {n : ℕ} {K L : CutComplex n}
    (h : PairCollapseChain n K L) :
    ∀ s : Set (Vertex n), L.IsFace s → K.IsFace s := by
  induction h with
  | refl K =>
      intro s hs
      exact hs
  | cons p rest ih =>
      intro s hs
      exact ((p.after_face_iff s).mp (ih s hs)).1

/-- Append a certified elementary collapse to an already certified chain. -/
theorem PairCollapseChain.snoc
    {n : ℕ} {K L : CutComplex n}
    (h : PairCollapseChain n K L) (p : RemovablePair n L) :
    PairCollapseChain n K p.after := by
  induction h with
  | refl K =>
      exact PairCollapseChain.cons p (PairCollapseChain.refl p.after)
  | cons q rest ih =>
      exact PairCollapseChain.cons q (ih p)

/-- The deleted upper face is absent after the elementary collapse. -/
theorem RemovablePair.after_not_upper
    {n : ℕ} {K : CutComplex n} (p : RemovablePair n K) :
    ¬ p.after.IsFace (p.upper : Set (Vertex n)) := by
  intro hs
  exact ((p.after_face_iff _).mp hs).2.1 rfl

/-- Every surviving face of `p.after` was a face of the original complex. -/
theorem RemovablePair.after_face_subset
    {n : ℕ} {K : CutComplex n} (p : RemovablePair n K)
    (s : Set (Vertex n)) :
    p.after.IsFace s → K.IsFace s := by
  intro hs
  exact ((p.after_face_iff s).mp hs).1

/-- A face with the same cardinality as the removed upper face survives
    unless it is exactly that upper face. The removed lower face is one
    dimension smaller, so it cannot be the given face. -/
theorem RemovablePair.after_preserve_top
    {n : ℕ} {K : CutComplex n} (p : RemovablePair n K)
    (s : Finset (Vertex n))
    (hs : K.IsFace (s : Set (Vertex n)))
    (hcard : s.card = p.upper.card)
    (hne : s ≠ p.upper) :
    p.after.IsFace (s : Set (Vertex n)) := by
  apply (p.after_face_iff _).mpr
  refine ⟨hs, ?_, ?_⟩
  · intro heq
    apply hne
    exact_mod_cast heq
  · intro heq
    have hcards : s.card = p.lower.card := by
      have hfin : s = p.lower := by exact_mod_cast heq
      exact congrArg Finset.card hfin
    have hstep := p.upper_card
    omega

/-- Different non-root vertices define different phase-I upper faces. -/
theorem graphPhaseOne_upper_ne
    (n : ℕ) (a u v : Vertex n)
    (hau : a ≠ u) (huv : u ≠ v) :
    graphPhaseOneUpper n a u ≠ graphPhaseOneUpper n a v := by
  intro heq
  have huin : u ∈ graphPhaseOneUpper n a v := by
    simp [graphPhaseOneUpper, graphOutsideRoot, hau.symm, huv]
  have huout : u ∉ graphPhaseOneUpper n a u := by
    simp [graphPhaseOneUpper]
  rw [← heq] at huin
  exact huout huin

/-- Every phase-I upper face has N-2 vertices, independent of `u`. -/
theorem graphPhaseOne_upper_card_exact
    (n : ℕ) (a u : Vertex n) (hau : a ≠ u) :
    (graphPhaseOneUpper n a u).card = 2 * n - 2 := by
  have ha : a ∈ (Finset.univ : Finset (Vertex n)) :=
    Finset.mem_univ _
  have hu : u ∈ (Finset.univ.erase a : Finset (Vertex n)) := by
    simp [hau.symm]
  have hc1 := Finset.card_erase_add_one ha
  have hc2 := Finset.card_erase_add_one hu
  have hN : (Finset.univ : Finset (Vertex n)).card = 2 * n := by
    simp [Vertex]
  change ((Finset.univ.erase a : Finset (Vertex n)).erase u).card =
      2 * n - 2
  omega

/-- An upper candidate based at a genuine root edge is not a face of
    the graph Alexander dual. -/
theorem graphPhaseOne_root_edge_absent
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n)))
    (a u : Vertex n) (hau : a ≠ u)
    (hedge : ({a, u} : Finset (Vertex n)) ∈ edges) :
    ¬ (graphDualCutComplex n hn edges).IsFace
      (graphPhaseOneUpper n a u : Set (Vertex n)) := by
  intro hs
  have hd : graphDualFace n edges (graphPhaseOneUpper n a u) :=
    (graphDualCutComplex_face_iff n hn edges _).mp hs
  unfold graphDualFace graphFace at hd
  rw [graphPhaseOne_complement n a u] at hd
  have hcard : ({a, u} : Finset (Vertex n)).card = 2 :=
    Finset.card_pair hau
  exact hd (Or.inr ⟨hcard, hedge⟩)

/-- A certified prefix of phase I. The two invariants are proved when
    this structure is constructed, not postulated globally for an arbitrary
    intermediate complex. -/
structure GraphPhaseOneState
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n))) (a : Vertex n) where
  K : CutComplex n
  done : Finset (Vertex n)
  chain : PairCollapseChain n (graphDualCutComplex n hn edges) K
  active : ∀ u : Vertex n, a ≠ u → u ∉ done →
    ({a, u} : Finset (Vertex n)) ∉ edges →
    K.IsFace (graphPhaseOneUpper n a u : Set (Vertex n))
  gone : ∀ u : Vertex n, u ∈ done →
    ¬ K.IsFace (graphPhaseOneUpper n a u : Set (Vertex n))

/-- Empty prefix of the universal graph phase-I schedule. -/
noncomputable def GraphPhaseOneState.start
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n))) (a : Vertex n) :
    GraphPhaseOneState n hn edges a where
  K := graphDualCutComplex n hn edges
  done := ∅
  chain := PairCollapseChain.refl _
  active := by
    intro u hau _ hnot
    exact graphPhaseOne_upper_in_graphDual n hn edges a u hau hnot
  gone := by
    intro u h
    simp at h

/-- One genuine elementary collapse in the scheduled phase I.

The parent condition is the precise rooted-tree ordering condition:
its upper face is either missing from the graph at the outset because
`{a,p}` is an edge, or it has already been removed by an earlier step.

No `RemovablePair` or freeness hypothesis is passed to this function:
the pair is manufactured from the state invariant. -/
noncomputable def GraphPhaseOneState.step
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (S : GraphPhaseOneState n hn edges a)
    (u p : Vertex n)
    (hau : a ≠ u) (hap : a ≠ p) (hup : u ≠ p)
    (hnot : ({a, u} : Finset (Vertex n)) ∉ edges)
    (hedge : ({u, p} : Finset (Vertex n)) ∈ edges)
    (hnew : u ∉ S.done)
    (hparent : ({a, p} : Finset (Vertex n)) ∈ edges ∨ p ∈ S.done) :
    GraphPhaseOneState n hn edges a := by
  have hsubgraph : ∀ s : Finset (Vertex n),
      S.K.IsFace (s : Set (Vertex n)) → graphDualFace n edges s := by
    intro s hs
    apply (graphDualCutComplex_face_iff n hn edges s).mp
    exact S.chain.face_subset _ hs
  have hupper : S.K.IsFace
      (graphPhaseOneUpper n a u : Set (Vertex n)) :=
    S.active u hau hnew hnot
  have hparentGone : ¬ S.K.IsFace
      (graphPhaseOneUpper n a p : Set (Vertex n)) := by
    rcases hparent with hroot | hpdone
    · intro hs
      have horig := S.chain.face_subset _ hs
      exact (graphPhaseOne_root_edge_absent n hn edges a p hap hroot) horig
    · exact S.gone p hpdone
  let q : RemovablePair n S.K :=
    graphPhaseOne_removable n hn edges a u p
      hau hap hup hedge S.K hsubgraph hupper hparentGone
  refine {
    K := q.after
    done := insert u S.done
    chain := S.chain.snoc q
    active := ?_
    gone := ?_
  }
  · intro v hav hvnot hvnonedge
    have hvnotdone : v ∉ S.done := by
      intro hv
      apply hvnot
      exact Finset.mem_insert_of_mem hv
    have hvne : v ≠ u := by
      intro hEq
      apply hvnot
      rw [hEq]
      exact Finset.mem_insert.mpr (Or.inl rfl)
    have hvface : S.K.IsFace
        (graphPhaseOneUpper n a v : Set (Vertex n)) :=
      S.active v hav hvnotdone hvnonedge
    have hvUpper : graphPhaseOneUpper n a v ≠ q.upper := by
      change graphPhaseOneUpper n a v ≠ graphPhaseOneUpper n a u
      exact graphPhaseOne_upper_ne n a v u hav hvne
    have hvCard : (graphPhaseOneUpper n a v).card = q.upper.card := by
      change (graphPhaseOneUpper n a v).card =
        (graphPhaseOneUpper n a u).card
      rw [graphPhaseOne_upper_card_exact n a v hav,
          graphPhaseOne_upper_card_exact n a u hau]
    exact q.after_preserve_top _ hvface hvCard hvUpper
  · intro v hv
    rcases Finset.mem_insert.mp hv with hEq | hdone
    · subst v
      change ¬ q.after.IsFace (q.upper : Set (Vertex n))
      exact q.after_not_upper
    · intro hs
      have hsOld : S.K.IsFace
          (graphPhaseOneUpper n a v : Set (Vertex n)) :=
        q.after_face_subset _ hs
      exact (S.gone v hdone) hsOld


/-- An unconditional first step, when the parent is adjacent to the root.
    Its result already contains the certified `PairCollapseChain`. -/
noncomputable def graphPhaseOne_first_step
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n)))
    (a u p : Vertex n)
    (hau : a ≠ u) (hap : a ≠ p) (hup : u ≠ p)
    (hnot : ({a, u} : Finset (Vertex n)) ∉ edges)
    (hedge : ({u, p} : Finset (Vertex n)) ∈ edges)
    (hroot : ({a, p} : Finset (Vertex n)) ∈ edges) :
    GraphPhaseOneState n hn edges a :=
  (GraphPhaseOneState.start n hn edges a).step
    u p hau hap hup hnot hedge
    (by simp [GraphPhaseOneState.start])
    (Or.inl hroot)

end StageC
end MobiusTopology
