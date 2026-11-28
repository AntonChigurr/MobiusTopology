import MobiusTopology.StageC_DualCollapse_Part2
import Mathlib.Tactic

/-!
# C5 / Graph collapse, part 3: chain transport and the two graph phases

This file provides reusable infrastructure for the uniform graph-dual
collapse.  It DOES NOT YET prove that the Möbius-specific candidate pairs
form a free-pair sequence, or produce a geometric `HomotopyEquiv`.

The intended next obligation is to construct a `PairCollapseChain` for the
explicit graph / Möbius sequence.  All stated results are supplied with proof terms.
Compilation in the user's project is not yet verified.
-/

namespace MobiusTopology
namespace StageC

/-! ## 1. Transport an arbitrary finite free-pair chain through Alexander duality -/

/-- A sequence of valid elementary deletions.  In particular, the intermediate
    complex after each step is *the* complex `p.after`, not an arbitrarily
    postulated complex. -/
inductive PairCollapseChain (n : ℕ) : CutComplex n → CutComplex n → Prop where
  | refl (K : CutComplex n) : PairCollapseChain n K K
  | cons {K L : CutComplex n} (p : RemovablePair n K)
      (rest : PairCollapseChain n p.after L) :
      PairCollapseChain n K L

/-- A sequence of combinatorial elementary expansions of face predicates. -/
inductive FaceExpansionChain (n : ℕ) :
    (Finset (Vertex n) → Prop) → (Finset (Vertex n) → Prop) → Prop where
  | refl (P : Finset (Vertex n) → Prop) : FaceExpansionChain n P P
  | cons (step : DualExpansionData n)
      {Q : Finset (Vertex n) → Prop}
      (rest : FaceExpansionChain n step.expandedFaces Q) :
      FaceExpansionChain n step.oldFaces Q

/-- Every elementary free-pair collapse, and hence every finite chain of
    them, becomes a finite chain of elementary expansions under complementation.
    This is an actual induction on a certificate, not a counting argument. -/
theorem PairCollapseChain.toDualExpansion
    {n : ℕ} {K L : CutComplex n} (h : PairCollapseChain n K L) :
    FaceExpansionChain n (dualFace n K) (dualFace n L) := by
  induction h with
  | refl K =>
      exact FaceExpansionChain.refl (dualFace n K)
  | cons p rest ih =>
      exact FaceExpansionChain.cons p.toDualExpansion ih

/-- An expansion chain cannot remove an old face. -/
theorem FaceExpansionChain.mono
    {n : ℕ} {P Q : Finset (Vertex n) → Prop}
    (h : FaceExpansionChain n P Q) (s : Finset (Vertex n)) :
    P s → Q s := by
  induction h with
  | refl P =>
      intro hs
      exact hs
  | cons step rest ih =>
      intro hs
      apply ih
      exact (step.new_iff s).2 (Or.inl hs)

/-- In particular, the Alexander dual grows along a free-pair collapse chain. -/
theorem PairCollapseChain.dual_monotone
    {n : ℕ} {K L : CutComplex n}
    (h : PairCollapseChain n K L) (s : Finset (Vertex n)) :
    dualFace n K s → dualFace n L s := by
  exact h.toDualExpansion.mono s

/-! ## 2. A graph and its Alexander-dual face predicate -/

/-- Graphs are represented by a family of *two-element* vertex sets.
    The cardinality side condition belongs to the graph data, not to a
    purported edge membership lemma. -/
def graphFace (n : ℕ)
    (edges : Finset (Finset (Vertex n)))
    (s : Finset (Vertex n)) : Prop :=
  s.card ≤ 1 ∨ (s.card = 2 ∧ s ∈ edges)

/-- Alexander-dual face predicate of a graph, expressed using finite sets. -/
def graphDualFace (n : ℕ)
    (edges : Finset (Finset (Vertex n)))
    (s : Finset (Vertex n)) : Prop :=
  ¬ graphFace n edges (Finset.univ \ s)

/-- Exact combinatorial description of the graph dual. -/
theorem graphDualFace_iff
    (n : ℕ) (edges : Finset (Finset (Vertex n)))
    (s : Finset (Vertex n)) :
    graphDualFace n edges s ↔
      3 ≤ (Finset.univ \ s).card ∨
      ((Finset.univ \ s).card = 2 ∧
        (Finset.univ \ s) ∉ edges) := by
  unfold graphDualFace graphFace
  constructor
  · intro h
    by_cases hthree : 3 ≤ (Finset.univ \ s).card
    · exact Or.inl hthree
    · right
      have htwo : (Finset.univ \ s).card = 2 := by
        by_contra hnot
        have hone : (Finset.univ \ s).card ≤ 1 := by omega
        exact h (Or.inl hone)
      refine ⟨htwo, ?_⟩
      intro hedge
      exact h (Or.inr ⟨htwo, hedge⟩)
  · rintro (hthree | ⟨htwo, hnot⟩) h
    · rcases h with hone | ⟨htwo, _⟩
      · omega
      · omega
    · rcases h with hone | ⟨_, hedge⟩
      · omega
      · exact hnot hedge

/-- Every face whose complement has at least three vertices belongs to the
    dual of any graph. -/
theorem graphDualFace_of_complement_card_ge_three
    (n : ℕ) (edges : Finset (Finset (Vertex n)))
    (s : Finset (Vertex n))
    (h : 3 ≤ (Finset.univ \ s).card) :
    graphDualFace n edges s := by
  exact (graphDualFace_iff n edges s).2 (Or.inl h)

/-- Maximal candidates in the graph dual correspond to missing edges. -/
theorem graphDualFace_complement_pair_iff
    (n : ℕ) (edges : Finset (Finset (Vertex n)))
    (a b : Vertex n) (hab : a ≠ b) :
    graphDualFace n edges (Finset.univ \ ({a, b} : Finset (Vertex n))) ↔
      ({a, b} : Finset (Vertex n)) ∉ edges := by
  unfold graphDualFace graphFace
  rw [dualComplement_involutive]
  have hc : ({a, b} : Finset (Vertex n)).card = 2 := Finset.card_pair hab
  rw [hc]
  simp

/-! ## 3. Explicit candidates for the two universal graph-dual phases -/

/-- The vertex set without the chosen root. -/
def graphOutsideRoot (n : ℕ) (a : Vertex n) : Finset (Vertex n) :=
  Finset.univ.erase a

/-- Phase I, upper face: `W \ {u}` for a non-neighbour `u` of the root. -/
def graphPhaseOneUpper (n : ℕ) (a u : Vertex n) : Finset (Vertex n) :=
  (graphOutsideRoot n a).erase u

/-- Phase I, lower face: `W \ {u,p(u)}` for its tree parent `p(u)`. -/
def graphPhaseOneLower
    (n : ℕ) (a u parent : Vertex n) : Finset (Vertex n) :=
  (graphPhaseOneUpper n a u).erase parent

/-- Phase II, lower face: `W \ e` for a missing edge `e` within `W`. -/
def graphPhaseTwoLower
    (n : ℕ) (a : Vertex n) (e : Finset (Vertex n)) :
    Finset (Vertex n) :=
  graphOutsideRoot n a \ e

/-- Phase II, upper face: `{a} ∪ (W \ e)`. -/
def graphPhaseTwoUpper
    (n : ℕ) (a : Vertex n) (e : Finset (Vertex n)) :
    Finset (Vertex n) :=
  insert a (graphPhaseTwoLower n a e)

/-- The phase-I lower face is contained in its upper face. -/
theorem graphPhaseOne_lower_subset_upper
    (n : ℕ) (a u parent : Vertex n) :
    graphPhaseOneLower n a u parent ⊆ graphPhaseOneUpper n a u := by
  intro v hv
  exact (Finset.mem_erase.mp hv).2

/-- Phase I really is codimension one as soon as the parent is in the
    candidate upper face. -/
theorem graphPhaseOne_upper_card
    (n : ℕ) (a u parent : Vertex n)
    (hp : parent ∈ graphPhaseOneUpper n a u) :
    (graphPhaseOneUpper n a u).card =
      (graphPhaseOneLower n a u parent).card + 1 := by
  exact (Finset.card_erase_add_one hp).symm

/-- The phase-II lower face is contained in its upper face. -/
theorem graphPhaseTwo_lower_subset_upper
    (n : ℕ) (a : Vertex n) (e : Finset (Vertex n)) :
    graphPhaseTwoLower n a e ⊆ graphPhaseTwoUpper n a e := by
  intro v hv
  exact Finset.mem_insert.mpr (Or.inr hv)

/-- The apex does not belong to a face contained in `W`. -/
theorem graphPhaseTwo_apex_not_mem_lower
    (n : ℕ) (a : Vertex n) (e : Finset (Vertex n)) :
    a ∉ graphPhaseTwoLower n a e := by
  simp [graphPhaseTwoLower, graphOutsideRoot]

/-- Phase II has exactly the required codimension-one difference. -/
theorem graphPhaseTwo_upper_card
    (n : ℕ) (a : Vertex n) (e : Finset (Vertex n)) :
    (graphPhaseTwoUpper n a e).card =
      (graphPhaseTwoLower n a e).card + 1 := by
  unfold graphPhaseTwoUpper
  exact Finset.card_insert_of_notMem (graphPhaseTwo_apex_not_mem_lower n a e)

/-- The complement of the phase-I upper face is precisely `{a,u}`.
    It is therefore a graph-dual top face exactly when `{a,u}` is a nonedge. -/
theorem graphPhaseOne_complement
    (n : ℕ) (a u : Vertex n) :
    Finset.univ \ graphPhaseOneUpper n a u =
      ({a, u} : Finset (Vertex n)) := by
  ext v
  simp only [graphPhaseOneUpper, graphOutsideRoot,
    Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
    Finset.mem_insert, Finset.mem_singleton, true_and]
  tauto

/-- A non-neighbour of the root supplies a genuine phase-I upper face. -/
theorem graphPhaseOne_upper_is_dual_face
    (n : ℕ) (edges : Finset (Finset (Vertex n)))
    (a u : Vertex n) (hau : a ≠ u)
    (hnot : ({a, u} : Finset (Vertex n)) ∉ edges) :
    graphDualFace n edges (graphPhaseOneUpper n a u) := by
  have hpair : graphDualFace n edges
      (Finset.univ \ ({a, u} : Finset (Vertex n))) :=
    (graphDualFace_complement_pair_iff n edges a u hau).2 hnot
  have hupper : graphPhaseOneUpper n a u =
      Finset.univ \ ({a, u} : Finset (Vertex n)) := by
    calc
      graphPhaseOneUpper n a u =
          Finset.univ \ (Finset.univ \ graphPhaseOneUpper n a u) :=
        (dualComplement_involutive _).symm
      _ = Finset.univ \ ({a, u} : Finset (Vertex n)) := by
        rw [graphPhaseOne_complement n a u]
  rw [hupper]
  exact hpair


/-- The phase-II upper face has complement `e` provided the root is not
    in `e`.  Thus `e` represents exactly the missing graph edge. -/
theorem graphPhaseTwo_complement
    (n : ℕ) (a : Vertex n) (e : Finset (Vertex n))
    (ha : a ∉ e) :
    Finset.univ \ graphPhaseTwoUpper n a e = e := by
  ext v
  by_cases hva : v = a
  · subst v
    simp [graphPhaseTwoUpper, graphPhaseTwoLower,
      graphOutsideRoot, ha]
  · simp [graphPhaseTwoUpper, graphPhaseTwoLower,
      graphOutsideRoot, hva]

/-- Every nonedge inside the complement of the root defines a phase-II
    maximal dual face. -/
theorem graphPhaseTwo_upper_is_dual_face
    (n : ℕ) (edges : Finset (Finset (Vertex n)))
    (a : Vertex n) (e : Finset (Vertex n))
    (ha : a ∉ e) (hcard : e.card = 2) (hnot : e ∉ edges) :
    graphDualFace n edges (graphPhaseTwoUpper n a e) := by
  unfold graphDualFace graphFace
  rw [graphPhaseTwo_complement n a e ha]
  simp [hcard, hnot]

end StageC
end MobiusTopology
