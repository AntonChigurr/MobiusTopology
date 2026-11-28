import MobiusTopology.StageC_GraphNormalForm
import Mathlib.Tactic

/-!
# C5: the missing bridge from a graph face predicate to a `CutComplex`

Previous C5 modules define `graphFace` / `graphDualFace` as predicates on
`Finset (Vertex n)`, while the existing collapse certificate `RemovablePair`
requires a `CutComplex n` with faces represented as `Set (Vertex n)`.

Here we construct BOTH complexes as honest `CutComplex`s and prove that their
finite faces agree with the earlier predicates.  This is an essential interface
before constructing free pairs for the two graph phases.  This file does NOT
claim to construct the full collapse chain or the final HomotopyEquiv.

No `sorry`, new axioms, or opaque assumptions about a shelling order.
COMPILATION STATUS: UNVERIFIED in the user's pinned Lean environment.
-/

namespace MobiusTopology
namespace StageC

/-- The graph face predicate is downward closed: a face of size at most
one remains a face, and any two-element subset of an edge is that edge. -/
theorem graphFace_downward
    (n : ℕ) (edges : Finset (Finset (Vertex n)))
    (s t : Finset (Vertex n))
    (hts : t ⊆ s)
    (hs : graphFace n edges s) :
    graphFace n edges t := by
  rcases hs with hsSmall | ⟨hsTwo, hsEdge⟩
  · exact Or.inl ((Finset.card_le_card hts).trans hsSmall)
  · by_cases htSmall : t.card ≤ 1
    · exact Or.inl htSmall
    · have htTwo : t.card = 2 := by
        have hle := Finset.card_le_card hts
        omega
      have hEq : t = s :=
        Finset.eq_of_subset_of_card_le hts (by omega)
      exact Or.inr ⟨htTwo, by simpa [hEq] using hsEdge⟩

/-- Every finite simple graph determines a simplicial complex consisting
of the empty set, vertices, and its declared two-element edges.  Entries in
`edges` of sizes other than two are ignored by `graphFace`. -/
noncomputable def graphSimpleCutComplex
    (n : ℕ) (edges : Finset (Finset (Vertex n))) : CutComplex n := by
  classical
  refine {
    IsFace := fun s => graphFace n edges s.toFinset
    empty_face := ?_
    downward_closed := ?_
  }
  · simp [graphFace]
  · intro s t hts hs
    apply graphFace_downward n edges s.toFinset t.toFinset
    · intro v hv
      have hvt : v ∈ t := by
        simpa only [Set.mem_toFinset] using hv
      have hvs : v ∈ s := hts hvt
      simpa only [Set.mem_toFinset] using hvs
    · exact hs

/-- Finset faces of the genuine graph complex are exactly the previously
used `graphFace` predicate. -/
theorem graphSimpleCutComplex_face_iff
    (n : ℕ) (edges : Finset (Finset (Vertex n)))
    (s : Finset (Vertex n)) :
    (graphSimpleCutComplex n edges).IsFace (s : Set (Vertex n)) ↔
      graphFace n edges s := by
  classical
  simp [graphSimpleCutComplex]

/-- On at least eight vertices, the full vertex set is not a face of a
one-dimensional graph. This is what ensures that its Alexander dual contains
an empty face, as required by the project's `CutComplex` structure. -/
theorem graphSimpleCutComplex_not_full
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n))) :
    ¬ (graphSimpleCutComplex n edges).IsFace
        (Set.univ : Set (Vertex n)) := by
  intro hface
  have hgraph : graphFace n edges
      (Finset.univ : Finset (Vertex n)) :=
    (graphSimpleCutComplex_face_iff n edges Finset.univ).1
      (by simpa using hface)
  have hcard : (Finset.univ : Finset (Vertex n)).card = 2 * n := by
    simp [Vertex]
  rcases hgraph with hsmall | ⟨htwo, _⟩ <;> omega

/-- Alexander duality on FACE PREDICATES, not homology: the complement of a
set is a face of the dual exactly when it is not a face of `K`.
The full-set nonface assumption is necessary to retain the empty simplex. -/
noncomputable def alexDualCutComplex
    (n : ℕ) (K : CutComplex n)
    (hfull : ¬ K.IsFace (Set.univ : Set (Vertex n))) : CutComplex n where
  IsFace := fun s => ¬ K.IsFace sᶜ
  empty_face := by
    simpa using hfull
  downward_closed := by
    intro s t hts hs ht
    apply hs
    apply K.downward_closed tᶜ sᶜ
    · intro v hvNotS hvT
      exact hvNotS (hts hvT)
    · exact ht

/-- The `CutComplex` Alexander dual matches C5's `dualFace` on Finsets. -/
theorem alexDualCutComplex_face_iff
    (n : ℕ) (K : CutComplex n)
    (hfull : ¬ K.IsFace (Set.univ : Set (Vertex n)))
    (s : Finset (Vertex n)) :
    (alexDualCutComplex n K hfull).IsFace (s : Set (Vertex n)) ↔
      dualFace n K s := by
  change (¬ K.IsFace ((s : Set (Vertex n))ᶜ)) ↔
    (¬ K.IsFace ((Finset.univ \ s : Finset (Vertex n)) : Set (Vertex n)))
  have hset : ((s : Set (Vertex n))ᶜ) =
      ((Finset.univ \ s : Finset (Vertex n)) : Set (Vertex n)) := by
    ext v
    simp
  rw [hset]

/-- The graph dual can finally be used with `RemovablePair` and
`PairCollapseChain`. No abstract face-predicate coercions are needed later. -/
noncomputable def graphDualCutComplex
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n))) : CutComplex n :=
  alexDualCutComplex n (graphSimpleCutComplex n edges)
    (graphSimpleCutComplex_not_full n hn edges)

/-- The two independently constructed graph-dual notions coincide. -/
theorem graphDualCutComplex_face_iff
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n)))
    (s : Finset (Vertex n)) :
    (graphDualCutComplex n hn edges).IsFace (s : Set (Vertex n)) ↔
      graphDualFace n edges s := by
  change
    (alexDualCutComplex n (graphSimpleCutComplex n edges)
      (graphSimpleCutComplex_not_full n hn edges)).IsFace
      (s : Set (Vertex n)) ↔ graphDualFace n edges s
  exact (alexDualCutComplex_face_iff n (graphSimpleCutComplex n edges)
      (graphSimpleCutComplex_not_full n hn edges) s).trans
    (by
      change (¬ (graphSimpleCutComplex n edges).IsFace
        ((Finset.univ \ s : Finset (Vertex n)) : Set (Vertex n))) ↔
        (¬ graphFace n edges (Finset.univ \ s))
      exact (graphSimpleCutComplex_face_iff n edges
        (Finset.univ \ s)).not)

/-- The first-phase candidate upper face is now a face of an actual CutComplex. -/
theorem graphPhaseOne_upper_in_graphDual
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n)))
    (a u : Vertex n) (hau : a ≠ u)
    (hnot : ({a, u} : Finset (Vertex n)) ∉ edges) :
    (graphDualCutComplex n hn edges).IsFace
      ((graphPhaseOneUpper n a u) : Set (Vertex n)) := by
  apply (graphDualCutComplex_face_iff n hn edges _).2
  exact graphPhaseOne_upper_is_dual_face n edges a u hau hnot

/-- Likewise for the second-phase candidate. -/
theorem graphPhaseTwo_upper_in_graphDual
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n)))
    (a : Vertex n) (e : Finset (Vertex n))
    (ha : a ∉ e) (hc : e.card = 2) (hnot : e ∉ edges) :
    (graphDualCutComplex n hn edges).IsFace
      ((graphPhaseTwoUpper n a e) : Set (Vertex n)) := by
  apply (graphDualCutComplex_face_iff n hn edges _).2
  exact graphPhaseTwo_upper_is_dual_face n edges a e ha hc hnot

end StageC
end MobiusTopology
