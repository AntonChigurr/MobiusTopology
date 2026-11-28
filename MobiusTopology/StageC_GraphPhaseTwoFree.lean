import MobiusTopology.StageC_GraphDualComplex
import Mathlib.Tactic

/-!
# C5 — phase II of the graph-dual collapse (substantive free-pair lemma)

This is a genuinely nontrivial conditional theorem.  It classifies *all*
cofaces of each phase-II lower face in the graph Alexander dual, and then
constructs an actual `RemovablePair` in any subcomplex in which the competing
cofaces are already absent.

This file does NOT assert that the preceding phase-I sequence exists or has
been executed, nor that the entire graph collapse has been completed.

No `sorry`, `admit`, or additional axioms.  UNVERIFIED in the user's Lean setup.
-/

namespace MobiusTopology
namespace StageC

/-- A phase-II lower face has at most three possible strict cofaces
in the full graph dual: extending it by the root or by one of the two
vertices of the missing edge.  The latter cofaces are precisely the ones
that must be absent after phase I. -/
theorem graphPhaseTwo_coface_classification
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n)))
    (a : Vertex n) (e : Finset (Vertex n))
    (he : e.card = 2) (ha : a ∉ e)
    (s : Finset (Vertex n))
    (hs : graphDualFace n edges s)
    (hsub : graphPhaseTwoLower n a e ⊆ s) :
    s = graphPhaseTwoLower n a e ∨
      ∃ v ∈ insert a e,
        s = insert v (graphPhaseTwoLower n a e) := by
  classical
  let L : Finset (Vertex n) := graphPhaseTwoLower n a e
  have hcomp : 2 ≤ (Finset.univ \ s).card := by
    rcases (graphDualFace_iff n edges s).mp hs with hthree | ⟨htwo, _⟩
    · omega
    · omega
  have hN : Fintype.card (Vertex n) = 2 * n := by
    simp [Vertex]
  have hsum : s.card + (Finset.univ \ s).card =
      Fintype.card (Vertex n) := by
    rw [Finset.card_univ_sdiff]
    have hsBound := Finset.card_le_univ s
    omega
  have hLcard : L.card = (2 * n - 4) + 1 := by
    exact graphPhaseTwoLower_card n hn a e he ha
  have hbound : s.card ≤ L.card + 1 := by
    omega
  by_cases hsame : s = L
  · exact Or.inl hsame
  · right
    have hex : ∃ v : Vertex n, v ∈ s ∧ v ∉ L := by
      by_contra hnexist
      have hback : s ⊆ L := by
        intro v hv
        by_contra hvL
        exact hnexist ⟨v, hv, hvL⟩
      exact hsame (Finset.Subset.antisymm hback hsub)
    rcases hex with ⟨v, hvS, hvNotL⟩
    have hvAllowed : v ∈ insert a e := by
      by_contra hvNo
      have hvin : v ∈ (Finset.univ \ insert a e : Finset (Vertex n)) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvNo⟩
      have hvL : v ∈ L := by
        change v ∈ graphPhaseTwoLower n a e
        rw [graphPhaseTwoLower_eq_univ_sdiff_insert]
        exact hvin
      exact hvNotL hvL
    have hinsert : insert v L ⊆ s := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hwv | hwL
      · rw [hwv]
        exact hvS
      · exact hsub hwL
    have hcardInsert : (insert v L).card = L.card + 1 :=
      Finset.card_insert_of_notMem hvNotL
    have hEq : insert v L = s :=
      Finset.eq_of_subset_of_card_le hinsert (by omega)
    exact ⟨v, hvAllowed, hEq.symm⟩

/-- Under the precise consequences of phase I, a phase-II pair really
is a free simplicial pair, packaged as the project's `RemovablePair`.
This theorem can be instantiated at each subsequent phase-II step.
In particular, it does NOT assume freeness as an input. -/
noncomputable def graphPhaseTwo_removable
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n)))
    (a : Vertex n) (e : Finset (Vertex n))
    (he : e.card = 2) (ha : a ∉ e)
    (K : CutComplex n)
    (hK : ∀ s : Finset (Vertex n),
      K.IsFace (s : Set (Vertex n)) → graphDualFace n edges s)
    (hupper : K.IsFace
      ((graphPhaseTwoUpper n a e) : Set (Vertex n)))
    (hcompeting : ∀ v ∈ e,
      ¬ K.IsFace
        ((insert v (graphPhaseTwoLower n a e)) : Set (Vertex n))) :
    RemovablePair n K := by
  classical
  let L : Finset (Vertex n) := graphPhaseTwoLower n a e
  have hLcard : L.card = (2 * n - 4) + 1 := by
    exact graphPhaseTwoLower_card n hn a e he ha
  have hLnonempty : L.Nonempty := Finset.card_pos.mp (by omega)
  refine {
    upper := graphPhaseTwoUpper n a e
    lower := L
    lower_nonempty := hLnonempty
    lower_subset_upper := graphPhaseTwo_lower_subset_upper n a e
    upper_face := hupper
    upper_card := graphPhaseTwo_upper_card n a e
    cofaces_only := ?_
  }
  intro s hs hsubset
  let S : Finset (Vertex n) := s.toFinset
  have hsS : K.IsFace (S : Set (Vertex n)) := by
    simpa [S] using hs
  have hsubS : L ⊆ S := by
    intro v hv
    have hvS : v ∈ s := hsubset hv
    simpa [S] using hvS
  have hgraph : graphDualFace n edges S := hK S hsS
  rcases graphPhaseTwo_coface_classification n hn edges a e he ha S
      hgraph hsubS with hsame | ⟨v, hv, hEq⟩
  · left
    calc
      s = (S : Set (Vertex n)) := by simp [S]
      _ = (L : Set (Vertex n)) :=
        congrArg (fun t : Finset (Vertex n) => (t : Set (Vertex n))) hsame
  · rcases Finset.mem_insert.mp hv with hva | hve
    · subst v
      right
      calc
        s = (S : Set (Vertex n)) := by simp [S]
        _ = (graphPhaseTwoUpper n a e : Set (Vertex n)) := by
          rw [hEq]
          rfl
    · have hbad : K.IsFace ((insert v L : Finset (Vertex n)) : Set (Vertex n)) := by
        rw [hEq] at hsS
        exact hsS
      exfalso
      exact (hcompeting v hve) (by simpa [L] using hbad)

end StageC
end MobiusTopology
