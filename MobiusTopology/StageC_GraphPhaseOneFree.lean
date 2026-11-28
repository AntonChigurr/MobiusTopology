import MobiusTopology.StageC_GraphPhaseTwoFree
import Mathlib.Tactic

/-!
# Stage C5 — freeness in phase I (conditional but substantive)

For the root a, a non-neighbor u, and its tree parent p, the candidate
pair is (W \\ {u}, W \\ {u,p}), W = V \\ {a}.

This theorem proves freeness in a CURRENT subcomplex, assuming the parent
candidate W \\ {p} has already been removed. This is precisely the invariant
to establish by the root-to-leaves ordering in the next module.

Does NOT claim a completed collapse chain, or a homotopy equivalence.
Unverified with the user's pinned Mathlib. No `sorry` or new axioms.
-/

namespace MobiusTopology
namespace StageC

/-- The phase-I lower face equals the phase-II-type lower face associated
with the two-element set containing u and its parent. -/
theorem graphPhaseOne_lower_eq_phaseTwo_lower
    (n : ℕ) (a u p : Vertex n) :
    graphPhaseOneLower n a u p =
      graphPhaseTwoLower n a ({u, p} : Finset (Vertex n)) := by
  ext v
  simp [graphPhaseOneLower, graphPhaseOneUpper,
    graphPhaseTwoLower, graphOutsideRoot]; tauto

/-- The other possible phase-I upper face is its parent's upper face. -/
theorem graphPhaseOne_competing_upper
    (n : ℕ) (a u p : Vertex n)
    (hau : a ≠ u) (_hap : a ≠ p) (hup : u ≠ p) :
    insert u (graphPhaseOneLower n a u p) =
      graphPhaseOneUpper n a p := by
  classical
  ext v
  simp only [graphPhaseOneLower, graphPhaseOneUpper,
    graphOutsideRoot, Finset.mem_insert, Finset.mem_erase,
    Finset.mem_univ, and_true]
  by_cases h : v = u
  · subst v
    simp [Ne.symm hau, hup]
  · simp [h]

/-- In the full graph dual, the additional coface obtained by adding
back the root a does not exist when {u,p} is an actual graph edge. -/
theorem graphPhaseOne_root_coface_absent
    (n : ℕ) (edges : Finset (Finset (Vertex n)))
    (a u p : Vertex n) (hau : a ≠ u) (hap : a ≠ p)
    (hup : u ≠ p)
    (hedge : ({u, p} : Finset (Vertex n)) ∈ edges) :
    ¬ graphDualFace n edges
      (insert a (graphPhaseOneLower n a u p)) := by

  classical
  rw [graphPhaseOne_lower_eq_phaseTwo_lower]
  change ¬¬ graphFace n edges
    (Finset.univ \
      graphPhaseTwoUpper n a ({u, p} : Finset (Vertex n)))
  have ha : a ∉ ({u, p} : Finset (Vertex n)) := by
    simp [hau, hap]
  have hc : Finset.univ \
      graphPhaseTwoUpper n a ({u, p} : Finset (Vertex n)) =
        ({u, p} : Finset (Vertex n)) :=
    graphPhaseTwo_complement n a
      ({u, p} : Finset (Vertex n)) ha
  rw [hc]
  unfold graphFace
  have hcard : ({u, p} : Finset (Vertex n)).card = 2 :=
    Finset.card_pair hup
  exact not_not.mpr (Or.inr ⟨hcard, hedge⟩)


/-- A bona fide phase-I free pair. The invariant that the parent's upper
face has already disappeared is supplied as `hparentGone`, not assumed
for the whole graph or for an arbitrary unscheduled order. -/
noncomputable def graphPhaseOne_removable
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n)))
    (a u p : Vertex n)
    (hau : a ≠ u) (hap : a ≠ p) (hup : u ≠ p)
    (hedge : ({u, p} : Finset (Vertex n)) ∈ edges)
    (K : CutComplex n)
    (hK : ∀ s : Finset (Vertex n),
      K.IsFace (s : Set (Vertex n)) → graphDualFace n edges s)
    (hupper : K.IsFace
      (graphPhaseOneUpper n a u : Set (Vertex n)))
    (hparentGone :
      ¬ K.IsFace (graphPhaseOneUpper n a p : Set (Vertex n))) :
    RemovablePair n K := by
  classical
  let L : Finset (Vertex n) := graphPhaseOneLower n a u p
  let e : Finset (Vertex n) := {u, p}
  have he : e.card = 2 := Finset.card_pair hup
  have ha : a ∉ e := by simp [e, hau, hap]
  have hLe : L = graphPhaseTwoLower n a e := by
    exact graphPhaseOne_lower_eq_phaseTwo_lower n a u p
  have hLcard : L.card = (2 * n - 4) + 1 := by
    rw [hLe]
    exact graphPhaseTwoLower_card n hn a e he ha
  have hLnonempty : L.Nonempty := Finset.card_pos.mp (by omega)
  have hpInU : p ∈ graphPhaseOneUpper n a u := by
    simp [graphPhaseOneUpper, graphOutsideRoot, Ne.symm hup, Ne.symm hap]
  have hUeq : insert p L = graphPhaseOneUpper n a u := by
    change insert p ((graphPhaseOneUpper n a u).erase p) = _
    exact Finset.insert_erase hpInU
  have hOtherEq : insert u L = graphPhaseOneUpper n a p :=
    graphPhaseOne_competing_upper n a u p hau hap hup
  have hRootNot : ¬ graphDualFace n edges (insert a L) := by
    change ¬ graphDualFace n edges
      (insert a (graphPhaseOneLower n a u p))
    exact graphPhaseOne_root_coface_absent n edges a u p
      hau hap hup hedge
  refine {
    upper := graphPhaseOneUpper n a u
    lower := L
    lower_nonempty := hLnonempty
    lower_subset_upper := graphPhaseOne_lower_subset_upper n a u p
    upper_face := hupper
    upper_card := graphPhaseOne_upper_card n a u p hpInU
    cofaces_only := ?_
  }
  intro s hs hsubset
  let S : Finset (Vertex n) := s.toFinset
  have hsS : K.IsFace (S : Set (Vertex n)) := by
    simpa [S] using hs
  have hsubS : graphPhaseTwoLower n a e ⊆ S := by
    rw [← hLe]
    intro v hv
    have hvs : v ∈ s := hsubset hv
    simpa [S] using hvs
  have hgraph : graphDualFace n edges S := hK S hsS
  rcases graphPhaseTwo_coface_classification n hn edges a e he ha S
      hgraph hsubS with hsame | ⟨v, hv, hEq⟩
  · left
    rw [← hLe] at hsame
    calc
      s = (S : Set (Vertex n)) := by simp [S]
      _ = (L : Set (Vertex n)) :=
        congrArg (fun t : Finset (Vertex n) => (t : Set (Vertex n))) hsame
  · have hv' : v = a ∨ v = u ∨ v = p := by
      simpa [e] using hv
    rw [← hLe] at hEq
    rcases hv' with hva | hvu | hvp
    · subst v
      have hb : K.IsFace ((insert a L : Finset (Vertex n)) : Set (Vertex n)) := by
        rw [hEq] at hsS
        exact hsS
      exact False.elim (hRootNot (hK _ hb))
    · subst v
      have hb : K.IsFace (graphPhaseOneUpper n a p : Set (Vertex n)) := by
        rw [hEq] at hsS
        simpa only [hOtherEq] using hsS
      exact False.elim (hparentGone hb)
    · subst v
      right
      calc
        s = (S : Set (Vertex n)) := by simp [S]
        _ = (graphPhaseOneUpper n a u : Set (Vertex n)) := by
          rw [hEq, hUeq]

end StageC
end MobiusTopology
