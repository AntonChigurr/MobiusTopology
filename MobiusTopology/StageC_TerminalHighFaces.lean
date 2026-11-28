import MobiusTopology.StageC_TerminalConeNormalForm
import Mathlib.Tactic

/-!
# C5 — all excessive-dimensional faces are absent after the two phases

This closes the `hhigh` obligation of `terminal_face_iff_cone_cells`
for any endpoint of a certified two-phase graph-dual collapse.

It does NOT prove the low-skeleton preservation (`hlow`), preservation of
root-containing middle faces (`hroot`), or identification/counting of
critical faces. These remain separate obligations.

No sorry, admit, or new axioms. UNVERIFIED: compile in your Lean project.
-/

namespace MobiusTopology
namespace StageC

private theorem pair_of_card_two_with_mem
    {α : Type*} [DecidableEq α]
    (e : Finset α) (a : α)
    (hc : e.card = 2) (ha : a ∈ e) :
    ∃ u : α, a ≠ u ∧ e = ({a, u} : Finset α) := by
  rcases Finset.card_eq_two.mp hc with ⟨u, v, huv, heq⟩
  have ha' : a = u ∨ a = v := by
    simpa [heq] using ha
  rcases ha' with hu | hv
  · subst u
    exact ⟨v, huv, heq⟩
  · subst v
    refine ⟨u, huv.symm, ?_⟩
    simpa only [Finset.pair_comm] using heq

/-- Recover a Finset from its complement. -/
private theorem eq_of_univ_sdiff_eq
    {n : ℕ} (s t : Finset (Vertex n))
    (h : Finset.univ \ s = Finset.univ \ t) : s = t := by
  have h' := congrArg
    (fun x : Finset (Vertex n) => Finset.univ \ x) h
  simpa only [dualComplement_involutive] using h'

/-- The terminal complex has no faces larger than `2*n-3` vertices.
    This requires ONLY the already-proved complete-chain and absence
    conditions, not a presumed normal form. -/
theorem graphTerminal_no_high_faces
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n)))
    (a : Vertex n) (L : CutComplex n)
    (hchain : PairCollapseChain n
      (graphDualCutComplex n hn edges) L)
    (hroot : ∀ u : Vertex n, a ≠ u →
      ¬ L.IsFace (graphPhaseOneUpper n a u : Set (Vertex n)))
    (hphase : ∀ e : Finset (Vertex n),
      e ∈ graphPhaseTwoTargets n edges a →
      ¬ L.IsFace (graphPhaseTwoUpper n a e : Set (Vertex n)))
    (s : Finset (Vertex n))
    (hs : L.IsFace (s : Set (Vertex n))) :
    s.card ≤ (2*n-4)+1 := by
  classical
  have hOrig : graphDualFace n edges s :=
    (graphDualCutComplex_face_iff n hn edges s).mp
      (hchain.face_subset _ hs)
  have hcompMin : 2 ≤ (Finset.univ \ s).card := by
    rcases (graphDualFace_iff n edges s).mp hOrig with hbig | ⟨htwo, _⟩
    · omega
    · omega
  have hN : Fintype.card (Vertex n) = 2*n := by
    simp [Vertex]
  have hBound : s.card ≤ Fintype.card (Vertex n) :=
    Finset.card_le_univ s
  have hSum : s.card + (Finset.univ \ s).card = 2*n := by
    rw [Finset.card_univ_sdiff, hN]
    omega
  by_contra hlarge
  have hCompTwo : (Finset.univ \ s).card = 2 := by omega
  have hNotEdge : (Finset.univ \ s) ∉ edges := by
    rcases (graphDualFace_iff n edges s).mp hOrig with hbig | ⟨_, hnot⟩
    · omega
    · exact hnot
  let e : Finset (Vertex n) := Finset.univ \ s
  have he : e.card = 2 := hCompTwo
  have hnot : e ∉ edges := hNotEdge
  by_cases ha : a ∈ e
  · obtain ⟨u, hau, hpair⟩ := pair_of_card_two_with_mem e a he ha
    have hcompEq : Finset.univ \ graphPhaseOneUpper n a u =
        Finset.univ \ s := by
      calc
        Finset.univ \ graphPhaseOneUpper n a u =
            ({a, u} : Finset (Vertex n)) :=
          graphPhaseOne_complement n a u
        _ = Finset.univ \ s := hpair.symm
    have ht : graphPhaseOneUpper n a u = s :=
      eq_of_univ_sdiff_eq _ _ hcompEq
    have hsTop : L.IsFace (graphPhaseOneUpper n a u : Set (Vertex n)) := by
      simpa only [ht] using hs
    exact (hroot u hau) hsTop
  · have htarget : e ∈ graphPhaseTwoTargets n edges a := by
      simp [graphPhaseTwoTargets, he, ha, hnot]
    have hcompEq : Finset.univ \ graphPhaseTwoUpper n a e =
        Finset.univ \ s := by
      exact graphPhaseTwo_complement n a e ha
    have ht : graphPhaseTwoUpper n a e = s :=
      eq_of_univ_sdiff_eq _ _ hcompEq
    have hsTop : L.IsFace (graphPhaseTwoUpper n a e : Set (Vertex n)) := by
      simpa only [ht] using hs
    exact (hphase e htarget) hsTop

/-- The actual residual Möbius graph has a certified terminal complex
    satisfying the dimension bound needed by the cone normal form. -/
theorem mobiusResidual_exists_terminal_no_high
    (n : ℕ) (hn : 4 ≤ n) :
    ∃ L : CutComplex n,
      PairCollapseChain n
        (graphDualCutComplex n hn (mobiusResidualEdges n)) L ∧
      (∀ s : Finset (Vertex n),
        L.IsFace (s : Set (Vertex n)) → s.card ≤ (2*n-4)+1) := by
  obtain ⟨L, hchain, hroot, hphase⟩ :=
    mobiusResidual_full_two_phase_chain n hn
  refine ⟨L, hchain, ?_⟩
  intro s hs
  exact graphTerminal_no_high_faces n hn (mobiusResidualEdges n)
    (mobiusPlanRoot n hn) L hchain hroot hphase s hs

end StageC
end MobiusTopology
