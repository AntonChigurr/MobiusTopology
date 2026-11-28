import MobiusTopology.StageC_GraphCollapse
import MobiusTopology.StageC_ConeCellsToWedge
import Mathlib.Tactic

/-!
C5 / next verified-by-user build candidate.

This file constructs the ACTUAL conical core in the graph-dual normal form
and gives a proof-producing map from a family of critical facets to the C6
`ConeCellsNormalForm` structure.

It does NOT yet prove that the two graph phases are free-pair collapses, or that
the Mobius cut complex collapses to this normal form. Those are separate
obligations, not hidden assumptions or axioms.

Contains no proof placeholders or new axiom declarations. Build in the user's pinned Lean project.
-/

namespace MobiusTopology
namespace StageC

/-- The cone with apex `a` on the full `(d-1)`-skeleton of the remaining
vertices.  A face is contained in `insert a t` for some `t` of size at most d. -/
def skeletonConeCore (n d : ℕ) (a : Vertex n) : CutComplex n where
  IsFace := fun s =>
    ∃ t : Finset (Vertex n), t.card ≤ d ∧
      s ⊆ Set.insert a (t : Set (Vertex n))
  empty_face := by
    refine ⟨∅, by simp, ?_⟩
    exact Set.empty_subset _
  downward_closed := by
    intro s t hts hs
    rcases hs with ⟨u, hu, hsu⟩
    exact ⟨u, hu, hts.trans hsu⟩

/-- The explicitly constructed skeleton core is a cone. -/
theorem skeletonConeCore_isCone (n d : ℕ) (a : Vertex n) :
    IsConeAt n (skeletonConeCore n d a) a := by
  intro s hs
  change ∃ t : Finset (Vertex n), t.card ≤ d ∧
    s ⊆ Set.insert a (t : Set (Vertex n)) at hs
  rcases hs with ⟨t, ht, hsub⟩
  change ∃ t : Finset (Vertex n), t.card ≤ d ∧
    Set.insert a s ⊆ Set.insert a (t : Set (Vertex n))
  refine ⟨t, ht, ?_⟩
  intro v hv
  rcases (Set.mem_insert_iff.mp hv) with hva | hvs
  · exact Set.mem_insert_iff.mpr (Or.inl hva)
  · exact hsub hvs

/-- The core contains all proper faces of a `(d+1)`-vertex simplex
which avoids the apex. No shelling order is needed for this fact. -/
theorem skeletonConeCore_contains_proper_face
    (n d : ℕ) (a : Vertex n)
    (F s : Finset (Vertex n))
    (hcard : F.card = d + 1)
    (hsub : s ⊆ F) (hne : s ≠ F) :
    (skeletonConeCore n d a).IsFace (s : Set (Vertex n)) := by
  classical
  have hnot : ¬ F ⊆ s := by
    intro hFsub
    exact hne (Finset.Subset.antisymm hsub hFsub)
  have hex : ∃ v : Vertex n, v ∈ F ∧ v ∉ s := by
    by_contra hn
    apply hnot
    intro v hvF
    by_contra hvs
    exact hn ⟨v, hvF, hvs⟩
  rcases hex with ⟨v, hvF, hvnot⟩
  change ∃ t : Finset (Vertex n), t.card ≤ d ∧
    (s : Set (Vertex n)) ⊆ Set.insert a (t : Set (Vertex n))
  refine ⟨F.erase v, ?_, ?_⟩
  · have hc : (F.erase v).card + 1 = F.card :=
      Finset.card_erase_add_one hvF
    omega
  · intro x hx
    have hxF : x ∈ F := hsub hx
    have hxne : x ≠ v := by
      intro heq
      subst x
      exact hvnot hx
    have hmem : x ∈ F.erase v := Finset.mem_erase.mpr ⟨hxne, hxF⟩
    exact Set.mem_insert_iff.mpr (Or.inr hmem)

/-- A `(d+1)`-vertex face outside the apex cannot already belong to
this skeleton cone. -/
theorem skeletonConeCore_excludes_top_face
    (n d : ℕ) (a : Vertex n)
    (F : Finset (Vertex n))
    (hcard : F.card = d + 1)
    (ha : a ∉ F) :
    ¬ (skeletonConeCore n d a).IsFace (F : Set (Vertex n)) := by
  intro hface
  change ∃ t : Finset (Vertex n), t.card ≤ d ∧
    (F : Set (Vertex n)) ⊆ Set.insert a (t : Set (Vertex n)) at hface
  rcases hface with ⟨t, ht, hsub⟩
  have hFt : F ⊆ t := by
    intro v hvF
    have hv : v ∈ Set.insert a (t : Set (Vertex n)) := hsub hvF
    rcases (Set.mem_insert_iff.mp hv) with hva | hvt
    · exfalso
      apply ha
      simpa [hva] using hvF
    · exact hvt
  have hle : F.card ≤ t.card := Finset.card_le_card hFt
  omega

/-- All equally-sized faces avoiding `a` have full boundary in the
skeleton cone and therefore produce valid data for C6. The hypotheses
are real proof obligations, not axioms. -/
def skeletonConeNormalForm
    (n d : ℕ) (a : Vertex n)
    (critical : Finset (Finset (Vertex n)))
    (hcard : ∀ F, F ∈ critical → F.card = d + 1)
    (hapex : ∀ F, F ∈ critical → a ∉ F) :
    ConeCellsNormalForm n where
  core := skeletonConeCore n d a
  apex := a
  cone := skeletonConeCore_isCone n d a
  critical := critical
  dimension := d
  criticalCard := hcard
  boundaryInCore := by
    intro F hF s hsub hne
    exact skeletonConeCore_contains_proper_face n d a F s
      (hcard F hF) hsub hne
  criticalNotInCore := by
    intro F hF
    exact skeletonConeCore_excludes_top_face n d a F
      (hcard F hF) (hapex F hF)

/-- The critical facets suggested by the second graph phase are the
complements of non-tree graph edges not incident to `a`. -/
def graphCriticalFaces (n : ℕ) (a : Vertex n)
    (edges tree : Finset (Finset (Vertex n))) :
    Finset (Finset (Vertex n)) :=
  (edges \ tree).image (fun e => graphPhaseTwoLower n a e)

/-- No critical facet produced in this fashion contains the apex. -/
theorem graphCriticalFaces_apex_not_mem
    (n : ℕ) (a : Vertex n)
    (edges tree : Finset (Finset (Vertex n)))
    (F : Finset (Vertex n))
    (hF : F ∈ graphCriticalFaces n a edges tree) :
    a ∉ F := by
  classical
  rcases Finset.mem_image.mp hF with ⟨e, he, rfl⟩
  exact graphPhaseTwo_apex_not_mem_lower n a e


/-- A phase-II lower face is exactly the complement of the root and the
candidate edge. -/
theorem graphPhaseTwoLower_eq_univ_sdiff_insert
    (n : ℕ) (a : Vertex n) (e : Finset (Vertex n)) :
    graphPhaseTwoLower n a e = Finset.univ \ insert a e := by
  ext v
  simp [graphPhaseTwoLower, graphOutsideRoot]

/-- A two-element edge disjoint from the root produces a critical face
of the required dimension `2*n-4`. -/
theorem graphPhaseTwoLower_card
    (n : ℕ) (hn : 4 ≤ n) (a : Vertex n)
    (e : Finset (Vertex n))
    (he : e.card = 2) (ha : a ∉ e) :
    (graphPhaseTwoLower n a e).card = (2 * n - 4) + 1 := by
  classical
  have hthree : (insert a e).card = 3 := by
    rw [Finset.card_insert_of_notMem ha, he]
  have hN : Fintype.card (Vertex n) = 2 * n := by
    simp [Vertex]
  rw [graphPhaseTwoLower_eq_univ_sdiff_insert,
    Finset.card_univ_sdiff, hN, hthree]
  omega

/-- Concrete normal form predicted by the graph-dual algorithm. Unlike
an assumed normal-form axiom, this is a value with all C6 structure fields
proved. The remaining C5 task is to establish that the explicit collapses
actually reach its `.complex`. -/
def graphConeNormalForm
    (n : ℕ) (hn : 4 ≤ n) (a : Vertex n)
    (edges tree : Finset (Finset (Vertex n)))
    (hgood : ∀ e, e ∈ edges \ tree → e.card = 2 ∧ a ∉ e) :
    ConeCellsNormalForm n :=
  skeletonConeNormalForm n (2 * n - 4) a
    (graphCriticalFaces n a edges tree)
    (by
      intro F hF
      classical
      rcases Finset.mem_image.mp hF with ⟨e, he, rfl⟩
      exact graphPhaseTwoLower_card n hn a e
        (hgood e he).1 (hgood e he).2)
    (by
      intro F hF
      exact graphCriticalFaces_apex_not_mem n a edges tree F hF)

end StageC
end MobiusTopology
