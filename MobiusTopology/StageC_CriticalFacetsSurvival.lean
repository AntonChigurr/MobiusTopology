import MobiusTopology.StageC_CriticalTreeIdentification
import Mathlib.Tactic

/-!
# C5 — unconditional survival of the critical graph-dual facets

We track the actual lower facets erased by each certified `RemovablePair`:
* phase I removes precisely the lower facet indexed by each parent edge;
* phase II removes precisely the lower facet indexed by each root-free nonedge.

The result is a single terminal complex with (i) a certified collapse chain,
(ii) the exact edge-indexed facet predicate, and (iii) the exact *predicted*
cone normal form. No `hfacets` assumption is made. No `sorry`, `admit`, or new
axioms are used.

UNVERIFIED: this file requires compilation in the user's Lean/mathlib environment.
-/

namespace MobiusTopology
namespace StageC

/-- A root-free edge is recovered from the complement of its lower facet. -/
theorem graphPhaseTwoLower_recover_edge
    (n : ℕ) (a : Vertex n) (e : Finset (Vertex n))
    (ha : a ∉ e) :
    (Finset.univ \ graphPhaseTwoLower n a e).erase a = e := by
  classical
  rw [graphPhaseTwoLower_eq_univ_sdiff_insert,
      dualComplement_involutive]
  ext v
  by_cases hv : v = a
  · subst v
    simp [ha]
  · simp [hv]

/-- Different root-free edges have different lower facets. -/
theorem graphPhaseTwoLower_injective_root_free
    (n : ℕ) (a : Vertex n)
    (e f : Finset (Vertex n)) (he : a ∉ e) (hf : a ∉ f)
    (h : graphPhaseTwoLower n a e = graphPhaseTwoLower n a f) :
    e = f := by
  have h' := congrArg
    (fun F : Finset (Vertex n) => (Finset.univ \ F).erase a) h
  rw [graphPhaseTwoLower_recover_edge n a e he,
      graphPhaseTwoLower_recover_edge n a f hf] at h'
  exact h'

/-- All size-(2n-3) lower facets occur in the initial graph dual. -/
theorem graphPhaseTwoLower_initial_face
    (n : ℕ) (hn : 4 ≤ n)
    (edges : Finset (Finset (Vertex n)))
    (a : Vertex n) (e : Finset (Vertex n))
    (he : e.card = 2) (ha : a ∉ e) :
    (graphDualCutComplex n hn edges).IsFace
      (graphPhaseTwoLower n a e : Set (Vertex n)) := by
  classical
  apply (graphDualCutComplex_face_iff n hn edges _).2
  apply graphDualFace_of_complement_card_ge_three
  have hc : (insert a e).card = 3 := by
    rw [Finset.card_insert_of_notMem ha, he]
  rw [graphPhaseTwoLower_eq_univ_sdiff_insert,
      dualComplement_involutive]
  omega

/-- At one phase-I collapse, exactly the facet indexed by the parent edge
is lost among the root-free lower facets indexed by two-element edges. -/
theorem GraphPhaseOneState.step_lower_face_iff
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (S : GraphPhaseOneState n hn edges a)
    (u p : Vertex n)
    (hau : a ≠ u) (hap : a ≠ p) (hup : u ≠ p)
    (hnot : ({a, u} : Finset (Vertex n)) ∉ edges)
    (hedge : ({u, p} : Finset (Vertex n)) ∈ edges)
    (hnew : u ∉ S.done)
    (hparent : ({a, p} : Finset (Vertex n)) ∈ edges ∨ p ∈ S.done)
    (e : Finset (Vertex n)) (he : e.card = 2) (ha : a ∉ e) :
    (S.step u p hau hap hup hnot hedge hnew hparent).K.IsFace
        (graphPhaseTwoLower n a e : Set (Vertex n)) ↔
      S.K.IsFace (graphPhaseTwoLower n a e : Set (Vertex n)) ∧
        e ≠ ({u, p} : Finset (Vertex n)) := by
  classical
  have hnotUpper :
      (graphPhaseTwoLower n a e : Set (Vertex n)) ≠
        (graphPhaseOneUpper n a u : Set (Vertex n)) := by
    intro hEq
    have hFin : graphPhaseTwoLower n a e =
        graphPhaseOneUpper n a u := by
      exact_mod_cast hEq
    have hCard := congrArg Finset.card hFin
    have hLowerCard := graphPhaseTwoLower_card n hn a e he ha
    have hUpperCard := graphPhaseOne_upper_card_exact n a u hau
    omega
  have hpairRoot : a ∉ ({u, p} : Finset (Vertex n)) := by
    simp [hau, hap]
  have hnotLower :
      ((graphPhaseTwoLower n a e : Set (Vertex n)) ≠
        (graphPhaseOneLower n a u p : Set (Vertex n))) ↔
          e ≠ ({u, p} : Finset (Vertex n)) := by
    constructor
    · intro hNe hEdgeEq
      apply hNe
      have hFin : graphPhaseTwoLower n a e =
          graphPhaseOneLower n a u p := by
        calc
          graphPhaseTwoLower n a e =
              graphPhaseTwoLower n a ({u, p} : Finset (Vertex n)) := by
                rw [hEdgeEq]
          _ = graphPhaseOneLower n a u p :=
            (graphPhaseOneLower_eq_edge_lower n a u p).symm
      exact congrArg
        (fun F : Finset (Vertex n) => (F : Set (Vertex n))) hFin
    · intro hNe hEq
      have hFin : graphPhaseTwoLower n a e =
          graphPhaseOneLower n a u p := by
        exact_mod_cast hEq
      have hFin' : graphPhaseTwoLower n a e =
          graphPhaseTwoLower n a ({u, p} : Finset (Vertex n)) :=
        hFin.trans (graphPhaseOneLower_eq_edge_lower n a u p)
      exact hNe (graphPhaseTwoLower_injective_root_free n a e
        ({u, p} : Finset (Vertex n)) ha hpairRoot hFin')
  dsimp only [GraphPhaseOneState.step]
  change
    (S.K.IsFace (graphPhaseTwoLower n a e : Set (Vertex n)) ∧
      (graphPhaseTwoLower n a e : Set (Vertex n)) ≠
        (graphPhaseOneUpper n a u : Set (Vertex n)) ∧
      (graphPhaseTwoLower n a e : Set (Vertex n)) ≠
        (graphPhaseOneLower n a u p : Set (Vertex n))) ↔
      (S.K.IsFace (graphPhaseTwoLower n a e : Set (Vertex n)) ∧
        e ≠ ({u, p} : Finset (Vertex n)))
  constructor
  · rintro ⟨hs, _, hNe⟩
    exact ⟨hs, hnotLower.mp hNe⟩
  · rintro ⟨hs, hNe⟩
    exact ⟨hs, hnotUpper, hnotLower.mpr hNe⟩

/-- Run phase I while tracking root-containing faces AND the exact set of
root-free lower facets remaining. This is the strengthened executable plan. -/
noncomputable def GraphPhaseOnePlan.executeRootFacetSafe
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    {D : Finset (Vertex n)}
    (plan : GraphPhaseOnePlan n hn edges a D) :
    { S : GraphPhaseOneState n hn edges a //
        S.done = D ∧
        (∀ s : Set (Vertex n), a ∈ s →
          (graphDualCutComplex n hn edges).IsFace s → S.K.IsFace s) ∧
        (∀ e : Finset (Vertex n), e.card = 2 → a ∉ e →
          (S.K.IsFace (graphPhaseTwoLower n a e : Set (Vertex n)) ↔
            e ∉ plan.parentEdges)) } := by
  classical
  induction plan with
  | empty =>
      refine ⟨GraphPhaseOneState.start n hn edges a, rfl, ?_, ?_⟩
      · intro s _ hs
        exact hs
      · intro e he ha
        change (graphDualCutComplex n hn edges).IsFace
            (graphPhaseTwoLower n a e : Set (Vertex n)) ↔ e ∉ ∅
        constructor
        · intro _
          simp
        · intro _
          exact graphPhaseTwoLower_initial_face n hn edges a e he ha
  | push u parent hau hap hup hnot hedge hnew hparent ih =>
      let S : GraphPhaseOneState n hn edges a := ih.1
      have hnew' : u ∉ S.done := by
        change u ∉ ih.1.done
        rw [ih.2.1]
        exact hnew
      have hp' : ({a, parent} : Finset (Vertex n)) ∈ edges ∨
          parent ∈ S.done := by
        rcases hparent with hroot | hdone
        · exact Or.inl hroot
        · right
          change parent ∈ ih.1.done
          rw [ih.2.1]
          exact hdone
      let S' := S.step u parent hau hap hup hnot hedge hnew' hp'
      refine ⟨S', ?_, ?_, ?_⟩
      · change insert u S.done = insert u _
        exact congrArg (fun T : Finset (Vertex n) => insert u T)
          ih.2.1
      · intro s has hs
        exact S.step_preserves_root_face u parent
          hau hap hup hnot hedge hnew' hp' s has
          (ih.2.2.1 s has hs)
      · intro e he ha
        -- The constructor's prefix plan is implicit in `induction plan`.
        -- Avoid referring to it as a variable named `prefix`.
        dsimp only [S']
        rw [S.step_lower_face_iff u parent hau hap hup hnot hedge
          hnew' hp' e he ha, ih.2.2.2 e he ha]
        simp only [GraphPhaseOnePlan.parentEdges,
          Finset.mem_insert, not_or]
        tauto

/-- A phase-II step deletes exactly the lower facet indexed by its chosen
missing edge, among all root-free two-element indexing sets. -/
theorem GraphPhaseTwoState.step_lower_face_iff
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (S : GraphPhaseTwoState n hn edges a)
    (f : Finset (Vertex n))
    (htarget : f ∈ graphPhaseTwoTargets n edges a)
    (hnew : f ∉ S.done)
    (e : Finset (Vertex n)) (_he : e.card = 2) (ha : a ∉ e) :
    (S.step f htarget hnew).K.IsFace
      (graphPhaseTwoLower n a e : Set (Vertex n)) ↔
      S.K.IsFace (graphPhaseTwoLower n a e : Set (Vertex n)) ∧ e ≠ f := by
  classical
  have hfcard : f.card = 2 := (Finset.mem_filter.mp htarget).2.1
  have hfa : a ∉ f := (Finset.mem_filter.mp htarget).2.2.1
  let u : Vertex n := Classical.choose (Finset.card_eq_two.mp hfcard)
  let v : Vertex n :=
    Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp hfcard))
  have hpair : f = ({u, v} : Finset (Vertex n)) :=
    (Classical.choose_spec
      (Classical.choose_spec (Finset.card_eq_two.mp hfcard))).2
  have haPair : a ∉ ({u, v} : Finset (Vertex n)) := by
    simpa [hpair] using hfa
  have hnotUpper :
      (graphPhaseTwoLower n a e : Set (Vertex n)) ≠
        (graphPhaseTwoUpper n a ({u, v} : Finset (Vertex n)) :
          Set (Vertex n)) := by
    intro hEq
    have hnotA : a ∉ graphPhaseTwoLower n a e :=
      graphPhaseTwo_apex_not_mem_lower n a e
    have hA : a ∈ graphPhaseTwoLower n a e := by
      have h : a ∈ (graphPhaseTwoLower n a e : Set (Vertex n)) := by
        rw [hEq]
        simp [graphPhaseTwoUpper]
      exact h
    exact hnotA hA
  have hnotLower :
      ((graphPhaseTwoLower n a e : Set (Vertex n)) ≠
        (graphPhaseTwoLower n a ({u, v} : Finset (Vertex n)) :
          Set (Vertex n))) ↔ e ≠ f := by
    constructor
    · intro hNe hEdgeEq
      apply hNe
      have hFin : graphPhaseTwoLower n a e =
          graphPhaseTwoLower n a ({u, v} : Finset (Vertex n)) := by
        rw [hEdgeEq, hpair]
      exact congrArg
        (fun F : Finset (Vertex n) => (F : Set (Vertex n))) hFin
    · intro hNe hEq
      have hFin : graphPhaseTwoLower n a e =
          graphPhaseTwoLower n a ({u, v} : Finset (Vertex n)) := by
        exact_mod_cast hEq
      have heqPair := graphPhaseTwoLower_injective_root_free
        n a e ({u, v} : Finset (Vertex n)) ha haPair hFin
      exact hNe (heqPair.trans hpair.symm)
  dsimp only [GraphPhaseTwoState.step]
  change
    (S.K.IsFace (graphPhaseTwoLower n a e : Set (Vertex n)) ∧
      (graphPhaseTwoLower n a e : Set (Vertex n)) ≠
        (graphPhaseTwoUpper n a ({u, v} : Finset (Vertex n)) :
          Set (Vertex n)) ∧
      (graphPhaseTwoLower n a e : Set (Vertex n)) ≠
        (graphPhaseTwoLower n a ({u, v} : Finset (Vertex n)) :
          Set (Vertex n))) ↔
      (S.K.IsFace (graphPhaseTwoLower n a e : Set (Vertex n)) ∧ e ≠ f)
  constructor
  · rintro ⟨hs, _, hNe⟩
    exact ⟨hs, hnotLower.mp hNe⟩
  · rintro ⟨hs, hNe⟩
    exact ⟨hs, hnotUpper, hnotLower.mpr hNe⟩

/-- Finish phase II while simultaneously preserving (1) short root faces and
(2) the exact lower-facet predicate. Both are properties of THE SAME endpoint. -/
theorem GraphPhaseTwoState.runAll_root_and_facets
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (S0 : GraphPhaseTwoState n hn edges a)
    (h0 : S0.done = ∅)
    (plan : GraphPhaseOnePlan n hn edges a
      (graphPhaseOneTargets n edges a))
    (hroot0 : ∀ s : Finset (Vertex n), a ∈ s →
      s.card ≤ (2*n-4)+1 → S0.K.IsFace (s : Set (Vertex n)))
    (hfacets0 : ∀ e : Finset (Vertex n), e.card = 2 → a ∉ e →
      (S0.K.IsFace (graphPhaseTwoLower n a e : Set (Vertex n)) ↔
        e ∉ plan.parentEdges)) :
    ∃ S : GraphPhaseTwoState n hn edges a,
      S.done = graphPhaseTwoTargets n edges a ∧
      (∀ s : Finset (Vertex n), a ∈ s →
        s.card ≤ (2*n-4)+1 → S.K.IsFace (s : Set (Vertex n))) ∧
      (∀ e : Finset (Vertex n), e.card = 2 → a ∉ e →
        (S.K.IsFace (graphPhaseTwoLower n a e : Set (Vertex n)) ↔
          e ∉ plan.parentEdges ∧
            e ∉ graphPhaseTwoTargets n edges a)) := by
  classical
  let targets := graphPhaseTwoTargets n edges a
  have aux : ∀ D : Finset (Finset (Vertex n)),
      D ⊆ targets →
      ∃ S : GraphPhaseTwoState n hn edges a,
        S.done = D ∧
        (∀ s : Finset (Vertex n), a ∈ s →
          s.card ≤ (2*n-4)+1 → S.K.IsFace (s : Set (Vertex n))) ∧
        (∀ e : Finset (Vertex n), e.card = 2 → a ∉ e →
          (S.K.IsFace (graphPhaseTwoLower n a e : Set (Vertex n)) ↔
            e ∉ plan.parentEdges ∧ e ∉ D)) := by
    intro D
    induction D using Finset.induction with
    | empty =>
        intro _
        refine ⟨S0, h0, hroot0, ?_⟩
        intro e he ha
        simpa using hfacets0 e he ha
    | @insert f D hnew ih =>
        intro hsubset
        have hDsub : D ⊆ targets :=
          (Finset.subset_insert f D).trans hsubset
        obtain ⟨S, hDone, hKeep, hFacet⟩ := ih hDsub
        have hfTarget : f ∈ targets :=
          hsubset (Finset.mem_insert_self f D)
        have hfNew : f ∉ S.done := by
          rw [hDone]
          exact hnew
        let S' := S.step f hfTarget hfNew
        refine ⟨S', ?_, ?_, ?_⟩
        · dsimp only [S', GraphPhaseTwoState.step]
          exact congrArg
            (fun T : Finset (Finset (Vertex n)) => insert f T) hDone
        · intro s has hsmall
          exact S.step_preserves_root_short f hfTarget hfNew
            s has hsmall (hKeep s has hsmall)
        · intro e he ha
          change
            (S.step f hfTarget hfNew).K.IsFace
                (graphPhaseTwoLower n a e : Set (Vertex n)) ↔
              e ∉ plan.parentEdges ∧ e ∉ insert f D
          rw [S.step_lower_face_iff f hfTarget hfNew e he ha,
              hFacet e he ha]
          simp only [Finset.mem_insert, not_or]
          tauto
  exact aux targets (Finset.Subset.refl targets)

/-- The full C5 graph-dual two-phase algorithm reaches precisely the
predicted cone normal form, with no additional facet-survival hypothesis. -/
theorem GraphPhaseOnePlan.exists_predicted_cone_normal_form
    {n : ℕ} {hn : 4 ≤ n}
    {edges : Finset (Finset (Vertex n))} {a : Vertex n}
    (plan : GraphPhaseOnePlan n hn edges a
      (graphPhaseOneTargets n edges a))
    (hsimple : ∀ e, e ∈ edges → e.card = 2) :
    ∃ L : CutComplex n,
      PairCollapseChain n (graphDualCutComplex n hn edges) L ∧
      (∀ e : Finset (Vertex n), e.card = 2 → a ∉ e →
        (L.IsFace (graphPhaseTwoLower n a e : Set (Vertex n)) ↔
          e ∈ edges \ plan.spanningEdges)) ∧
      (∀ s : Finset (Vertex n),
        L.IsFace (s : Set (Vertex n)) ↔
          (plan.predictedConeNormalForm hsimple).complex.IsFace
            (s : Set (Vertex n))) := by
  classical
  let S1 := plan.executeRootFacetSafe.1
  have hDone : S1.done = graphPhaseOneTargets n edges a :=
    plan.executeRootFacetSafe.2.1
  have hrootGone : ∀ u : Vertex n, a ≠ u →
      ¬ S1.K.IsFace (graphPhaseOneUpper n a u : Set (Vertex n)) := by
    intro u hau
    by_cases hedge : ({a, u} : Finset (Vertex n)) ∈ edges
    · intro hs
      have hsOrig : (graphDualCutComplex n hn edges).IsFace
          (graphPhaseOneUpper n a u : Set (Vertex n)) :=
        S1.chain.face_subset _ hs
      exact (graphPhaseOne_root_edge_absent n hn edges a u hau hedge) hsOrig
    · have ht : u ∈ graphPhaseOneTargets n edges a := by
        simp [graphPhaseOneTargets, hau, hedge]
      have hd : u ∈ S1.done := by
        rw [hDone]
        exact ht
      exact S1.gone u hd
  have hactive : ∀ e : Finset (Vertex n),
      e ∈ graphPhaseTwoTargets n edges a →
      S1.K.IsFace (graphPhaseTwoUpper n a e : Set (Vertex n)) := by
    intro e he
    have hcard : e.card = 2 := (Finset.mem_filter.mp he).2.1
    have ha : a ∉ e := (Finset.mem_filter.mp he).2.2.1
    have hmissing : e ∉ edges := (Finset.mem_filter.mp he).2.2.2
    have hOrig : (graphDualCutComplex n hn edges).IsFace
        (graphPhaseTwoUpper n a e : Set (Vertex n)) :=
      (graphDualCutComplex_face_iff n hn edges _).2
        (graphPhaseTwo_upper_is_dual_face n edges a e ha hcard hmissing)
    have has : a ∈ (graphPhaseTwoUpper n a e : Set (Vertex n)) := by
      simp [graphPhaseTwoUpper]
    exact plan.executeRootFacetSafe.2.2.1 _ has hOrig
  let S2 : GraphPhaseTwoState n hn edges a :=
    GraphPhaseTwoState.start n hn edges a S1.K S1.chain
      hrootGone hactive
  have hS2done : S2.done = ∅ := rfl
  have hkeep : ∀ s : Finset (Vertex n), a ∈ s →
      s.card ≤ (2*n-4)+1 → S2.K.IsFace (s : Set (Vertex n)) := by
    intro s has hsmall
    have hN : Fintype.card (Vertex n) = 2*n := by
      simp [Vertex]
    have hsum : s.card + (Finset.univ \ s).card = 2*n := by
      rw [Finset.card_univ_sdiff, hN]
      omega
    have hComp : 3 ≤ (Finset.univ \ s).card := by omega
    have hOrig : (graphDualCutComplex n hn edges).IsFace
        (s : Set (Vertex n)) :=
      (graphDualCutComplex_face_iff n hn edges s).2
        (graphDualFace_of_complement_card_ge_three n edges s hComp)
    exact plan.executeRootFacetSafe.2.2.1 _ has hOrig
  have hfacets0 : ∀ e : Finset (Vertex n), e.card = 2 → a ∉ e →
      (S2.K.IsFace (graphPhaseTwoLower n a e : Set (Vertex n)) ↔
        e ∉ plan.parentEdges) := by
    intro e he ha
    exact plan.executeRootFacetSafe.2.2.2 e he ha
  obtain ⟨Sfinal, hAllDone, hRootShort, hFacetsRaw⟩ :=
    S2.runAll_root_and_facets hS2done plan hkeep hfacets0
  have hFacets : ∀ e : Finset (Vertex n), e.card = 2 → a ∉ e →
      (Sfinal.K.IsFace (graphPhaseTwoLower n a e : Set (Vertex n)) ↔
        e ∈ edges \ plan.spanningEdges) := by
    intro e he ha
    rw [hFacetsRaw e he ha]
    have ht : e ∈ graphPhaseTwoTargets n edges a ↔ e ∉ edges := by
      simp [graphPhaseTwoTargets, he, ha]
    have hstar : e ∉ graphRootStarEdges n edges a := by
      simp [graphRootStarEdges, ha]
    rw [Finset.mem_sdiff]
    change (e ∉ plan.parentEdges ∧ e ∉ graphPhaseTwoTargets n edges a) ↔
      (e ∈ edges ∧
        e ∉ (graphRootStarEdges n edges a ∪ plan.parentEdges))
    rw [ht]
    simp only [Finset.mem_union, not_or]
    constructor
    · rintro ⟨hnotParent, hnotNotEdge⟩
      exact ⟨not_not.mp hnotNotEdge, ⟨hstar, hnotParent⟩⟩
    · rintro ⟨hedge, _ , hnotParent⟩
      exact ⟨hnotParent, not_not.mpr hedge⟩
  have hPhaseGone : ∀ e : Finset (Vertex n),
      e ∈ graphPhaseTwoTargets n edges a →
      ¬ Sfinal.K.IsFace (graphPhaseTwoUpper n a e : Set (Vertex n)) := by
    intro e he
    apply Sfinal.gone e
    rw [hAllDone]
    exact he
  have hhigh : ∀ s : Finset (Vertex n),
      Sfinal.K.IsFace (s : Set (Vertex n)) →
        s.card ≤ (2*n-4)+1 := by
    intro s hs
    exact graphTerminal_no_high_faces n hn edges a Sfinal.K
      Sfinal.chain Sfinal.rootGone hPhaseGone s hs
  have hlow : ∀ s : Finset (Vertex n), s.card ≤ 2*n-4 →
      Sfinal.K.IsFace (s : Set (Vertex n)) := by
    intro s hsmall
    by_cases has : a ∈ s
    · exact hRootShort s has (by omega)
    · have hcardInsert : (insert a s).card = s.card + 1 :=
        Finset.card_insert_of_notMem has
      have hrootFace : Sfinal.K.IsFace
          ((insert a s : Finset (Vertex n)) : Set (Vertex n)) :=
        hRootShort (insert a s) (Finset.mem_insert_self a s)
          (by omega)
      apply Sfinal.K.downward_closed
        ((insert a s : Finset (Vertex n)) : Set (Vertex n))
        (s : Set (Vertex n))
      · intro v hv
        exact Finset.mem_insert.mpr (Or.inr hv)
      · exact hrootFace
  have hCritEq :
      terminalCriticalFaces n (2*n-4) a Sfinal.K =
        graphCriticalFaces n a edges plan.spanningEdges :=
    terminalCriticalFaces_eq_graphCriticalFaces_of_face_iff
      n hn edges a plan hsimple Sfinal.K hFacets
  have hPredicted : ∀ s : Finset (Vertex n),
      Sfinal.K.IsFace (s : Set (Vertex n)) ↔
        (plan.predictedConeNormalForm hsimple).complex.IsFace
          (s : Set (Vertex n)) := by
    intro s
    calc
      Sfinal.K.IsFace (s : Set (Vertex n)) ↔
          (terminalConeNormalForm n (2*n-4) a Sfinal.K).complex.IsFace
            (s : Set (Vertex n)) :=
        terminal_face_iff_cone_cells n (2*n-4) a Sfinal.K
          hlow hRootShort hhigh s
      _ ↔ (plan.predictedConeNormalForm hsimple).complex.IsFace
          (s : Set (Vertex n)) := by
        rw [(terminalConeNormalForm n (2*n-4) a Sfinal.K).face_iff_core_or_critical s,
            (plan.predictedConeNormalForm hsimple).face_iff_core_or_critical s]
        change
          ((skeletonConeCore n (2*n-4) a).IsFace (s : Set (Vertex n)) ∨
            s ∈ terminalCriticalFaces n (2*n-4) a Sfinal.K) ↔
          ((skeletonConeCore n (2*n-4) a).IsFace (s : Set (Vertex n)) ∨
            s ∈ graphCriticalFaces n a edges plan.spanningEdges)
        rw [hCritEq]
  exact ⟨Sfinal.K, Sfinal.chain, hFacets, hPredicted⟩

/-- The concrete residual Möbius graph admits the exact predicted (tree-edge)
normal form, via one checked chain of elementary collapses. -/
theorem mobiusResidual_exists_predicted_cone_normal_form
    (n : ℕ) (hn : 4 ≤ n) :
    ∃ L : CutComplex n,
      PairCollapseChain n
        (graphDualCutComplex n hn (mobiusResidualEdges n)) L ∧
      (∀ e : Finset (Vertex n), e.card = 2 →
        mobiusPlanRoot n hn ∉ e →
        (L.IsFace
            (graphPhaseTwoLower n (mobiusPlanRoot n hn) e : Set (Vertex n)) ↔
          e ∈ mobiusResidualEdges n \ mobiusResidualSpanningEdges n hn)) ∧
      (∀ s : Finset (Vertex n),
        L.IsFace (s : Set (Vertex n)) ↔
          (mobiusResidualPredictedConeNormalForm n hn).complex.IsFace
            (s : Set (Vertex n))) := by
  exact (mobiusResidualCanonicalPlan n hn).exists_predicted_cone_normal_form
    (mobiusResidual_simple n)

end StageC
end MobiusTopology
