import MobiusTopology.StageC_C6_1_GeneralCollapse

/-! Geometric realization of the dual expansion leg, and composition with
    the verified collapse leg. No new mathematical hypotheses on n. -/
namespace MobiusTopology
namespace StageC

private theorem c611_eq {n : ℕ} {K L : CutComplex n}
    (h : ∀ s : Finset (Vertex n), K.IsFace (s : Set (Vertex n)) ↔
      L.IsFace (s : Set (Vertex n))) : K = L := by
  classical
  have hs (s : Set (Vertex n)) : K.IsFace s ↔ L.IsFace s := by
    have he : (↑s.toFinset : Set (Vertex n)) = s := by ext v; simp
    simpa only [he] using h s.toFinset
  cases K with
  | mk kFace kEmpty kDown =>
    cases L with
    | mk lFace lEmpty lDown =>
      have hp : kFace = lFace := by
        funext s
        exact propext (hs s)
      cases hp
      rfl

private theorem c611_after_not_full {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K)
    (h : ¬ K.IsFace (Set.univ : Set (Vertex n))) :
    ¬ p.after.IsFace (Set.univ : Set (Vertex n)) :=
  fun hf => h hf.1

private theorem c611_dual_lower_nonempty {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K)
    (h : ¬ K.IsFace (Set.univ : Set (Vertex n))) :
    p.dualLower.Nonempty := by
  classical
  by_contra hn
  have he : p.dualLower = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have hf : (p.upper : Set (Vertex n)) = Set.univ := by
    ext v
    constructor
    · intro _; exact Set.mem_univ v
    · intro _
      by_contra hv
      have hm : v ∈ p.dualLower := by
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      rw [he] at hm
      exact Finset.notMem_empty v hm
  exact h (hf ▸ p.upper_face)

/-- The actual dual of the expanded complex contains a removable pair.
    Its deletion returns the dual of the previous complex. -/
private noncomputable def c611_dual_pair {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K)
    (h : ¬ K.IsFace (Set.univ : Set (Vertex n))) :
    RemovablePair n (alexDualCutComplex n p.after (c611_after_not_full p h)) where
  upper := p.dualUpper
  lower := p.dualLower
  lower_nonempty := c611_dual_lower_nonempty p h
  lower_subset_upper := p.dualLower_subset_dualUpper
  upper_card := p.dualUpper_card
  upper_face := (alexDualCutComplex_face_iff n p.after
    (c611_after_not_full p h) _).2 p.dualUpper_new
  cofaces_only := by
    classical
    intro s hs hsub
    have he : (↑s.toFinset : Set (Vertex n)) = s := by ext v; simp
    have hs' : dualFace n p.after s.toFinset := by
      apply (alexDualCutComplex_face_iff n p.after (c611_after_not_full p h) _).1
      simpa only [he] using hs
    have hsub' : p.dualLower ⊆ s.toFinset := by
      intro v hv
      apply Set.mem_toFinset.mpr
      exact hsub hv
    rcases p.dual_after_cofaces_only s.toFinset hs' hsub' with hl | hu
    · left
      rw [← he, hl]
    · right
      rw [← he, hu]

private theorem c611_dual_pair_after {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K)
    (h : ¬ K.IsFace (Set.univ : Set (Vertex n))) :
    (c611_dual_pair p h).after = alexDualCutComplex n K h := by
  apply c611_eq
  intro s
  change ((alexDualCutComplex n p.after (c611_after_not_full p h)).IsFace
      (s : Set (Vertex n)) ∧
      (s : Set (Vertex n)) ≠ (p.dualUpper : Set (Vertex n)) ∧
      (s : Set (Vertex n)) ≠ (p.dualLower : Set (Vertex n))) ↔
      (alexDualCutComplex n K h).IsFace (s : Set (Vertex n))
  rw [alexDualCutComplex_face_iff, alexDualCutComplex_face_iff,
    p.dualFace_after_iff_two_added]
  constructor
  · rintro ⟨hold | hl | hu, hnu, hnl⟩
    · exact hold
    · exact False.elim (hnl (congrArg (fun t : Finset (Vertex n) => (t : Set (Vertex n))) hl))
    · exact False.elim (hnu (congrArg (fun t : Finset (Vertex n) => (t : Set (Vertex n))) hu))
  · intro hs
    refine ⟨Or.inl hs, ?_, ?_⟩
    · intro he
      have hf : s = p.dualUpper := Finset.coe_injective he
      exact p.dualUpper_not_old (hf ▸ hs)
    · intro he
      have hf : s = p.dualLower := Finset.coe_injective he
      exact p.dualLower_not_old (hf ▸ hs)

theorem c611_dual_step {n : ℕ} {K : CutComplex n}
    (p : RemovablePair n K)
    (h : ¬ K.IsFace (Set.univ : Set (Vertex n))) :
    HasRealizationHomotopyEquiv n (alexDualCutComplex n K h)
      (alexDualCutComplex n p.after (c611_after_not_full p h)) := by
  have he := c61_pair_realization (c611_dual_pair p h)
  rw [c611_dual_pair_after p h] at he
  obtain ⟨e⟩ := he
  exact ⟨e.symm⟩

theorem c611_dual_chain {n : ℕ} {K L : CutComplex n}
    (hc : PairCollapseChain n K L)
    (hk : ¬ K.IsFace (Set.univ : Set (Vertex n)))
    (hl : ¬ L.IsFace (Set.univ : Set (Vertex n))) :
    HasRealizationHomotopyEquiv n (alexDualCutComplex n K hk)
      (alexDualCutComplex n L hl) := by
  induction hc with
  | refl K => exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  | cons p rest ih =>
    obtain ⟨e⟩ := c611_dual_step p hk
    obtain ⟨f⟩ := ih (c611_after_not_full p hk) hl
    exact ⟨e.trans f⟩

private theorem c611_original_not_full (n : ℕ) (hn : 4 ≤ n) :
    ¬ (mobiusDualComplex n).IsFace (Set.univ : Set (Vertex n)) := by
  intro h
  have hd : dualFace n (mobiusDualComplex n) ∅ :=
    (c5_original_dual_face n hn ∅).2 (by simpa using (mobiusCutComplex n hn).empty_face)
  apply hd
  simpa using h

private theorem c611_original_eq (n : ℕ) (hn : 4 ≤ n) :
    alexDualCutComplex n (mobiusDualComplex n) (c611_original_not_full n hn) =
      mobiusCutComplex n hn := by
  apply c611_eq
  intro s
  exact (alexDualCutComplex_face_iff n _ _ s).trans (c5_original_dual_face n hn s)

theorem c611_original_to_corrected_graph (n : ℕ) (hn : 4 ≤ n) :
    HasRealizationHomotopyEquiv n (mobiusCutComplex n hn)
      (graphDualCutComplex n hn (mobiusResidualEdgesCorrected n)) := by
  have hc := c5_old_chain_to_pair_chain (originalDual_to_correctedResidualGraph n hn)
  have he := c611_dual_chain hc (c611_original_not_full n hn)
    (graphSimpleCutComplex_not_full n hn (mobiusResidualEdgesCorrected n))
  rw [c611_original_eq n hn] at he
  exact he

theorem c61_final (n : ℕ) (hn : 4 ≤ n) :
    HasRealizationHomotopyEquiv n (mobiusCutComplex n hn)
      (correctedConeNormalForm n hn).complex := by
  obtain ⟨e⟩ := c611_original_to_corrected_graph n hn
  obtain ⟨f⟩ := c61_corrected_graph_to_normal_form n hn
  exact ⟨e.trans f⟩

noncomputable def c61_final_equiv (n : ℕ) (hn : 4 ≤ n) :
    ContinuousMap.HomotopyEquiv (RealizedComplex n (mobiusCutComplex n hn))
      (RealizedComplex n (correctedConeNormalForm n hn).complex) :=
  Classical.choice (c61_final n hn)

#print axioms c611_dual_step
#print axioms c611_dual_chain
#print axioms c611_original_to_corrected_graph
#print axioms c61_final
#print axioms c61_final_equiv

end StageC
end MobiusTopology
