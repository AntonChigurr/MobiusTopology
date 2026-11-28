import MobiusTopology.StageC_CorrectedNormalForm

/-! C5: unconditional combinatorial reduction of the original cut complex.
The first leg consists of elementary expansions (dual to the old collapses),
and the second of elementary collapses. No geometric equivalence is asserted
here: realization of these certificates is a separate topological obligation.
-/
namespace MobiusTopology
namespace StageC

private theorem c5_complex_eq {n : ℕ} {K L : CutComplex n}
    (h : ∀ s : Set (Vertex n), K.IsFace s ↔ L.IsFace s) : K = L := by
  cases K with
  | mk kFace kEmpty kDown =>
    cases L with
    | mk lFace lEmpty lDown =>
      have hp : kFace = lFace := by
        funext s
        exact propext (h s)
      cases hp
      rfl

private theorem c5_complex_eq_finset {n : ℕ} {K L : CutComplex n}
    (h : ∀ s : Finset (Vertex n),
      K.IsFace (s : Set (Vertex n)) ↔ L.IsFace (s : Set (Vertex n))) :
    K = L := by
  classical
  apply c5_complex_eq
  intro s
  have hs : (↑s.toFinset : Set (Vertex n)) = s := by
    ext v
    simp
  simpa only [hs] using h s.toFinset

/-- Bridge from the old collapse certificate to the new removable pair. -/
private theorem c5_append_old_step {n : ℕ} {A K L : CutComplex n}
    (hc : PairCollapseChain n A K) (h : OneStepCollapse n K L) :
    PairCollapseChain n A L := by
  obtain ⟨σ, τ, hp, heq⟩ := h
  let p : RemovablePair n K :=
    { upper := τ
      lower := σ
      lower_nonempty := hp.2.2.1
      lower_subset_upper := hp.2.2.2.1.subset
      upper_face := hp.2.1
      upper_card := hp.2.2.2.2.1
      cofaces_only := hp.2.2.2.2.2 }
  have hafter : p.after = collapsedComplex n K σ τ hp := by
    apply c5_complex_eq
    intro s
    change (K.IsFace s ∧ s ≠ (τ : Set (Vertex n)) ∧
      s ≠ (σ : Set (Vertex n))) ↔
      (K.IsFace s ∧ s ≠ (σ : Set (Vertex n)) ∧
      s ≠ (τ : Set (Vertex n)))
    tauto
  have hL : p.after = L := hafter.trans heq
  have hnext := hc.snoc p
  rw [hL] at hnext
  exact hnext

theorem c5_old_chain_to_pair_chain {n : ℕ} {K L : CutComplex n}
    (h : Relation.ReflTransGen (OneStepCollapse n) K L) :
    PairCollapseChain n K L := by
  induction h with
  | refl => exact PairCollapseChain.refl _
  | tail _ hstep ih => exact c5_append_old_step ih hstep

/-- Complementing the original dual returns the actual original 3-cut
face predicate, not an independently defined model. -/
 theorem c5_original_dual_face (n : ℕ) (hn : 4 ≤ n)
    (s : Finset (Vertex n)) :
    dualFace n (mobiusDualComplex n) s ↔
      (mobiusCutComplex n hn).IsFace (s : Set (Vertex n)) := by
  classical
  have hs : ((↑(Finset.univ \ s) : Set (Vertex n))ᶜ) =
      (s : Set (Vertex n)) := by
    ext v
    simp
  change (¬ ¬ IsCutFace n ((↑(Finset.univ \ s) : Set (Vertex n))ᶜ)) ↔
    IsCutFace n (s : Set (Vertex n))
  rw [hs, not_not]

/-- The first leg is an expansion chain starting at the original cut
complex and ending at the dual of the corrected residual graph. -/
 theorem c5_original_expansion_chain (n : ℕ) (hn : 4 ≤ n) :
    FaceExpansionChain n
      (fun s : Finset (Vertex n) =>
        (mobiusCutComplex n hn).IsFace (s : Set (Vertex n)))
      (fun s : Finset (Vertex n) =>
        (graphDualCutComplex n hn (mobiusResidualEdgesCorrected n)).IsFace
          (s : Set (Vertex n))) := by
  have h := (c5_old_chain_to_pair_chain
    (originalDual_to_correctedResidualGraph n hn)).toDualExpansion
  have hstart : dualFace n (mobiusDualComplex n) =
      (fun s : Finset (Vertex n) =>
        (mobiusCutComplex n hn).IsFace (s : Set (Vertex n))) := by
    funext s
    exact propext (c5_original_dual_face n hn s)
  have hend : dualFace n (graphSimpleCutComplex n (mobiusResidualEdgesCorrected n)) =
      (fun s : Finset (Vertex n) =>
        (graphDualCutComplex n hn (mobiusResidualEdgesCorrected n)).IsFace
          (s : Set (Vertex n))) := by
    funext s
    exact propext ((alexDualCutComplex_face_iff n
      (graphSimpleCutComplex n (mobiusResidualEdgesCorrected n))
      (graphSimpleCutComplex_not_full n hn (mobiusResidualEdgesCorrected n)) s).symm)
  rw [hstart, hend] at h
  exact h

/-- The second leg ends at the exact normal-form complex, not merely a
complex having an equal number of faces. -/
 theorem c5_corrected_graph_collapse_chain (n : ℕ) (hn : 4 ≤ n) :
    PairCollapseChain n
      (graphDualCutComplex n hn (mobiusResidualEdgesCorrected n))
      (correctedConeNormalForm n hn).complex := by
  obtain ⟨L, hc, hf⟩ := correctedResidual_normal_form n hn
  have heq : L = (correctedConeNormalForm n hn).complex :=
    c5_complex_eq_finset hf
  rw [heq] at hc
  exact hc

/-- Final C5 combinatorial certificate with the exact endpoints, number
of critical simplices and their dimension, uniformly for all n >= 4. -/
 theorem c5_final (n : ℕ) (hn : 4 ≤ n) :
    FaceExpansionChain n
      (fun s : Finset (Vertex n) =>
        (mobiusCutComplex n hn).IsFace (s : Set (Vertex n)))
      (fun s : Finset (Vertex n) =>
        (graphDualCutComplex n hn (mobiusResidualEdgesCorrected n)).IsFace
          (s : Set (Vertex n))) ∧
    PairCollapseChain n
      (graphDualCutComplex n hn (mobiusResidualEdgesCorrected n))
      (correctedConeNormalForm n hn).complex ∧
    (correctedConeNormalForm n hn).critical.card = 2*n*n - 8*n + 1 ∧
    (correctedConeNormalForm n hn).dimension = 2*n-4 := by
  exact ⟨c5_original_expansion_chain n hn,
    c5_corrected_graph_collapse_chain n hn,
    correctedNormalForm_critical_count n hn,
    correctedNormalForm_dimension n hn⟩

/-- A concrete non-vacuity check on the smallest allowed input. -/
 theorem c5_final_n4_count :
    (correctedConeNormalForm 4 (by decide)).critical.card = 1 := by
  simpa using correctedNormalForm_critical_count 4 (by decide)

#print axioms c5_old_chain_to_pair_chain
#print axioms c5_original_expansion_chain
#print axioms c5_corrected_graph_collapse_chain
#print axioms c5_final
#print axioms c5_final_n4_count

end StageC
end MobiusTopology
