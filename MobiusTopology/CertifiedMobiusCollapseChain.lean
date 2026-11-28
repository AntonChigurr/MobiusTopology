import MobiusTopology.CollapseChainTopology

/-!
# Stage 6 — Certification of the actual Möbius dual collapse chain

This module closes the missing logical gap between:

* `fifthStage_dual_to_graph_chain`, which proves the actual combinatorial
  collapse from the original Alexander dual to the terminal complex, and
* `certifiedGeometricChain_isTopologicalChain`, which sends *certified*
  collapses to concrete strong deformation retractions.

The key point is that the two kinds of proof are connected **without any
new hypothesis in the final theorem**.

The original dual has no face with more than four vertices.  No elementary
collapse creates a face.  Because *all* singleton faces survive to the
terminal complex, an intermediate collapse cannot remove a singleton free
face.  Thus every free face in the chain has cardinality two or three, and
its unique codimension-one coface has cardinality three or four.

We construct all shape witnesses, using actual vertices and cardinalities,
and then lift the entire `ReflTransGen` chain.

No new axioms, `sorry`, or `admit` are used here.  Compile this file with
`lake build MobiusTopology.CertifiedMobiusCollapseChain`.
-/

namespace MobiusTopology

/-- An elementary collapse pair is an insertion of exactly one new vertex.
    This elementary finite-set fact is independent of the Möbius graph. -/
private theorem collapse_coface_eq_insert
    (n : ℕ) (σ τ : Finset (Vertex n))
    (hsub : σ ⊆ τ)
    (hcard : τ.card = σ.card + 1) :
    ∃ d : Vertex n, d ∉ σ ∧ τ = insert d σ := by
  classical
  have hlt : σ.card < τ.card := by omega
  obtain ⟨d, hdτ, hdσ⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hlt
  have hins : insert d σ ⊆ τ :=
    Finset.insert_subset hdτ hsub
  have hcount : τ.card ≤ (insert d σ).card := by
    rw [Finset.card_insert_of_notMem hdσ]
    omega
  exact ⟨d, hdσ, (Finset.eq_of_subset_of_card_le hins hcount).symm⟩

/-- The purely combinatorial shape lemma.  The lower face has at least
    two vertices, the upper face at most four, and their sizes differ
    by exactly one.  Consequently the pair belongs to one of the two
    already-realized geometric collapse families. -/
private theorem collapse_shape_of_card_bounds
    (n : ℕ) (σ τ : Finset (Vertex n))
    (hsub : σ ⊆ τ)
    (hcard : τ.card = σ.card + 1)
    (hlow : 2 ≤ σ.card)
    (hhigh : τ.card ≤ 4) :
    IsEdgeTriangleShape n σ τ ∨
    IsTriangleTetraShape n σ τ := by
  classical
  obtain ⟨d, hdσ, hτ⟩ :=
    collapse_coface_eq_insert n σ τ hsub hcard
  have hcases : σ.card = 2 ∨ σ.card = 3 := by omega
  rcases hcases with htwo | hthree
  · obtain ⟨a, b, hab, hσ⟩ := Finset.card_eq_two.mp htwo
    have had : a ≠ d := by
      intro h
      apply hdσ
      rw [hσ]
      simp [h]
    have hbd : b ≠ d := by
      intro h
      apply hdσ
      rw [hσ]
      simp [h]
    left
    refine ⟨a, b, d, hab, had, hbd, hσ, ?_⟩
    rw [hτ, hσ]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · obtain ⟨a, b, c, hab, hac, hbc, hσ⟩ :=
      Finset.card_eq_three.mp hthree
    have had : a ≠ d := by
      intro h
      apply hdσ
      rw [hσ]
      simp [h]
    have hbd : b ≠ d := by
      intro h
      apply hdσ
      rw [hσ]
      simp [h]
    have hcd : c ≠ d := by
      intro h
      apply hdσ
      rw [hσ]
      simp [h]
    right
    refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hσ, ?_⟩
    rw [hτ, hσ]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- All finite faces of a complex have at most four vertices. -/
def FacesAtMostFour (n : ℕ) (K : CutComplex n) : Prop :=
  ∀ s : Finset (Vertex n),
    K.IsFace (s : Set (Vertex n)) → s.card ≤ 4

/-- The initial Alexander dual satisfies the dimension bound by the
    already proved four-face classification, not by a new assumption. -/
theorem mobiusDual_facesAtMostFour
    (n : ℕ) (hn : n ≥ 4) :
    FacesAtMostFour n (mobiusDualComplex n) := by
  intro s hs
  exact dual_face_card_le_four n hn s hs

/-- Taking an actual elementary collapse never increases dimension. -/
theorem facesAtMostFour_after_oneStep
    (n : ℕ) (K L : CutComplex n)
    (h : OneStepCollapse n K L)
    (hK : FacesAtMostFour n K) :
    FacesAtMostFour n L := by
  obtain ⟨σ, τ, hp, hEq⟩ := h
  intro s hs
  rw [← hEq] at hs
  exact hK s hs.1

/-- Propagation of the dimension bound along an arbitrary collapse
    chain.  This does not presume a bound for intermediate complexes. -/
theorem facesAtMostFour_after_chain
    (n : ℕ) (K L : CutComplex n)
    (hchain : Relation.ReflTransGen (OneStepCollapse n) K L)
    (hK : FacesAtMostFour n K) :
    FacesAtMostFour n L := by
  induction hchain with
  | refl => exact hK
  | tail _ hstep ih =>
      exact facesAtMostFour_after_oneStep n _ _ hstep ih

/-- A genuine elementary collapse of a complex with small faces is
    automatically certified whenever all vertices of its target survive.
    The survival condition forces the lower face to have size at least 2. -/
theorem oneStep_certified_of_vertex_survival
    (n : ℕ) (K L : CutComplex n)
    (h : OneStepCollapse n K L)
    (hK : FacesAtMostFour n K)
    (hVertices : ∀ v : Vertex n,
      L.IsFace ({v} : Set (Vertex n))) :
    CertifiedGeometricStep n K L := by
  classical
  obtain ⟨σ, τ, hp, hEq⟩ := h
  have hσpos : 0 < σ.card := Finset.card_pos.mpr hp.2.2.1
  have hσnotone : σ.card ≠ 1 := by
    intro hone
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hone
    have hsingle := hVertices v
    rw [← hEq] at hsingle
    have havoid := hsingle.2.1
    apply havoid
    simp [hv]
  have hσlow : 2 ≤ σ.card := by omega
  have hτhigh : τ.card ≤ 4 := hK τ hp.2.1
  have hShape :
      IsEdgeTriangleShape n σ τ ∨
      IsTriangleTetraShape n σ τ :=
    collapse_shape_of_card_bounds n σ τ
      hp.2.2.2.1.subset hp.2.2.2.2.1 hσlow hτhigh
  exact ⟨σ, τ, hp, hEq.symm, hShape⟩

/-- Singleton survival propagates backwards through a collapse step. -/
private theorem oneStep_preserves_target_vertices_backward
    (n : ℕ) (K L : CutComplex n)
    (h : OneStepCollapse n K L)
    (hL : ∀ v : Vertex n,
      L.IsFace ({v} : Set (Vertex n))) :
    ∀ v : Vertex n, K.IsFace ({v} : Set (Vertex n)) := by
  obtain ⟨σ, τ, hp, hEq⟩ := h
  intro v
  have hv := hL v
  rw [← hEq] at hv
  exact hv.1

/-- The central induction: **any** collapse chain of complexes whose
    starting dimension is at most 3 and whose final zero-simplices all
    survive can be lifted step-by-step to certified geometric collapses.
    No special choice of witnesses or order of the original chain is
    assumed. -/
theorem certified_chain_of_bounded_chain
    (n : ℕ) (K L : CutComplex n)
    (hchain : Relation.ReflTransGen (OneStepCollapse n) K L)
    (hK : FacesAtMostFour n K) :
    (∀ v : Vertex n, L.IsFace ({v} : Set (Vertex n))) →
    Relation.ReflTransGen (CertifiedGeometricStep n) K L := by
  induction hchain with
  | refl =>
      intro _
      exact Relation.ReflTransGen.refl
  | tail hprev hstep ih =>
      intro hLvertices
      have hMidvertices :=
        oneStep_preserves_target_vertices_backward n _ _
          hstep hLvertices
      have hMidBound :=
        facesAtMostFour_after_chain n K _ hprev hK
      have hlast : CertifiedGeometricStep n _ _ :=
        oneStep_certified_of_vertex_survival n _ _
          hstep hMidBound hLvertices
      exact Relation.ReflTransGen.tail (ih hMidvertices) hlast

/-- **The missing global certification theorem**, with only the
    original `n ≥ 4` hypothesis.  Every step of the *actual* Möbius
    Alexander-dual collapse chain has a strong-deformation certificate. -/
theorem fifthStage_chain_certified
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (CertifiedGeometricStep n)
      (mobiusDualComplex n)
      (fourthSpokeAfter n hn Finset.univ) := by
  exact certified_chain_of_bounded_chain n
    (mobiusDualComplex n)
    (fourthSpokeAfter n hn Finset.univ)
    (fifthStage_dual_to_graph_chain n hn)
    (mobiusDual_facesAtMostFour n hn)
    (fifthStage_all_singletons_survive n hn)

/-- The geometric consequence: an honest chain of strong-deformation
    certificates from the original dual to the connected terminal graph.
    This is a chain of certificates; composing the certificates into a
    homotopy equivalence is a separate theorem. -/
theorem fifthStage_dual_to_graph_topological_chain
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (HasStrongDeformationStep n)
      (mobiusDualComplex n)
      (fourthSpokeAfter n hn Finset.univ) := by
  exact certifiedGeometricChain_isTopologicalChain n _ _
    (fifthStage_chain_certified n hn)

#print axioms fifthStage_chain_certified
#print axioms fifthStage_dual_to_graph_topological_chain

end MobiusTopology
