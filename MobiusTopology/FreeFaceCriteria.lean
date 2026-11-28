import MobiusTopology.DualFaceCounts

/-!
# Free face and triangle-removal criteria

Extracted from `SecondStageCollapses.lean` lines 18-145.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

theorem finalStage_free_edge_of_unique_triangle
    (n : ℕ) (hn : n ≥ 4)
    (e t : Finset (Vertex n))
    (he : e.card = 2)
    (ht : t.card = 3)
    (htface :
      (stageComplex n hn n).IsFace
        (t : Set (Vertex n)))
    (hesub : e ⊆ t)
    (hunique :
      ∀ u ∈ survivingTriangles n hn,
        e ⊆ u → u = t) :
    IsElementaryCollapsePair n
      (stageComplex n hn n) e t := by
  classical
  have hne : e ≠ t := by
    intro h
    have hc := congrArg Finset.card h
    omega
  have hproper : e ⊂ t :=
    ssubset_of_subset_of_ne hesub hne
  have hfacee :
      (stageComplex n hn n).IsFace
        (e : Set (Vertex n)) :=
    (stageComplex n hn n).downward_closed
      (t : Set (Vertex n))
      (e : Set (Vertex n))
      (by
        intro x hx
        exact hesub hx)
      htface
  refine ⟨hfacee, htface,
    Finset.card_pos.mp (by omega),
    hproper, (by omega), ?_⟩
  intro ρ hρ hρe
  by_cases hρeq :
      ρ = (e : Set (Vertex n))
  · exact Or.inl hρeq
  · right
    let u : Finset (Vertex n) :=
      Finset.univ.filter (fun x => x ∈ ρ)
    have hu_set :
        (u : Set (Vertex n)) = ρ := by
      ext x
      simp [u]
    have hρu :
        (stageComplex n hn n).IsFace
          (u : Set (Vertex n)) := by
      rw [hu_set]
      exact hρ
    have heu : e ⊆ u := by
      intro x hx
      have hxρ : x ∈ ρ := hρe hx
      simp [u, hxρ]
    have hle : u.card ≤ 3 :=
      final_stage_card_le_three n hn u hρu
    have hge : 2 ≤ u.card := by
      have hc := Finset.card_le_card heu
      omega
    have hu3 : u.card = 3 := by
      by_contra hnot
      have h2 : u.card = 2 := by omega
      have heq : e = u :=
        Finset.eq_of_subset_of_card_le
          heu (by omega)
      apply hρeq
      calc
        ρ = (u : Set (Vertex n)) := hu_set.symm
        _ = (e : Set (Vertex n)) := by rw [← heq]
    have hu_mem :
        u ∈ survivingTriangles n hn :=
      (mem_survivingTriangles_iff n hn u).2
        ⟨hu3, hρu⟩
    have hu_t : u = t :=
      hunique u hu_mem heu
    calc
      ρ = (u : Set (Vertex n)) := hu_set.symm
      _ = (t : Set (Vertex n)) :=
        congrArg
          (fun s : Finset (Vertex n) =>
            (s : Set (Vertex n))) hu_t

/-- An elementary collapse removes its
    selected triangle from the complex. -/
theorem collapse_removes_triangle
    (n : ℕ)
    (K : CutComplex n)
    (e t : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K e t) :
    ¬ (collapsedComplex n K e t hp).IsFace
        (t : Set (Vertex n)) := by
  intro h
  change
    K.IsFace (t : Set (Vertex n)) ∧
    (t : Set (Vertex n)) ≠
      (e : Set (Vertex n)) ∧
    (t : Set (Vertex n)) ≠
      (t : Set (Vertex n)) at h
  exact h.2.2 rfl

/-- Every other three-vertex face survives
    an elementary edge-triangle collapse. -/
theorem collapse_preserves_other_triangles
    (n : ℕ)
    (K : CutComplex n)
    (e t u : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K e t)
    (he : e.card = 2)
    (hu3 : u.card = 3)
    (hu : K.IsFace (u : Set (Vertex n)))
    (hut : u ≠ t) :
    (collapsedComplex n K e t hp).IsFace
      (u : Set (Vertex n)) := by
  change
    K.IsFace (u : Set (Vertex n)) ∧
    (u : Set (Vertex n)) ≠
      (e : Set (Vertex n)) ∧
    (u : Set (Vertex n)) ≠
      (t : Set (Vertex n))
  refine ⟨hu, ?_, ?_⟩
  · intro h
    have hcard : u.card = e.card :=
      congrArg Finset.card
        (Finset.coe_inj.mp h)
    omega
  · intro h
    exact hut (Finset.coe_inj.mp h)

end MobiusTopology
