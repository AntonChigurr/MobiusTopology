import MobiusTopology.FourFaceMaximality
/-!
Examples of dual faces in the 8-vertex Mobius topology.
-/

namespace MobiusTopology

/-- The path {0,1,2} is a dual face in M8. -/
theorem path_triple_is_dual_face_M8 :
    IsDualFace 4
      ({(0 : Vertex 4), 1, 2} : Set (Vertex 4)) := by
  apply (dualFace_iff_no_disconnected_triple 4 _).mpr
  intro a b c htrip habc
  obtain ⟨ha, hb, hc⟩ := habc
  simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    simp_all [IsDisconnectedTriple, Adjacent]

/-- The path {0,1,2} cannot be extended to a four-face in M8. -/
theorem path_triple_no_fourth_M8
    (x : Vertex 4)
    (hx0 : x ≠ (0 : Vertex 4))
    (hx1 : x ≠ (1 : Vertex 4))
    (hx2 : x ≠ (2 : Vertex 4)) :
    ¬ IsDualFace 4
      ({(0 : Vertex 4), 1, 2, x} : Set (Vertex 4)) := by
  intro hface
  have h01 : (0 : Vertex 4) ≠ 1 := by decide
  have h02 : (0 : Vertex 4) ≠ 2 := by decide
  have h12 : (1 : Vertex 4) ≠ 2 := by decide
  have h0x : (0 : Vertex 4) ≠ x := Ne.symm hx0
  have h1x : (1 : Vertex 4) ≠ x := Ne.symm hx1
  have h2x : (2 : Vertex 4) ≠ x := Ne.symm hx2
  have hp :=
    (dual_four_face_iff_cycle_pattern
      4 (by omega)
      (0 : Vertex 4) (1 : Vertex 4)
      (2 : Vertex 4) x
      h01 h02 h0x h12 h1x h2x).mp hface
  have h02no :
      ¬ Adjacent 4 (0 : Vertex 4) (2 : Vertex 4) := by
    unfold Adjacent
    decide
  have hxval : x.val ≠ 1 := by
    intro h
    apply hx1
    exact Fin.ext h
  rcases hp with
      ⟨_, _, e2x, e0x⟩
    | ⟨_, _, _, e02⟩
    | ⟨e02, _, _, _⟩
  · fin_cases x <;> simp_all [Adjacent]
  · exact h02no e02
  · exact h02no e02

/-- The path {0,1,2} is a maximal dual face in M8. -/
theorem path_triple_maximal_M8 :
    IsDualFace 4
      ({(0 : Vertex 4), 1, 2} : Set (Vertex 4)) ∧
    ∀ t : Set (Vertex 4),
      IsDualFace 4 t →
      ({(0 : Vertex 4), 1, 2} : Set (Vertex 4)) ⊆ t →
      t = ({(0 : Vertex 4), 1, 2} : Set (Vertex 4)) := by
  constructor
  · exact path_triple_is_dual_face_M8
  · intro t ht hsub
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hnot
      have hx0 : x ≠ (0 : Vertex 4) := by
        intro h
        apply hnot
        simp [h]
      have hx1 : x ≠ (1 : Vertex 4) := by
        intro h
        apply hnot
        simp [h]
      have hx2 : x ≠ (2 : Vertex 4) := by
        intro h
        apply hnot
        simp [h]
      have hsub4 :
          ({(0 : Vertex 4), 1, 2, x} :
            Set (Vertex 4)) ⊆ t := by
        intro y hy
        simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hsub (by simp)
        · exact hsub (by simp)
        · exact hsub (by simp)
        · exact hx
      have hfour :
          IsDualFace 4
            ({(0 : Vertex 4), 1, 2, x} :
              Set (Vertex 4)) :=
        dualFace_downward_closed 4 t _ hsub4 ht
      exact path_triple_no_fourth_M8
        x hx0 hx1 hx2 hfour
    · exact hsub

/-- The maximal path face has exactly three vertices. -/
theorem path_triple_card_three_M8 :
    ({(0 : Vertex 4), 1, 2} :
      Finset (Vertex 4)).card = 3 := by
  decide

/-- D4 has maximal faces of different cardinalities. -/
theorem D4_not_pure_witness :
    ∃ s t : Finset (Vertex 4),
      s.card = 3 ∧
      t.card = 4 ∧
      IsDualFace 4 (s : Set (Vertex 4)) ∧
      IsDualFace 4 (t : Set (Vertex 4)) ∧
      (∀ u : Finset (Vertex 4),
        s ⊆ u →
        IsDualFace 4 (u : Set (Vertex 4)) →
        u = s) ∧
      (∀ u : Finset (Vertex 4),
        t ⊆ u →
        IsDualFace 4 (u : Set (Vertex 4)) →
        u = t) := by
  classical
  let s : Finset (Vertex 4) := {0, 1, 2}
  let t : Finset (Vertex 4) := {0, 1, 4, 5}
  have hs : IsDualFace 4 (s : Set (Vertex 4)) := by
    simpa [s] using path_triple_is_dual_face_M8
  have ht : IsDualFace 4 (t : Set (Vertex 4)) := by
    simpa [t] using square_is_dual_face_M8
  have hscard : s.card = 3 := by
    simp [s]
  have htcard : t.card = 4 := by
    decide
  have hsmax :
      ∀ u : Finset (Vertex 4),
        s ⊆ u →
        IsDualFace 4 (u : Set (Vertex 4)) →
        u = s := by
    intro u hsu hu
    have hsub :
        (s : Set (Vertex 4)) ⊆
        (u : Set (Vertex 4)) := by
      intro x hx
      exact hsu hx
    have heq :
        (u : Set (Vertex 4)) =
        (s : Set (Vertex 4)) := by
      have h :=
        path_triple_maximal_M8.2
          (u : Set (Vertex 4)) hu
      simpa [s] using h (by simpa [s] using hsub)
    exact Finset.coe_injective heq
  have htmax :
      ∀ u : Finset (Vertex 4),
        t ⊆ u →
        IsDualFace 4 (u : Set (Vertex 4)) →
        u = t :=
    (dual_four_face_maximal 4
      (by omega) t ht htcard).2
  exact ⟨s, t, hscard, htcard,
    hs, ht, hsmax, htmax⟩

end MobiusTopology
