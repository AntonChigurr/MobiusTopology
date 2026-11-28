import MobiusTopology.SequentialTriangleFamilies

/-!
# Three-Vertex Dual Faces as Two-Edge Paths

Classification of dual triangles in the triangle-free Mobius ladder.
Original statements and proof bodies are preserved verbatim.
-/

namespace MobiusTopology

/-- A three-vertex dual face contains
    at least two graph edges. -/
theorem dual_three_has_two_edges
    (n : ℕ)
    (a b c : Vertex n)
    (hab : a ≠ b)
    (hbc : b ≠ c)
    (hac : a ≠ c)
    (hdual :
      IsDualFace n
        ({a, b, c} : Set (Vertex n))) :
    (Adjacent n a b ∧ Adjacent n a c) ∨
    (Adjacent n a b ∧ Adjacent n b c) ∨
    (Adjacent n a c ∧ Adjacent n b c) := by
  have hnot :
      ¬ IsDisconnectedTriple n a b c := by
    intro hdisc
    have hforbid :=
      (dualFace_iff_no_disconnected_triple
        n ({a, b, c} : Set (Vertex n))).mp hdual
    exact (hforbid a b c hdisc) (by simp)
  unfold IsDisconnectedTriple at hnot
  tauto

#check dual_three_has_two_edges

/-- Three distinct vertices do not form
    a disconnected triple iff at least
    two of their three possible edges exist. -/
theorem not_disconnected_triple_iff_two_edges
    (n : ℕ)
    (a b c : Vertex n)
    (hab : a ≠ b)
    (hbc : b ≠ c)
    (hac : a ≠ c) :
    ¬ IsDisconnectedTriple n a b c ↔
      (Adjacent n a b ∧ Adjacent n a c) ∨
      (Adjacent n a b ∧ Adjacent n b c) ∨
      (Adjacent n a c ∧ Adjacent n b c) := by
  unfold IsDisconnectedTriple
  tauto

#check not_disconnected_triple_iff_two_edges

/-- The Mobius ladder has no triangles
    when n is at least four. -/
theorem mobius_no_three_cycles
    (n : ℕ) (hn : n ≥ 4)
    (a b c : Vertex n)
    (hab : Adjacent n a b)
    (hbc : Adjacent n b c)
    (hca : Adjacent n c a) :
    False := by
  have ha : a.val < 2 * n := a.isLt
  have hb : b.val < 2 * n := b.isLt
  have hc : c.val < 2 * n := c.isLt
  unfold Adjacent at hab hbc hca
  omega

#check mobius_no_three_cycles

/-- Every three-vertex dual face has
    exactly two of the three possible edges. -/
theorem dual_three_exactly_two_edges
    (n : ℕ) (hn : n ≥ 4)
    (a b c : Vertex n)
    (hab : a ≠ b)
    (hbc : b ≠ c)
    (hac : a ≠ c)
    (hdual :
      IsDualFace n
        ({a, b, c} : Set (Vertex n))) :
    (Adjacent n a b ∧
     Adjacent n a c ∧
     ¬ Adjacent n b c) ∨
    (Adjacent n a b ∧
     Adjacent n b c ∧
     ¬ Adjacent n a c) ∨
    (Adjacent n a c ∧
     Adjacent n b c ∧
     ¬ Adjacent n a b) := by
  have hsymm
      (x y : Vertex n)
      (hxy : Adjacent n x y) :
      Adjacent n y x := by
    unfold Adjacent at hxy ⊢
    tauto
  have htwo :=
    dual_three_has_two_edges
      n a b c hab hbc hac hdual
  have hno :
      ¬ (Adjacent n a b ∧
         Adjacent n b c ∧
         Adjacent n a c) := by
    rintro ⟨hab', hbc', hac'⟩
    exact mobius_no_three_cycles
      n hn a b c hab' hbc'
      (hsymm a c hac')
  tauto

/-- Every three-vertex dual face has
    a unique center of its two-edge path. -/
theorem dual_three_unique_center
    (n : ℕ) (hn : n ≥ 4)
    (a b c : Vertex n)
    (hab : a ≠ b)
    (hbc : b ≠ c)
    (hac : a ≠ c)
    (hdual :
      IsDualFace n
        ({a, b, c} : Set (Vertex n))) :
    ∃! x : Vertex n,
      (x = a ∧
        Adjacent n a b ∧
        Adjacent n a c) ∨
      (x = b ∧
        Adjacent n a b ∧
        Adjacent n b c) ∨
      (x = c ∧
        Adjacent n a c ∧
        Adjacent n b c) := by
  rcases dual_three_exactly_two_edges
      n hn a b c hab hbc hac hdual with
    h | h | h
  · rcases h with ⟨hab', hac', hno⟩
    refine ⟨a, Or.inl ⟨rfl, hab', hac'⟩, ?_⟩
    intro x hx
    rcases hx with ha | hb | hc
    · exact ha.1
    · exact False.elim (hno hb.2.2)
    · exact False.elim (hno hc.2.2)
  · rcases h with ⟨hab', hbc', hno⟩
    refine ⟨b, Or.inr (Or.inl
      ⟨rfl, hab', hbc'⟩), ?_⟩
    intro x hx
    rcases hx with ha | hb | hc
    · exact False.elim (hno ha.2.2)
    · exact hb.1
    · exact False.elim (hno hc.2.1)
  · rcases h with ⟨hac', hbc', hno⟩
    refine ⟨c, Or.inr (Or.inr
      ⟨rfl, hac', hbc'⟩), ?_⟩
    intro x hx
    rcases hx with ha | hb | hc
    · exact False.elim (hno ha.2.1)
    · exact False.elim (hno hb.2.1)
    · exact hc.1

#check dual_three_unique_center

#check dual_three_exactly_two_edges

end MobiusTopology
