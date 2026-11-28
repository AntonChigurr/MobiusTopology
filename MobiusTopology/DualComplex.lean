import MobiusTopology.CutComplex
namespace MobiusTopology

/-- A face of the Alexander dual complex. -/
def IsDualFace (n : ℕ)
    (s : Set (Vertex n)) : Prop :=
  ¬ IsCutFace n sᶜ

#check IsDualFace

/-- The Alexander dual is closed under subsets. -/
theorem dualFace_downward_closed
    (n : ℕ) (s t : Set (Vertex n))
    (hts : t ⊆ s)
    (hs : IsDualFace n s) :
    IsDualFace n t := by
  unfold IsDualFace at hs ⊢
  intro ht
  apply hs
  apply cutFace_downward_closed n tᶜ sᶜ
  · intro v hv hvt
    exact hv (hts hvt)
  · exact ht

/-- The empty set belongs to the Alexander dual. -/
theorem empty_is_dual_face (n : ℕ) :
    IsDualFace n (∅ : Set (Vertex n)) := by
  unfold IsDualFace
  simp only [Set.compl_empty]
  intro h
  obtain ⟨a, b, c, htrip, havoid⟩ := h
  have ha := havoid a (Set.mem_univ a)
  exact ha.1 rfl

/-- The Alexander dual complex of the 3-cut complex. -/
def mobiusDualComplex (n : ℕ) : CutComplex n where
  IsFace := IsDualFace n
  empty_face := empty_is_dual_face n
  downward_closed := by
    intro s t hts hs
    exact dualFace_downward_closed n s t hts hs

#check mobiusDualComplex

/-- A dual face contains no disconnected triple. -/
theorem dualFace_iff_no_disconnected_triple
    (n : ℕ) (s : Set (Vertex n)) :
    IsDualFace n s ↔
      ∀ a b c : Vertex n,
        IsDisconnectedTriple n a b c →
        ¬ (a ∈ s ∧ b ∈ s ∧ c ∈ s) := by
  constructor
  · intro hs a b c htrip habc
    apply hs
    refine ⟨a, b, c, htrip, ?_⟩
    intro v hv
    change v ∉ s at hv
    rcases habc with ⟨ha, hb, hc⟩
    constructor
    · intro h
      exact hv (h ▸ ha)
    constructor
    · intro h
      exact hv (h ▸ hb)
    · intro h
      exact hv (h ▸ hc)
  · intro h hcut
    obtain ⟨a, b, c, htrip, havoid⟩ := hcut
    apply h a b c htrip
    constructor
    · by_contra ha
      exact (havoid a ha).1 rfl
    constructor
    · by_contra hb
      exact (havoid b hb).2.1 rfl
    · by_contra hc
      exact (havoid c hc).2.2 rfl

/-- A set containing a disconnected triple is not a dual face. -/
theorem disconnected_triple_not_dual_face
    (n : ℕ) (s : Set (Vertex n))
    (a b c : Vertex n)
    (htrip : IsDisconnectedTriple n a b c)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    ¬ IsDualFace n s := by
  intro hs
  have h := (dualFace_iff_no_disconnected_triple n s).mp hs
  exact h a b c htrip ⟨ha, hb, hc⟩

/-- Every pair of vertices forms a face of the Alexander dual. -/
theorem pair_is_dual_face
    (n : ℕ) (u v : Vertex n) :
    IsDualFace n ({u, v} : Set (Vertex n)) := by
  apply (dualFace_iff_no_disconnected_triple n {u, v}).mpr
  intro a b c htrip habc
  obtain ⟨hab, hbc, hac, _⟩ := htrip
  rcases habc with ⟨ha, hb, hc⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;>
    simp_all

/-- A triple forming a dual face cannot be disconnected. -/
theorem dual_triple_not_disconnected
    (n : ℕ) (a b c : Vertex n)
    (hface : IsDualFace n ({a, b, c} : Set (Vertex n))) :
    ¬ IsDisconnectedTriple n a b c := by
  intro htrip
  apply disconnected_triple_not_dual_face
    n ({a, b, c} : Set (Vertex n))
    a b c htrip
    (by simp) (by simp) (by simp)
  exact hface


/-- The connected triple {0,1,2} belongs to the dual. -/
example :
    IsDualFace 4
      ({(0 : Vertex 4), 1, 2} : Set (Vertex 4)) := by
  apply (dualFace_iff_no_disconnected_triple 4 _).mpr
  intro a b c htrip habc
  obtain ⟨ha, hb, hc⟩ := habc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    simp_all [IsDisconnectedTriple, Adjacent]


/-- The disconnected triple {0,1,3} does not belong to the dual. -/
example :
    ¬ IsDualFace 4
      ({(0 : Vertex 4), 1, 3} : Set (Vertex 4)) := by
  intro hface
  apply (dualFace_iff_no_disconnected_triple 4 _).mp hface
    (0 : Vertex 4) (1 : Vertex 4) (3 : Vertex 4)
  · unfold IsDisconnectedTriple Adjacent
    decide
  · simp

/-- Characterization of three-vertex faces of the Alexander dual. -/
theorem triple_is_dual_face_iff
    (n : ℕ) (a b c : Vertex n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    IsDualFace n ({a, b, c} : Set (Vertex n)) ↔
      ¬ IsDisconnectedTriple n a b c := by
  constructor
  · exact dual_triple_not_disconnected n a b c
  · intro hconn
    apply (dualFace_iff_no_disconnected_triple n _).mpr
    intro x y z htrip hxyz
    obtain ⟨hx, hy, hz⟩ := hxyz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
    have sym_ab : Adjacent n a b ↔ Adjacent n b a :=
      ⟨adjacent_symmetric n a b, adjacent_symmetric n b a⟩
    have sym_ac : Adjacent n a c ↔ Adjacent n c a :=
      ⟨adjacent_symmetric n a c, adjacent_symmetric n c a⟩
    have sym_bc : Adjacent n b c ↔ Adjacent n c b :=
      ⟨adjacent_symmetric n b c, adjacent_symmetric n c b⟩
    rcases hx with rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      simp_all [IsDisconnectedTriple] <;> tauto




end MobiusTopology
