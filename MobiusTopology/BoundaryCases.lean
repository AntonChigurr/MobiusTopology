import MobiusTopology.TripleFaces
namespace MobiusTopology

/-- No singleton is a maximal dual face for n >= 4. -/
theorem singleton_not_maximal
    (n : ℕ) (hn : n ≥ 4)
    (a : Vertex n) :
    ¬ (∀ t : Set (Vertex n),
      IsDualFace n t →
      ({a} : Set (Vertex n)) ⊆ t →
      t = ({a} : Set (Vertex n))) := by
  intro hmax
  obtain ⟨x, eax, hxa, _⟩ :=
    mobius_neighbor_avoiding n hn a a
  have exa : Adjacent n x a :=
    adjacent_symmetric n a x eax
  have hpath :
      IsDualFace n ({a, x, a} : Set (Vertex n)) :=
    two_edge_path_is_dual_face n a x a eax exa
  have hset :
      ({a, x, a} : Set (Vertex n)) =
      ({a, x} : Set (Vertex n)) := by
    ext y
    simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  have hface :
      IsDualFace n ({a, x} : Set (Vertex n)) := by
    rw [hset] at hpath
    exact hpath
  have hsub :
      ({a} : Set (Vertex n)) ⊆
      ({a, x} : Set (Vertex n)) := by
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    simp
  have heq :=
    hmax ({a, x} : Set (Vertex n)) hface hsub
  have hxmem :
      x ∈ ({a} : Set (Vertex n)) := by
    rw [← heq]
    simp
  have hxeq : x = a := by
    simpa using hxmem
  exact hxa hxeq

/-- The empty set is never a maximal dual face for n >= 4. -/
theorem empty_not_maximal
    (n : ℕ) (hn : n ≥ 4) :
    ¬ (∀ t : Set (Vertex n),
      IsDualFace n t →
      (∅ : Set (Vertex n)) ⊆ t →
      t = (∅ : Set (Vertex n))) := by
  intro hmax
  let s : Set (Vertex n) :=
    {(⟨0, by omega⟩ : Vertex n),
     (⟨1, by omega⟩ : Vertex n),
     (⟨2, by omega⟩ : Vertex n)}
  have hs : IsDualFace n s :=
    path_triple_is_dual_face_general n hn
  have hne : s ≠ (∅ : Set (Vertex n)) := by
    intro he
    have h0 : (⟨0, by omega⟩ : Vertex n) ∈ s := by
      simp [s]
    rw [he] at h0
    simp at h0
  have heq : s = (∅ : Set (Vertex n)) :=
    hmax s hs (by simp)
  exact hne heq


end MobiusTopology
