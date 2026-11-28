import MobiusTopology.CanonicalSquareGeometry

/-!
# Rotation invariance of adjacency and dual faces

Original declarations and proofs from `SquareFamilies.lean`.
-/

namespace MobiusTopology

/-- Rotation preserves and reflects every fixed
    additive offset between vertices. -/
theorem squareRotation_offset_iff
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (a b k : Vertex n) :
    b = a + k ↔
      squareRotation n hn i b =
        squareRotation n hn i a + k := by
  have hshift (v : Vertex n) :
      squareRotation n hn i (v + k) =
        squareRotation n hn i v + k := by
    simp only [squareRotation_apply]
    ac_rfl
  constructor
  · intro h
    subst b
    exact hshift a
  · intro h
    apply (squareRotation n hn i).injective
    calc
      squareRotation n hn i b =
          squareRotation n hn i a + k := h
      _ = squareRotation n hn i (a + k) :=
        (hshift a).symm


/-- Adjacency is equivalent to three modular
    offset patterns for every n >= 4. -/
theorem adjacent_iff_offsets
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n) :
    Adjacent n a b ↔
      b = a + (⟨1, by omega⟩ : Vertex n) ∨
      a = b + (⟨1, by omega⟩ : Vertex n) ∨
      b = a + (⟨n, by omega⟩ : Vertex n) := by
  have hOne :
      (⟨1, by omega⟩ : Vertex n).val = 1 := rfl
  have hOpp :
      (⟨n, by omega⟩ : Vertex n).val = n := rfl
  have ha := a.isLt
  have hb := b.isLt
  unfold Adjacent
  simp only [
    Fin.ext_iff,
    Fin.val_add_eq_ite
  ]
  split_ifs <;> omega




/-- Cyclic rotation preserves and reflects
    every edge of the Mobius ladder. -/
theorem squareRotation_adjacent_iff
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (a b : Vertex n) :
    Adjacent n a b ↔
    Adjacent n
      (squareRotation n hn i a)
      (squareRotation n hn i b) := by
  let R := squareRotation n hn i
  let one : Vertex n := ⟨1, by omega⟩
  let opp : Vertex n := ⟨n, by omega⟩
  have h1 :
      (b = a + one) ↔
      (R b = R a + one) :=
    squareRotation_offset_iff n hn i a b one
  have h2 :
      (a = b + one) ↔
      (R a = R b + one) :=
    squareRotation_offset_iff n hn i b a one
  have h3 :
      (b = a + opp) ↔
      (R b = R a + opp) :=
    squareRotation_offset_iff n hn i a b opp
  constructor
  · intro hab
    have h :=
      (adjacent_iff_offsets n hn a b).mp hab
    apply (adjacent_iff_offsets n hn (R a) (R b)).mpr
    rcases h with h | h | h
    · exact Or.inl (h1.mp h)
    · exact Or.inr (Or.inl (h2.mp h))
    · exact Or.inr (Or.inr (h3.mp h))
  · intro hab
    have h :=
      (adjacent_iff_offsets n hn (R a) (R b)).mp hab
    apply (adjacent_iff_offsets n hn a b).mpr
    rcases h with h | h | h
    · exact Or.inl (h1.mpr h)
    · exact Or.inr (Or.inl (h2.mpr h))
    · exact Or.inr (Or.inr (h3.mpr h))

/-- Cyclic rotation preserves and reflects
    disconnected induced triples. -/
theorem squareRotation_disconnected_triple_iff
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (a b c : Vertex n) :
    IsDisconnectedTriple n a b c ↔
    IsDisconnectedTriple n
      (squareRotation n hn i a)
      (squareRotation n hn i b)
      (squareRotation n hn i c) := by
  let R := squareRotation n hn i
  have heq (u v : Vertex n) :
      (R u ≠ R v) ↔ (u ≠ v) := by
    constructor
    · intro h huv
      exact h (congrArg (fun x => R x) huv)
    · intro h hR
      exact h (R.injective hR)
  have hadj (u v : Vertex n) :
      (¬ Adjacent n (R u) (R v)) ↔
      (¬ Adjacent n u v) := by
    constructor
    · intro h ha
      exact h
        ((squareRotation_adjacent_iff
          n hn i u v).mp ha)
    · intro h hR
      exact h
        ((squareRotation_adjacent_iff
          n hn i u v).mpr hR)
  change IsDisconnectedTriple n a b c ↔
    IsDisconnectedTriple n (R a) (R b) (R c)
  unfold IsDisconnectedTriple
  simp only [
    heq a b,
    heq b c,
    heq a c,
    hadj a b,
    hadj a c,
    hadj b c
  ]

/-- Membership in a rotated set is equivalent
    to membership in the original set. -/
theorem squareRotation_image_mem_iff
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (S : Set (Vertex n))
    (v : Vertex n) :
    squareRotation n hn i v ∈
      (squareRotation n hn i) '' S ↔
    v ∈ S := by
  constructor
  · rintro ⟨w, hw, hRw⟩
    have hwv : w = v :=
      (squareRotation n hn i).injective hRw
    simpa [hwv] using hw
  · intro hv
    exact ⟨v, hv, rfl⟩

/-- Cyclic rotation preserves and reflects
    every face of the Alexander dual complex. -/
theorem squareRotation_dual_face_iff
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (S : Set (Vertex n)) :
    IsDualFace n S ↔
    IsDualFace n ((squareRotation n hn i) '' S) := by
  let R := squareRotation n hn i
  change IsDualFace n S ↔ IsDualFace n (R '' S)
  constructor
  · intro hS
    apply (dualFace_iff_no_disconnected_triple
      n (R '' S)).mpr
    intro a b c hdisc hmem
    let x : Vertex n := R.symm a
    let y : Vertex n := R.symm b
    let z : Vertex n := R.symm c
    have hRx : R x = a := R.apply_symm_apply a
    have hRy : R y = b := R.apply_symm_apply b
    have hRz : R z = c := R.apply_symm_apply c
    have hdiscR :
        IsDisconnectedTriple n
          (R x) (R y) (R z) := by
      simpa only [hRx, hRy, hRz] using hdisc
    have hdiscXYZ :
        IsDisconnectedTriple n x y z :=
      (squareRotation_disconnected_triple_iff
        n hn i x y z).mpr hdiscR
    have hxS : x ∈ S := by
      have hxmem : R x ∈ R '' S := by
        simpa only [hRx] using hmem.1
      exact (squareRotation_image_mem_iff n hn i S x).mp hxmem
    have hyS : y ∈ S := by
      have hymem : R y ∈ R '' S := by
        simpa only [hRy] using hmem.2.1
      exact (squareRotation_image_mem_iff n hn i S y).mp hymem
    have hzS : z ∈ S := by
      have hzmem : R z ∈ R '' S := by
        simpa only [hRz] using hmem.2.2
      exact (squareRotation_image_mem_iff n hn i S z).mp hzmem
    exact
      ((dualFace_iff_no_disconnected_triple
        n S).mp hS)
        x y z hdiscXYZ ⟨hxS, hyS, hzS⟩
  · intro hRS
    apply (dualFace_iff_no_disconnected_triple
      n S).mpr
    intro a b c hdisc hmem
    have hdiscR :
        IsDisconnectedTriple n
          (R a) (R b) (R c) :=
      (squareRotation_disconnected_triple_iff
        n hn i a b c).mp hdisc
    have hmemR :
        R a ∈ R '' S ∧
        R b ∈ R '' S ∧
        R c ∈ R '' S := by
      exact
        ⟨⟨a, hmem.1, rfl⟩,
         ⟨b, hmem.2.1, rfl⟩,
         ⟨c, hmem.2.2, rfl⟩⟩
    exact
      ((dualFace_iff_no_disconnected_triple
        n (R '' S)).mp hRS)
        (R a) (R b) (R c)
        hdiscR hmemR

/-- Rotating a vertex indexed by k produces
    the vertex indexed by i + k modulo 2*n. -/
theorem squareRotation_index_vertex
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (k : ℕ) :
    squareRotation n hn i
      (squareIndexVertex n hn k) =
    squareIndexVertex n hn (i.val + k) := by
  rw [squareRotation_apply]
  apply Fin.ext
  simp [squareIndexVertex, Fin.val_add,
        Nat.add_mod, Nat.add_comm]

/-- Rotating the canonical triangle gives
    the i-th triangle in the square family. -/
theorem squareRotation_triangle_image
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (({squareIndexVertex n hn 0,
       squareIndexVertex n hn 1,
       squareIndexVertex n hn (n + 1)}
       : Finset (Vertex n)).image
         (squareRotation n hn i)) =
    triangleAt n hn i := by
  simp [triangleAt,
        squareRotation_index_vertex,
        Nat.add_assoc]

/-- Rotating the canonical square gives
    the i-th square in the family. -/
theorem squareRotation_square_image
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (({squareIndexVertex n hn 0,
       squareIndexVertex n hn 1,
       squareIndexVertex n hn (n + 1),
       squareIndexVertex n hn n}
       : Finset (Vertex n)).image
         (squareRotation n hn i)) =
    squareAt n hn i := by
  simp [squareAt,
        squareRotation_index_vertex,
        Nat.add_assoc]

/-- Rotation preserves dual faces represented
    by finite vertex sets. -/
theorem squareRotation_finset_dual_face_iff
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (s : Finset (Vertex n)) :
    IsDualFace n (s : Set (Vertex n)) ↔
    IsDualFace n
      ((s.image (squareRotation n hn i)) :
        Set (Vertex n)) := by
  simpa only [Finset.coe_image] using
    (squareRotation_dual_face_iff
      n hn i (s : Set (Vertex n)))

end MobiusTopology
