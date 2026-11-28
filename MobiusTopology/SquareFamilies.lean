import MobiusTopology.Collapses

/-!
# Canonical Square Families

Indexing canonical four-cycles and their
triangular subfaces for all n >= 4.
-/

namespace MobiusTopology

/-- A vertex indexed modulo 2*n. -/
def squareIndexVertex
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) : Vertex n :=
  ⟨k % (2 * n), Nat.mod_lt k (by omega)⟩

/-- The i-th canonical square in M_(2n). -/
def squareAt
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {squareIndexVertex n hn i.val,
   squareIndexVertex n hn (i.val + 1),
   squareIndexVertex n hn (i.val + n + 1),
   squareIndexVertex n hn (i.val + n)}

/-- The chosen triangular subface of square i. -/
def triangleAt
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {squareIndexVertex n hn i.val,
   squareIndexVertex n hn (i.val + 1),
   squareIndexVertex n hn (i.val + n + 1)}

/-- The chosen triangle is contained in its square. -/
theorem triangleAt_subset_squareAt
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    triangleAt n hn i ⊆ squareAt n hn i := by
  intro x hx
  simp only [triangleAt,
    Finset.mem_insert,
    Finset.mem_singleton] at hx
  simp only [squareAt,
    Finset.mem_insert,
    Finset.mem_singleton]
  tauto

/-- Rotate the vertices of M_(2n) by i positions. -/
def squareRotation
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    Equiv.Perm (Vertex n) :=
  finCycle (squareIndexVertex n hn i.val)

/-- Every cyclic rotation is a bijection. -/
theorem squareRotation_bijective
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    Function.Bijective (squareRotation n hn i) := by
  exact (squareRotation n hn i).bijective

/-- Rotation adds i modulo 2*n. -/
theorem squareRotation_apply
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (v : Vertex n) :
    squareRotation n hn i v =
      v + squareIndexVertex n hn i.val := by
  simpa only [squareRotation] using
    (finCycle_apply
      (squareIndexVertex n hn i.val) v)

/-- The inverse rotation subtracts i modulo 2*n. -/
theorem squareRotation_symm_apply
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (v : Vertex n) :
    (squareRotation n hn i).symm v =
      v - squareIndexVertex n hn i.val := by
  simpa only [squareRotation] using
    (finCycle_symm_apply
      (squareIndexVertex n hn i.val) v)


/-- Rotation preserves both the cycle step
    and the opposite-vertex step. -/
theorem squareRotation_preserves_steps
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (v : Vertex n) :
    (squareRotation n hn i
        (v + (⟨1, by omega⟩ : Vertex n)) =
      squareRotation n hn i v +
        (⟨1, by omega⟩ : Vertex n)) ∧
    (squareRotation n hn i
        (v + (⟨n, by omega⟩ : Vertex n)) =
      squareRotation n hn i v +
        (⟨n, by omega⟩ : Vertex n)) := by
  constructor
  · simp only [squareRotation_apply]
    ac_rfl
  · simp only [squareRotation_apply]
    ac_rfl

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

/-- The i-th canonical triangle is a dual face
    for every n >= 4 and i < n. -/
theorem triangleAt_is_dual_face
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    IsDualFace n
      ((triangleAt n hn i) : Set (Vertex n)) := by
  let s : Finset (Vertex n) :=
    {squareIndexVertex n hn 0,
     squareIndexVertex n hn 1,
     squareIndexVertex n hn (n + 1)}
  have h0 :
      squareIndexVertex n hn 0 =
        (⟨0, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have h1 :
      squareIndexVertex n hn 1 =
        (⟨1, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hn1 :
      squareIndexVertex n hn (n + 1) =
        (⟨n + 1, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hs :
      IsDualFace n (s : Set (Vertex n)) := by
    simpa [s, h0, h1, hn1] using
      (canonical_triangle_is_dual_face n hn)
  have himage :
      s.image (squareRotation n hn i) =
        triangleAt n hn i := by
    simpa only [s] using
      (squareRotation_triangle_image n hn i)
  have hrot :=
    (squareRotation_finset_dual_face_iff
      n hn i s).mp hs
  rw [himage] at hrot
  exact hrot

/-- Every square in the canonical family
    is a face of the Alexander dual complex. -/
theorem squareAt_is_dual_face
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    IsDualFace n
      ((squareAt n hn i) : Set (Vertex n)) := by
  let s : Finset (Vertex n) :=
    {squareIndexVertex n hn 0,
     squareIndexVertex n hn 1,
     squareIndexVertex n hn (n + 1),
     squareIndexVertex n hn n}
  have h0 :
      squareIndexVertex n hn 0 =
        (⟨0, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have h1 :
      squareIndexVertex n hn 1 =
        (⟨1, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hn1 :
      squareIndexVertex n hn (n + 1) =
        (⟨n + 1, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hnV :
      squareIndexVertex n hn n =
        (⟨n, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change n % (2 * n) = n
    exact Nat.mod_eq_of_lt (by omega)
  have hs :
      IsDualFace n (s : Set (Vertex n)) := by
    simpa [s, h0, h1, hn1, hnV] using
      (canonical_square_is_dual_face n hn)
  have himage :
      s.image (squareRotation n hn i) =
        squareAt n hn i := by
    simpa only [s] using
      (squareRotation_square_image n hn i)
  have hrot :=
    (squareRotation_finset_dual_face_iff
      n hn i s).mp hs
  rw [himage] at hrot
  exact hrot

/-- A rotation preserves strict inclusion
    and a one-vertex cardinality difference. -/
theorem squareRotation_preserves_card_step
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (s t : Finset (Vertex n))
    (h : s ⊂ t ∧ t.card = s.card + 1) :
    (s.image (squareRotation n hn i)) ⊂
      (t.image (squareRotation n hn i)) ∧
    (t.image (squareRotation n hn i)).card =
      (s.image (squareRotation n hn i)).card + 1 := by
  let R := squareRotation n hn i
  have hR : Function.Injective R := R.injective
  constructor
  · exact (Finset.image_ssubset_image hR).mpr h.1
  · rw [Finset.card_image_of_injective t hR,
        Finset.card_image_of_injective s hR]
    exact h.2

/-- Every indexed triangle is a proper
    codimension-one face of its square. -/
theorem triangleAt_squareAt_card_step
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    triangleAt n hn i ⊂ squareAt n hn i ∧
    (squareAt n hn i).card =
      (triangleAt n hn i).card + 1 := by
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨n + 1, by omega⟩
  let d : Vertex n := ⟨n, by omega⟩
  let σ : Finset (Vertex n) := {a, b, c}
  let τ : Finset (Vertex n) := insert d σ
  have hstep :=
    canonical_triangle_square_card_step n hn
  change σ ⊂ τ ∧
    τ.card = σ.card + 1 at hstep
  have h0 :
      squareIndexVertex n hn 0 = a := by
    apply Fin.ext
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have h1 :
      squareIndexVertex n hn 1 = b := by
    apply Fin.ext
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hn1 :
      squareIndexVertex n hn (n + 1) = c := by
    apply Fin.ext
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hnV :
      squareIndexVertex n hn n = d := by
    apply Fin.ext
    change n % (2 * n) = n
    exact Nat.mod_eq_of_lt (by omega)
  have hσ :
      σ.image (squareRotation n hn i) =
        triangleAt n hn i := by
    simpa only [σ, h0, h1, hn1] using
      (squareRotation_triangle_image n hn i)
  have ht :
      τ = ({a, b, c, d} :
        Finset (Vertex n)) := by
    ext v
    simp [τ, σ]
    tauto
  have hτ :
      τ.image (squareRotation n hn i) =
        squareAt n hn i := by
    rw [ht]
    simpa only [h0, h1, hn1, hnV] using
      (squareRotation_square_image n hn i)
  obtain ⟨hproper, hcard⟩ :=
    squareRotation_preserves_card_step
      n hn i σ τ hstep
  simpa only [hσ, hτ] using
    (And.intro hproper hcard)

/-- Rotation preserves the uniqueness of
    the cofaces of a given dual face. -/
theorem squareRotation_unique_coface
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (s t : Set (Vertex n))
    (hunique :
      ∀ ρ : Set (Vertex n),
        IsDualFace n ρ →
        s ⊆ ρ →
        ρ = s ∨ ρ = t) :
    ∀ ρ : Set (Vertex n),
      IsDualFace n ρ →
      ((squareRotation n hn i) '' s) ⊆ ρ →
      ρ = ((squareRotation n hn i) '' s) ∨
      ρ = ((squareRotation n hn i) '' t) := by
  let R := squareRotation n hn i
  change ∀ ρ : Set (Vertex n),
    IsDualFace n ρ →
    (R '' s) ⊆ ρ →
    ρ = R '' s ∨ ρ = R '' t
  intro ρ hρ hsub
  let pre : Set (Vertex n) :=
    {v | R v ∈ ρ}
  have hpre_image : R '' pre = ρ := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hv
      refine ⟨R.symm v, ?_, R.apply_symm_apply v⟩
      change R (R.symm v) ∈ ρ
      simpa using hv
  have hpre : IsDualFace n pre := by
    apply (squareRotation_dual_face_iff
      n hn i pre).mpr
    change IsDualFace n (R '' pre)
    rw [hpre_image]
    exact hρ
  have hs : s ⊆ pre := by
    intro v hv
    change R v ∈ ρ
    apply hsub
    exact ⟨v, hv, rfl⟩
  rcases hunique pre hpre hs with h | h
  · left
    calc
      ρ = R '' pre := hpre_image.symm
      _ = R '' s := by rw [h]
  · right
    calc
      ρ = R '' pre := hpre_image.symm
      _ = R '' t := by rw [h]

/-- Every rotated canonical pair has
    the unique-coface property. -/
theorem rotated_canonical_unique_coface
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    let σ : Finset (Vertex n) :=
      {(⟨0, by omega⟩ : Vertex n),
       (⟨1, by omega⟩ : Vertex n),
       (⟨n + 1, by omega⟩ : Vertex n)}
    let τ : Finset (Vertex n) :=
      insert (⟨n, by omega⟩ : Vertex n) σ
    ∀ ρ : Set (Vertex n),
      IsDualFace n ρ →
      (squareRotation n hn i) '' (σ : Set (Vertex n)) ⊆ ρ →
      ρ = (squareRotation n hn i) '' (σ : Set (Vertex n)) ∨
      ρ = (squareRotation n hn i) '' (τ : Set (Vertex n)) := by
  let σ : Finset (Vertex n) :=
    {(⟨0, by omega⟩ : Vertex n),
     (⟨1, by omega⟩ : Vertex n),
     (⟨n + 1, by omega⟩ : Vertex n)}
  let τ : Finset (Vertex n) :=
    insert (⟨n, by omega⟩ : Vertex n) σ
  change ∀ ρ : Set (Vertex n),
    IsDualFace n ρ →
    (squareRotation n hn i) '' (σ : Set (Vertex n)) ⊆ ρ →
    ρ = (squareRotation n hn i) '' (σ : Set (Vertex n)) ∨
    ρ = (squareRotation n hn i) '' (τ : Set (Vertex n))
  have hp : IsDualCollapsePair n σ τ :=
    canonical_square_is_collapse_pair n hn
  have hmax :
      ∀ ρ : Set (Vertex n),
        IsDualFace n ρ →
        (σ : Set (Vertex n)) ⊆ ρ →
        ρ = (σ : Set (Vertex n)) ∨
        ρ = (τ : Set (Vertex n)) := by
    change
      IsDualFace n (σ : Set (Vertex n)) ∧
      IsDualFace n (τ : Set (Vertex n)) ∧
      σ.Nonempty ∧
      σ ⊂ τ ∧
      τ.card = σ.card + 1 ∧
      (∀ ρ : Set (Vertex n),
        IsDualFace n ρ →
        (σ : Set (Vertex n)) ⊆ ρ →
        ρ = (σ : Set (Vertex n)) ∨
        ρ = (τ : Set (Vertex n))) at hp
    exact hp.2.2.2.2.2
  exact squareRotation_unique_coface
    n hn i
    (σ : Set (Vertex n))
    (τ : Set (Vertex n))
    hmax

/-- Every indexed triangle has exactly one
    possible strict coface: its indexed square. -/
theorem triangleAt_unique_coface
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    ∀ ρ : Set (Vertex n),
      IsDualFace n ρ →
      ((triangleAt n hn i) : Set (Vertex n)) ⊆ ρ →
      ρ = ((triangleAt n hn i) : Set (Vertex n)) ∨
      ρ = ((squareAt n hn i) : Set (Vertex n)) := by
  let R := squareRotation n hn i
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨n + 1, by omega⟩
  let d : Vertex n := ⟨n, by omega⟩
  let σ : Finset (Vertex n) := {a, b, c}
  let τ : Finset (Vertex n) := insert d σ
  have h0 :
      squareIndexVertex n hn 0 = a := by
    apply Fin.ext
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have h1 :
      squareIndexVertex n hn 1 = b := by
    apply Fin.ext
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hn1 :
      squareIndexVertex n hn (n + 1) = c := by
    apply Fin.ext
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hnV :
      squareIndexVertex n hn n = d := by
    apply Fin.ext
    change n % (2 * n) = n
    exact Nat.mod_eq_of_lt (by omega)
  have hσimage :
      σ.image R = triangleAt n hn i := by
    simpa only [σ, h0, h1, hn1] using
      (squareRotation_triangle_image n hn i)
  have hτset :
      τ = ({a, b, c, d} :
        Finset (Vertex n)) := by
    ext v
    simp [τ, σ] ; tauto
  have hτimage :
      τ.image R = squareAt n hn i := by
    rw [hτset]
    simpa only [h0, h1, hn1, hnV] using
      (squareRotation_square_image n hn i)
  have hsImage :
      R '' (σ : Set (Vertex n)) =
        ((triangleAt n hn i) : Set (Vertex n)) := by
    simpa only [Finset.coe_image] using
      congrArg
        (fun u : Finset (Vertex n) =>
          (u : Set (Vertex n)))
        hσimage
  have htImage :
      R '' (τ : Set (Vertex n)) =
        ((squareAt n hn i) : Set (Vertex n)) := by
    simpa only [Finset.coe_image] using
      congrArg
        (fun u : Finset (Vertex n) =>
          (u : Set (Vertex n)))
        hτimage
  have hUnique :
      ∀ ρ : Set (Vertex n),
        IsDualFace n ρ →
        R '' (σ : Set (Vertex n)) ⊆ ρ →
        ρ = R '' (σ : Set (Vertex n)) ∨
        ρ = R '' (τ : Set (Vertex n)) :=
    rotated_canonical_unique_coface n hn i
  rw [hsImage, htImage] at hUnique
  exact hUnique


/-- Every indexed triangle-square pair is
    a valid collapse pair for all n >= 4. -/
theorem squareAt_is_collapse_pair
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    IsDualCollapsePair n
      (triangleAt n hn i)
      (squareAt n hn i) := by
  let σ : Finset (Vertex n) :=
    triangleAt n hn i
  let τ : Finset (Vertex n) :=
    squareAt n hn i
  change
    IsDualFace n (σ : Set (Vertex n)) ∧
    IsDualFace n (τ : Set (Vertex n)) ∧
    σ.Nonempty ∧
    σ ⊂ τ ∧
    τ.card = σ.card + 1 ∧
    (∀ ρ : Set (Vertex n),
      IsDualFace n ρ →
      (σ : Set (Vertex n)) ⊆ ρ →
      ρ = (σ : Set (Vertex n)) ∨
      ρ = (τ : Set (Vertex n)))
  have hσ :=
    triangleAt_is_dual_face n hn i
  have hτ :=
    squareAt_is_dual_face n hn i
  have hne : σ.Nonempty := by
    refine ⟨squareIndexVertex n hn i.val, ?_⟩
    simp [σ, triangleAt]
  have hstep :=
    triangleAt_squareAt_card_step n hn i
  have hmax :=
    triangleAt_unique_coface n hn i
  exact ⟨hσ, hτ, hne,
    hstep.1, hstep.2, hmax⟩

#check squareAt_is_collapse_pair
#check triangleAt_unique_coface
#check dualFace_iff_no_disconnected_triple
#check squareRotation
#check squareRotation_bijective
#check squareAt
#check triangleAt
#check triangleAt_subset_squareAt

#print axioms squareAt_is_collapse_pair

-- Audit A4: inspect the fundamental definitions.

#print Adjacent

#print IsDualFace

#print IsDualCollapsePair

-- Audit A4.2: inspect underlying definitions.

#print IsCutFace

#print IsElementaryCollapsePair

#print mobiusDualComplex

#print IsDisconnectedTriple

end MobiusTopology
