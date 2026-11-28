import MobiusTopology.SquareRotationInvariance

/-!
# Free triangle-square pairs and their uniqueness

Original declarations and proofs from `SquareFamilies.lean`.
-/

namespace MobiusTopology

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
