import MobiusTopology.SequentialFourCycleClassification

/-!
# Cardinalities and Families of Dual Triangles

Canonical indexed triangles, surviving triangles, and the union formula.
All original theorem statements and proofs are preserved byte for byte.
-/

namespace MobiusTopology

/-- The canonical triangle at index zero
    consists of exactly three vertices. -/
theorem triangleAt_zero_card_three
    (n : ℕ) (hn : n ≥ 4) :
    (triangleAt n hn
      (⟨0, by omega⟩ : Fin n)).card = 3 := by
  have h0 :
      squareIndexVertex n hn 0 =
        (⟨0, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change 0 % (2 * n) = 0
    simp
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
  have h01 :
      (⟨0, by omega⟩ : Vertex n) ≠
      (⟨1, by omega⟩ : Vertex n) := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have h02 :
      (⟨0, by omega⟩ : Vertex n) ≠
      (⟨n + 1, by omega⟩ : Vertex n) := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have h12 :
      (⟨1, by omega⟩ : Vertex n) ≠
      (⟨n + 1, by omega⟩ : Vertex n) := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  simp [triangleAt, h0, h1, hn1,
    h01, h02, h12]

/-- Every canonical indexed triangle
    has exactly three vertices. -/
theorem triangleAt_card_three
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (triangleAt n hn i).card = 3 := by
  calc
    (triangleAt n hn i).card =
        (triangleAt n hn
          (⟨0, by omega⟩ : Fin n)).card :=
      triangleAt_card_eq n hn i
        (⟨0, by omega⟩ : Fin n)
    _ = 3 :=
      triangleAt_zero_card_three n hn

/-- Every canonical indexed square
    has exactly four vertices. -/
theorem squareAt_card_four
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (squareAt n hn i).card = 4 := by
  calc
    (squareAt n hn i).card =
        (triangleAt n hn i).card + 1 :=
      (triangleAt_squareAt_card_step n hn i).2
    _ = 4 := by
      rw [triangleAt_card_three n hn i]

/-- Characterization of surviving three-vertex faces. -/
theorem final_stage_triangle_iff
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n))
    (hcard : s.card = 3) :
    (stageComplex n hn n).IsFace
      (s : Set (Vertex n)) ↔
    IsDualFace n (s : Set (Vertex n)) ∧
    ∀ i : Fin n,
      (s : Set (Vertex n)) ≠
        ((triangleAt n hn i) :
          Set (Vertex n)) := by
  constructor
  · intro hs
    have h :=
      (final_stage_iff n hn
        (s : Set (Vertex n))).mp hs
    exact ⟨h.1, fun i => (h.2 i).1⟩
  · rintro ⟨hdual, htri⟩
    apply (final_stage_iff n hn
      (s : Set (Vertex n))).mpr
    refine ⟨hdual, ?_⟩
    intro i
    constructor
    · exact htri i
    · intro hsq
      have heq :
          s = squareAt n hn i := by
        exact Finset.coe_inj.mp hsq
      have hc :
          (squareAt n hn i).card = 4 :=
        squareAt_card_four n hn i
      rw [heq] at hcard
      omega

#check final_stage_triangle_iff
#check squareAt_card_four
#check triangleAt_card_three
#check triangleAt_zero_card_three

/-- Surviving triangles characterized
    using finite-set equality. -/
theorem final_stage_triangle_iff_finset
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n))
    (hcard : s.card = 3) :
    (stageComplex n hn n).IsFace
      (s : Set (Vertex n)) ↔
    IsDualFace n (s : Set (Vertex n)) ∧
    ∀ i : Fin n,
      s ≠ triangleAt n hn i := by
  constructor
  · intro hs
    rcases (final_stage_triangle_iff n hn s hcard).1 hs with ⟨hdual, hset⟩
    refine ⟨hdual, ?_⟩
    intro i hi
    apply hset i
    simp [hi]
  · rintro ⟨hdual, htri⟩
    apply (final_stage_triangle_iff n hn s hcard).2
    refine ⟨hdual, ?_⟩
    intro i hset
    exact htri i (Finset.coe_inj.mp hset)

#check final_stage_triangle_iff_finset

/-- All surviving three-vertex faces
    of the final stage complex. -/
noncomputable def survivingTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    ((Finset.univ : Finset (Vertex n)).powersetCard 3).filter
      (fun s =>
        IsDualFace n (s : Set (Vertex n)) ∧
        ∀ i : Fin n, s ≠ triangleAt n hn i)

#check survivingTriangles

/-- Membership in survivingTriangles is equivalent
    to being a three-vertex face of the final complex. -/
theorem mem_survivingTriangles_iff
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) :
    s ∈ survivingTriangles n hn ↔
      s.card = 3 ∧
      (stageComplex n hn n).IsFace
        (s : Set (Vertex n)) := by
  classical
  simp only [
    survivingTriangles,
    Finset.mem_filter,
    Finset.mem_powersetCard,
    Finset.subset_univ,
    true_and
  ]
  constructor
  · rintro ⟨hcard, hdual, htri⟩
    exact ⟨hcard,
      (final_stage_triangle_iff_finset
        n hn s hcard).2 ⟨hdual, htri⟩⟩
  · rintro ⟨hcard, hs⟩
    exact ⟨hcard,
      (final_stage_triangle_iff_finset
        n hn s hcard).1 hs⟩

#check mem_survivingTriangles_iff

/-- The family of canonical triangles
    removed by the collapse sequence. -/
noncomputable def canonicalTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  (Finset.univ : Finset (Fin n)).image
    (triangleAt n hn)

/-- There are exactly n distinct
    canonical triangles. -/
theorem canonicalTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (canonicalTriangles n hn).card = n := by
  classical
  have hinj :
      Function.Injective (triangleAt n hn) :=
    triangleAt_injective_of_squareAt_injective
      n hn (squareAt_injective n hn)
  unfold canonicalTriangles
  rw [Finset.card_image_of_injective _ hinj]
  simp

#check canonicalTriangles_card

/-- No canonical removed triangle survives
    in the final complex. -/
theorem survivingTriangles_disjoint_canonicalTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Disjoint
      (survivingTriangles n hn)
      (canonicalTriangles n hn) := by
  classical
  apply Finset.disjoint_left.mpr
  intro s hs hcanon
  change s ∈
    (Finset.univ : Finset (Fin n)).image
      (triangleAt n hn) at hcanon
  obtain ⟨i, _, rfl⟩ :=
    Finset.mem_image.mp hcanon
  have hmem :=
    (mem_survivingTriangles_iff
      n hn (triangleAt n hn i)).mp hs
  have htri :=
    (final_stage_triangle_iff_finset
      n hn (triangleAt n hn i)
      (triangleAt_card_three n hn i)).mp hmem.2
  exact htri.2 i rfl

#check survivingTriangles_disjoint_canonicalTriangles

/-- Every canonical triangle belongs
    to the original dual complex. -/
theorem indexed_triangle_is_dual_face
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    IsDualFace n
      ((triangleAt n hn i) :
        Set (Vertex n)) := by
  have hpair :
      IsElementaryCollapsePair n
        (stageComplex n hn i.val)
        (triangleAt n hn i)
        (squareAt n hn i) :=
    stage_pair_is_collapse_pair
      n hn i.val i.isLt
  have hface :
      (stageComplex n hn i.val).IsFace
        ((triangleAt n hn i) :
          Set (Vertex n)) :=
    hpair.1
  change IsFaceAfterStage n hn i.val
    ((triangleAt n hn i) :
      Set (Vertex n)) at hface
  exact hface.1

/-- All three-vertex faces of the
    original Mobius dual complex. -/
noncomputable def dualTriangles
    (n : ℕ) (_hn : n ≥ 4) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    ((Finset.univ : Finset (Vertex n)).powersetCard 3).filter
      (fun s =>
        IsDualFace n (s : Set (Vertex n)))

/-- Membership characterization
    for original dual triangles. -/
theorem mem_dualTriangles_iff
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n)) :
    s ∈ dualTriangles n hn ↔
      s.card = 3 ∧
      IsDualFace n (s : Set (Vertex n)) := by
  classical
  simp only [
    dualTriangles,
    Finset.mem_filter,
    Finset.mem_powersetCard,
    Finset.subset_univ,
    true_and
  ]

/-- Every original dual triangle either survives
    or belongs to the removed canonical family. -/
theorem dualTriangles_eq_surviving_union_canonical
    (n : ℕ) (hn : n ≥ 4) :
    dualTriangles n hn =
      survivingTriangles n hn ∪
      canonicalTriangles n hn := by
  classical
  ext s
  rw [Finset.mem_union]
  constructor
  · intro hs
    obtain ⟨hcard, hdual⟩ :=
      (mem_dualTriangles_iff n hn s).mp hs
    by_cases hcanon :
        s ∈ canonicalTriangles n hn
    · exact Or.inr hcanon
    · left
      apply (mem_survivingTriangles_iff
        n hn s).mpr
      refine ⟨hcard, ?_⟩
      apply (final_stage_triangle_iff_finset
        n hn s hcard).mpr
      refine ⟨hdual, ?_⟩
      intro i heq
      apply hcanon
      change s ∈
        (Finset.univ : Finset (Fin n)).image
          (triangleAt n hn)
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_univ i, heq.symm⟩
  · intro hs
    rcases hs with hsurv | hcanon
    · obtain ⟨hcard, hstage⟩ :=
        (mem_survivingTriangles_iff
          n hn s).mp hsurv
      have hdual :
          IsDualFace n
            (s : Set (Vertex n)) :=
        ((final_stage_triangle_iff_finset
          n hn s hcard).mp hstage).1
      exact (mem_dualTriangles_iff
        n hn s).mpr ⟨hcard, hdual⟩
    · change s ∈
        (Finset.univ : Finset (Fin n)).image
          (triangleAt n hn) at hcanon
      obtain ⟨i, _, heq⟩ :=
        Finset.mem_image.mp hcanon
      subst s
      exact (mem_dualTriangles_iff
        n hn (triangleAt n hn i)).mpr
          ⟨triangleAt_card_three n hn i,
           indexed_triangle_is_dual_face n hn i⟩

/-- The original dual complex has exactly
    n more three-vertex faces than
    the final collapsed complex. -/
theorem dualTriangles_card_eq_surviving_add
    (n : ℕ) (hn : n ≥ 4) :
    (dualTriangles n hn).card =
      (survivingTriangles n hn).card + n := by
  classical
  rw [dualTriangles_eq_surviving_union_canonical n hn]
  rw [Finset.card_union_of_disjoint
    (survivingTriangles_disjoint_canonicalTriangles n hn)]
  rw [canonicalTriangles_card n hn]

end MobiusTopology
