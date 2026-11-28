import MobiusTopology.RotatedPathGeometry

/-!
# Survival and compatibility of rotated path collapses

Extracted from `SecondStageCollapses.lean` lines 401-771.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

/-- Every maximal three-vertex dual face
    survives the canonical collapses. -/
theorem maximal_dual_triangle_survives
    (n : ℕ) (hn : n ≥ 4)
    (t : Finset (Vertex n))
    (hcard : t.card = 3)
    (hdual : IsDualFace n (t : Set (Vertex n)))
    (hmax :
      ∀ s : Set (Vertex n),
        IsDualFace n s →
        (t : Set (Vertex n)) ⊆ s →
        s = (t : Set (Vertex n))) :
    t ∈ survivingTriangles n hn := by
  classical
  have hnot :
      ∀ i : Fin n, t ≠ triangleAt n hn i := by
    intro i heq
    have hsub :
        (t : Set (Vertex n)) ⊆
          (squareAt n hn i : Set (Vertex n)) := by
      intro v hv
      have hv' : v ∈ t := hv
      have htri : v ∈ triangleAt n hn i := by
        simpa only [heq] using hv'
      exact triangleAt_subset_squareAt
        n hn i htri
    have hsq :
        IsDualFace n
          (squareAt n hn i : Set (Vertex n)) :=
      squareAt_is_dual_face n hn i
    have heqset :=
      hmax
        (squareAt n hn i : Set (Vertex n))
        hsq hsub
    have heqfin :
        squareAt n hn i = t :=
      Finset.coe_inj.mp heqset
    have hc :
        (squareAt n hn i).card = t.card :=
      congrArg Finset.card heqfin
    rw [squareAt_card_four n hn i, hcard] at hc
    omega
  have hface :
      (stageComplex n hn n).IsFace
        (t : Set (Vertex n)) :=
    (final_stage_triangle_iff_finset
      n hn t hcard).2 ⟨hdual, hnot⟩
  exact
    (mem_survivingTriangles_iff n hn t).2
      ⟨hcard, hface⟩

/-- Rotation preserves maximal dual faces. -/
theorem maximal_dual_face_rotated
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (S : Set (Vertex n))
    (hS : IsDualFace n S)
    (hmax :
      ∀ T : Set (Vertex n),
        IsDualFace n T →
        S ⊆ T → T = S) :
    IsDualFace n
      ((squareRotation n hn i) '' S) ∧
    ∀ T : Set (Vertex n),
      IsDualFace n T →
      ((squareRotation n hn i) '' S) ⊆ T →
      T = ((squareRotation n hn i) '' S) := by
  let R : Equiv.Perm (Vertex n) :=
    squareRotation n hn i
  constructor
  · exact
      (squareRotation_dual_face_iff
        n hn i S).mp hS
  · intro T hT hsub
    have himage :
        R '' (R ⁻¹' T) = T := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        refine
          ⟨R.symm y, ?_, R.apply_symm_apply y⟩
        change R (R.symm y) ∈ T
        rw [R.apply_symm_apply y]
        exact hy
    have hpredual :
        IsDualFace n (R ⁻¹' T) := by
      apply
        (squareRotation_dual_face_iff
          n hn i (R ⁻¹' T)).2
      change IsDualFace n
        (R '' (R ⁻¹' T))
      simpa only [himage] using hT
    have hpresub :
        S ⊆ R ⁻¹' T := by
      intro x hx
      exact hsub ⟨x, hx, rfl⟩
    have hpre_eq :
        R ⁻¹' T = S :=
      hmax _ hpredual hpresub
    calc
      T = R '' (R ⁻¹' T) := himage.symm
      _ = R '' S :=
        congrArg
          (fun U : Set (Vertex n) => R '' U)
          hpre_eq

/-- Every rotated copy of the path {0,1,2}
    survives the first collapse sequence. -/
theorem rotated_path_triangle_survives
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    ({squareRotation n hn i
        (⟨0, by omega⟩ : Vertex n),
      squareRotation n hn i
        (⟨1, by omega⟩ : Vertex n),
      squareRotation n hn i
        (⟨2, by omega⟩ : Vertex n)}
      : Finset (Vertex n)) ∈
        survivingTriangles n hn := by
  classical
  let R : Equiv.Perm (Vertex n) :=
    squareRotation n hn i
  let s : Finset (Vertex n) :=
    {(⟨0, by omega⟩ : Vertex n),
     (⟨1, by omega⟩ : Vertex n),
     (⟨2, by omega⟩ : Vertex n)}
  let t : Finset (Vertex n) := s.image R
  have hbase :
      IsDualFace n (s : Set (Vertex n)) ∧
      ∀ U : Set (Vertex n),
        IsDualFace n U →
        (s : Set (Vertex n)) ⊆ U →
        U = (s : Set (Vertex n)) := by
    simpa [s] using
      (path_triple_maximal_general n hn)
  have hrot :=
    maximal_dual_face_rotated
      n hn i (s : Set (Vertex n))
      hbase.1 hbase.2
  have htset :
      (t : Set (Vertex n)) =
        R '' (s : Set (Vertex n)) := by
    simp [t]
  have hcard : t.card = 3 := by
    change (s.image R).card = 3
    rw [Finset.card_image_of_injective
      s R.injective]
    simp [s]
  have hdual :
      IsDualFace n (t : Set (Vertex n)) := by
    rw [htset]
    exact hrot.1
  have hmax :
      ∀ U : Set (Vertex n),
        IsDualFace n U →
        (t : Set (Vertex n)) ⊆ U →
        U = (t : Set (Vertex n)) := by
    intro U hU hsub
    rw [htset] at hsub ⊢
    exact hrot.2 U hU hsub
  have hsurv :
      t ∈ survivingTriangles n hn :=
    maximal_dual_triangle_survives
      n hn t hcard hdual hmax
  change s.image R ∈
    survivingTriangles n hn at hsurv
  simpa [s, R] using hsurv

/-- Every rotated path triangle admits
    an elementary collapse along its
    nonadjacent endpoint pair. -/
theorem rotated_path_elementary_collapse_pair
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    IsElementaryCollapsePair n
      (stageComplex n hn n)
      ({squareRotation n hn i
          (⟨0, by omega⟩ : Vertex n),
        squareRotation n hn i
          (⟨2, by omega⟩ : Vertex n)}
        : Finset (Vertex n))
      ({squareRotation n hn i
          (⟨0, by omega⟩ : Vertex n),
        squareRotation n hn i
          (⟨2, by omega⟩ : Vertex n),
        squareRotation n hn i
          (⟨1, by omega⟩ : Vertex n)}
        : Finset (Vertex n)) := by
  classical
  let R := squareRotation n hn i
  let a : Vertex n :=
    R (⟨0, by omega⟩ : Vertex n)
  let b : Vertex n :=
    R (⟨2, by omega⟩ : Vertex n)
  let c : Vertex n :=
    R (⟨1, by omega⟩ : Vertex n)
  have hab : a ≠ b := by
    intro h
    have hbase :
        (⟨0, by omega⟩ : Vertex n) =
          (⟨2, by omega⟩ : Vertex n) :=
      R.injective h
    have hv : (0 : Nat) = 2 := by
      simpa using congrArg Fin.val hbase
    omega
  have he :
      ({a, b} : Finset (Vertex n)).card = 2 := by
    simp [hab]
  have hsurv :
      ({a, c, b} : Finset (Vertex n)) ∈
        survivingTriangles n hn := by
    exact rotated_path_triangle_survives n hn i
  have htmem :
      ({a, b, c} : Finset (Vertex n)) ∈
        survivingTriangles n hn := by
    have heq :
        ({a, b, c} : Finset (Vertex n)) =
          {a, c, b} := by
      ext x
      simp only [Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    rw [heq]
    exact hsurv
  have htcard :
      ({a, b, c} : Finset (Vertex n)).card = 3 :=
    ((mem_survivingTriangles_iff
      n hn _).mp htmem).1
  have htface :
      (stageComplex n hn n).IsFace
        (({a, b, c} : Finset (Vertex n))
          : Set (Vertex n)) :=
    ((mem_survivingTriangles_iff
      n hn _).mp htmem).2
  have hesub :
      ({a, b} : Finset (Vertex n)) ⊆
        ({a, b, c} : Finset (Vertex n)) := by
    intro x hx
    simp only [Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    tauto
  have hunique :
      ∀ u ∈ survivingTriangles n hn,
        ({a, b} : Finset (Vertex n)) ⊆ u →
        u = ({a, b, c} : Finset (Vertex n)) := by
    intro u hu heu
    have ha : a ∈ u :=
      heu (by simp)
    have hb : b ∈ u :=
      heu (by simp)
    have h :=
      rotated_surviving_triangle_unique
        n hn i u hu ha hb
    change
      u = ({a, b, c} : Finset (Vertex n))
      at h
    exact h
  exact
    finalStage_free_edge_of_unique_triangle
      n hn
      ({a, b} : Finset (Vertex n))
      ({a, b, c} : Finset (Vertex n))
      he htcard htface hesub hunique

/-- An elementary collapse pair remains valid
    after removing a different collapse pair,
    provided neither of its faces is removed. -/
theorem elementary_pair_survives_other_collapse
    (n : ℕ)
    (K : CutComplex n)
    (e t e' t' : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K e t)
    (hp' : IsElementaryCollapsePair n K e' t')
    (hee : e ≠ e')
    (het : e ≠ t')
    (hte : t ≠ e')
    (htt : t ≠ t') :
    IsElementaryCollapsePair n
      (collapsedComplex n K e' t' hp') e t := by
  classical
  rcases hp with
    ⟨heface, htface, hnonempty,
     hproper, hcard, hunique⟩
  unfold IsElementaryCollapsePair
  refine ⟨?_, ?_, hnonempty,
    hproper, hcard, ?_⟩
  · change
      K.IsFace (e : Set (Vertex n)) ∧
      (e : Set (Vertex n)) ≠
        (e' : Set (Vertex n)) ∧
      (e : Set (Vertex n)) ≠
        (t' : Set (Vertex n))
    refine ⟨heface, ?_, ?_⟩
    · intro h
      exact hee (Finset.coe_inj.mp h)
    · intro h
      exact het (Finset.coe_inj.mp h)
  · change
      K.IsFace (t : Set (Vertex n)) ∧
      (t : Set (Vertex n)) ≠
        (e' : Set (Vertex n)) ∧
      (t : Set (Vertex n)) ≠
        (t' : Set (Vertex n))
    refine ⟨htface, ?_, ?_⟩
    · intro h
      exact hte (Finset.coe_inj.mp h)
    · intro h
      exact htt (Finset.coe_inj.mp h)
  · intro ρ hρ hsub
    have hρK : K.IsFace ρ := by
      change
        K.IsFace ρ ∧
        ρ ≠ (e' : Set (Vertex n)) ∧
        ρ ≠ (t' : Set (Vertex n))
        at hρ
      exact hρ.1
    exact hunique ρ hρK hsub

/-- Two distinct edge-triangle collapse pairs
    are compatible whenever their triangles
    are different. -/
theorem edge_triangle_pairs_compatible
    (n : ℕ)
    (K : CutComplex n)
    (e t e' t' : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K e t)
    (hp' : IsElementaryCollapsePair n K e' t')
    (he : e.card = 2)
    (ht : t.card = 3)
    (he' : e'.card = 2)
    (ht' : t'.card = 3)
    (htt : t ≠ t') :
    IsElementaryCollapsePair n
      (collapsedComplex n K e' t' hp') e t := by
  classical
  have het : e ≠ t' := by
    intro h
    have hc := congrArg Finset.card h
    omega
  have hte : t ≠ e' := by
    intro h
    have hc := congrArg Finset.card h
    omega
  have hee : e ≠ e' := by
    intro h
    have hsub' : e' ⊆ t' :=
      hp'.2.2.2.1.subset
    have hsub : e ⊆ t' := by
      simpa [h] using hsub'
    have hsubSet :
        (e : Set (Vertex n)) ⊆
          (t' : Set (Vertex n)) := by
      intro x hx
      exact hsub hx
    have hface :
        K.IsFace (t' : Set (Vertex n)) :=
      hp'.2.1
    rcases
        hp.2.2.2.2.2
          (t' : Set (Vertex n))
          hface hsubSet with h1 | h2
    · exact het (Finset.coe_inj.mp h1.symm)
    · exact htt (Finset.coe_inj.mp h2.symm)
  exact
    elementary_pair_survives_other_collapse
      n K e t e' t'
      hp hp'
      hee het hte htt

end MobiusTopology
