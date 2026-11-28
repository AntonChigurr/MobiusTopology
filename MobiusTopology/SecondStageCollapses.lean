import MobiusTopology.SequentialCollapses

/-!
# Second-stage elementary collapses

Formalization of the collapse sequence
removing the remaining 5n triangles.

The starting complex is:
  stageComplex n hn n

The target is a one-dimensional complex.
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

/-- In a dual triangle, the third vertex
    connects a nonadjacent pair. -/
theorem dual_three_nonedge_common_neighbor
    (n : ℕ) (hn : n ≥ 4)
    (a b c : Vertex n)
    (hab : a ≠ b)
    (hbc : b ≠ c)
    (hac : a ≠ c)
    (hdual :
      IsDualFace n
        ({a, b, c} : Set (Vertex n)))
    (hnot : ¬ Adjacent n a b) :
    Adjacent n a c ∧ Adjacent n b c := by
  rcases dual_three_exactly_two_edges
      n hn a b c hab hbc hac hdual with
    h | h | h
  · exact (hnot h.1).elim
  · exact (hnot h.1).elim
  · exact ⟨h.1, h.2.1⟩

/-- The unique third vertex of a dual triangle
    containing the nonedge {0, 2} is 1. -/
theorem dual_three_zero_two_unique_center
    (n : ℕ) (hn : n ≥ 4)
    (x : Vertex n)
    (hx0 : x ≠ (⟨0, by omega⟩ : Vertex n))
    (hx2 : x ≠ (⟨2, by omega⟩ : Vertex n))
    (hdual :
      IsDualFace n
        ({(⟨0, by omega⟩ : Vertex n),
          (⟨2, by omega⟩ : Vertex n), x}
          : Set (Vertex n))) :
    x = (⟨1, by omega⟩ : Vertex n) := by
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨2, by omega⟩
  change IsDualFace n ({a, b, x} : Set (Vertex n))
    at hdual
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a, b] at hv
    omega
  have hax : a ≠ x := Ne.symm hx0
  have hbx : b ≠ x := Ne.symm hx2
  have hnot : ¬ Adjacent n a b := by
    intro h
    unfold Adjacent at h
    dsimp [a, b] at h
    omega
  have hcommon :=
    dual_three_nonedge_common_neighbor
      n hn a b x hab hbx hax hdual hnot
  exact path_endpoints_common_neighbor
    n hn x hcommon.1 hcommon.2

/-- The rotated endpoints of a length-two path
    have a unique common neighbor. -/
theorem rotated_path_endpoints_common_neighbor
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (x : Vertex n)
    (h0 :
      Adjacent n
        (squareRotation n hn i
          (⟨0, by omega⟩ : Vertex n)) x)
    (h2 :
      Adjacent n
        (squareRotation n hn i
          (⟨2, by omega⟩ : Vertex n)) x) :
    x = squareRotation n hn i
      (⟨1, by omega⟩ : Vertex n) := by
  let R := squareRotation n hn i
  have h0' :
      Adjacent n
        (⟨0, by omega⟩ : Vertex n)
        (R.symm x) := by
    apply (squareRotation_adjacent_iff
      n hn i
      (⟨0, by omega⟩ : Vertex n)
      (R.symm x)).mpr
    change Adjacent n
      (R (⟨0, by omega⟩ : Vertex n))
      (R (R.symm x))
    simpa only [R.apply_symm_apply] using h0
  have h2' :
      Adjacent n
        (⟨2, by omega⟩ : Vertex n)
        (R.symm x) := by
    apply (squareRotation_adjacent_iff
      n hn i
      (⟨2, by omega⟩ : Vertex n)
      (R.symm x)).mpr
    change Adjacent n
      (R (⟨2, by omega⟩ : Vertex n))
      (R (R.symm x))
    simpa only [R.apply_symm_apply] using h2
  have hx :
      R.symm x =
        (⟨1, by omega⟩ : Vertex n) :=
    path_endpoints_common_neighbor
      n hn (R.symm x) h0' h2'
  calc
    x = R (R.symm x) :=
      (R.apply_symm_apply x).symm
    _ = R (⟨1, by omega⟩ : Vertex n) :=
      congrArg R hx

/-- A rotated path has a unique center
    whenever its three vertices form
    a dual triangle. -/
theorem rotated_dual_three_unique_center
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (x : Vertex n)
    (hx0 :
      x ≠ squareRotation n hn i
        (⟨0, by omega⟩ : Vertex n))
    (hx2 :
      x ≠ squareRotation n hn i
        (⟨2, by omega⟩ : Vertex n))
    (hdual :
      IsDualFace n
        ({squareRotation n hn i
            (⟨0, by omega⟩ : Vertex n),
          squareRotation n hn i
            (⟨2, by omega⟩ : Vertex n),
          x} : Set (Vertex n))) :
    x = squareRotation n hn i
      (⟨1, by omega⟩ : Vertex n) := by
  let R := squareRotation n hn i
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨2, by omega⟩
  have hab : R a ≠ R b := by
    intro h
    have hbase : a = b := R.injective h
    have hv := congrArg Fin.val hbase
    dsimp [a, b] at hv
    omega
  have hnot : ¬ Adjacent n (R a) (R b) := by
    intro h
    have hbase : Adjacent n a b :=
      (squareRotation_adjacent_iff
        n hn i a b).mpr h
    unfold Adjacent at hbase
    dsimp [a, b] at hbase
    omega
  have hcommon :
      Adjacent n (R a) x ∧
      Adjacent n (R b) x :=
    dual_three_nonedge_common_neighbor
      n hn (R a) (R b) x
      hab (Ne.symm hx2) (Ne.symm hx0)
      hdual hnot
  exact rotated_path_endpoints_common_neighbor
    n hn i x hcommon.1 hcommon.2

/-- A surviving triangle containing the
    rotated endpoints 0 and 2 is unique. -/
theorem rotated_surviving_triangle_unique
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (u : Finset (Vertex n))
    (hu : u ∈ survivingTriangles n hn)
    (ha :
      squareRotation n hn i
        (⟨0, by omega⟩ : Vertex n) ∈ u)
    (hb :
      squareRotation n hn i
        (⟨2, by omega⟩ : Vertex n) ∈ u) :
    u =
      {squareRotation n hn i
         (⟨0, by omega⟩ : Vertex n),
       squareRotation n hn i
         (⟨2, by omega⟩ : Vertex n),
       squareRotation n hn i
         (⟨1, by omega⟩ : Vertex n)} := by
  classical
  let R := squareRotation n hn i
  let a : Vertex n :=
    R (⟨0, by omega⟩ : Vertex n)
  let b : Vertex n :=
    R (⟨2, by omega⟩ : Vertex n)
  change a ∈ u at ha
  change b ∈ u at hb
  have hab : a ≠ b := by
    intro h
    have hbase :
        (⟨0, by omega⟩ : Vertex n) =
          (⟨2, by omega⟩ : Vertex n) :=
      R.injective h
    have hv : (0 : Nat) = (2 : Nat) := by
      simpa using congrArg Fin.val hbase
    contradiction
  have hcard : u.card = 3 :=
    ((mem_survivingTriangles_iff n hn u).mp hu).1
  have hthird :
      ∃ x ∈ u, x ≠ a ∧ x ≠ b := by
    by_contra hnone
    have hsub :
        u ⊆ ({a, b} : Finset (Vertex n)) := by
      intro x hx
      have hx' : x = a ∨ x = b := by
        by_cases hxa : x = a
        · exact Or.inl hxa
        · right
          by_contra hxb
          exact hnone ⟨x, hx, hxa, hxb⟩
      simpa only [Finset.mem_insert,
        Finset.mem_singleton] using hx'
    have hle := Finset.card_le_card hsub
    have hpair :
        ({a, b} : Finset (Vertex n)).card = 2 := by
      simp [hab]
    omega
  obtain ⟨x, hx, hxa, hxb⟩ := hthird
  have htrip :
      ({a, b, x} : Finset (Vertex n)).card = 3 := by
    simp [hab, Ne.symm hxa, Ne.symm hxb]
  have hsub :
      ({a, b, x} : Finset (Vertex n)) ⊆ u := by
    intro y hy
    simp only [Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hx
  have heq : u = {a, b, x} :=
    (Finset.eq_of_subset_of_card_le
      hsub (by omega)).symm
  have hface :
      (stageComplex n hn n).IsFace
        (u : Set (Vertex n)) :=
    ((mem_survivingTriangles_iff n hn u).mp hu).2
  have hdual_u :
      IsDualFace n (u : Set (Vertex n)) :=
    ((final_stage_iff n hn _).mp hface).1
  have hseteq :
      (u : Set (Vertex n)) =
        ({a, b, x} : Set (Vertex n)) :=
    by
      simpa using congrArg (fun s : Finset (Vertex n) =>
        (s : Set (Vertex n))) heq
  have hdual :
      IsDualFace n
        ({a, b, x} : Set (Vertex n)) := by
    rw [← hseteq]
    exact hdual_u
  have hcenter :
      x = R (⟨1, by omega⟩ : Vertex n) :=
    rotated_dual_three_unique_center
      n hn i x hxa hxb hdual
  calc
    u = {a, b, x} := heq
    _ = {a, b, R (⟨1, by omega⟩ : Vertex n)} := by
      rw [hcenter]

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

/-- Rotating a small vertex k by i gives
    the vertex with index i + k. -/
theorem rotated_small_vertex_val
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (k : ℕ)
    (hk : k ≤ 2) :
    (squareRotation n hn i
      (⟨k, by omega⟩ : Vertex n)).val =
        i.val + k := by
  have hbase :
      (⟨k, by omega⟩ : Vertex n) =
        squareIndexVertex n hn k := by
    apply Fin.ext
    change k = k % (2 * n)
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [hbase, squareRotation_index_vertex n hn i k]
  change (i.val + k) % (2 * n) = i.val + k
  exact Nat.mod_eq_of_lt (by omega)

/-- Rotated path triangles indexed by Fin n
    are pairwise distinct. -/
theorem rotated_path_triangles_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (fun i : Fin n =>
        ({squareRotation n hn i
            (⟨0, by omega⟩ : Vertex n),
          squareRotation n hn i
            (⟨1, by omega⟩ : Vertex n),
          squareRotation n hn i
            (⟨2, by omega⟩ : Vertex n)}
          : Finset (Vertex n))) := by
  classical
  let T : Fin n → Finset (Vertex n) :=
    fun i =>
      {squareRotation n hn i
         (⟨0, by omega⟩ : Vertex n),
       squareRotation n hn i
         (⟨1, by omega⟩ : Vertex n),
       squareRotation n hn i
         (⟨2, by omega⟩ : Vertex n)}
  change Function.Injective T
  intro i j hij
  have hi :
      squareRotation n hn i
        (⟨0, by omega⟩ : Vertex n) ∈ T j := by
    rw [← hij]
    simp [T]
  have hj :
      squareRotation n hn j
        (⟨0, by omega⟩ : Vertex n) ∈ T i := by
    rw [hij]
    simp [T]
  simp only [T, Finset.mem_insert,
    Finset.mem_singleton] at hi hj
  have h0 (k : Fin n) :
      (squareRotation n hn k
        (⟨0, by omega⟩ : Vertex n)).val =
          k.val := by
    simpa using
      rotated_small_vertex_val n hn k 0 (by omega)
  have h1 (k : Fin n) :
      (squareRotation n hn k
        (⟨1, by omega⟩ : Vertex n)).val =
          k.val + 1 :=
    rotated_small_vertex_val n hn k 1 (by omega)
  have h2 (k : Fin n) :
      (squareRotation n hn k
        (⟨2, by omega⟩ : Vertex n)).val =
          k.val + 2 :=
    rotated_small_vertex_val n hn k 2 (by omega)
  have hji : j.val ≤ i.val := by
    rcases hi with h | h | h
    all_goals
      have hv := congrArg Fin.val h
      simp only [h0, h1, h2] at hv
      omega
  have hij' : i.val ≤ j.val := by
    rcases hj with h | h | h
    all_goals
      have hv := congrArg Fin.val h
      simp only [h0, h1, h2] at hv
      omega
  exact Fin.ext (Nat.le_antisymm hij' hji)

/-- The selected free edge of a rotated path. -/
noncomputable def secondStagePathEdge
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    Finset (Vertex n) :=
  {squareRotation n hn i
      (⟨0, by omega⟩ : Vertex n),
   squareRotation n hn i
      (⟨2, by omega⟩ : Vertex n)}

/-- The corresponding rotated path triangle. -/
noncomputable def secondStagePathTriangle
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    Finset (Vertex n) :=
  {squareRotation n hn i
      (⟨0, by omega⟩ : Vertex n),
   squareRotation n hn i
      (⟨2, by omega⟩ : Vertex n),
   squareRotation n hn i
      (⟨1, by omega⟩ : Vertex n)}

private theorem secondStagePathTriangle_reorder
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    secondStagePathTriangle n hn i =
      {squareRotation n hn i
         (⟨0, by omega⟩ : Vertex n),
       squareRotation n hn i
         (⟨1, by omega⟩ : Vertex n),
       squareRotation n hn i
         (⟨2, by omega⟩ : Vertex n)} := by
  classical
  unfold secondStagePathTriangle
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Different rotated path pairs remain
    compatible after one elementary collapse. -/
theorem rotated_path_pairs_compatible
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n) (hij : i ≠ j) :
    IsElementaryCollapsePair n
      (collapsedComplex n
        (stageComplex n hn n)
        (secondStagePathEdge n hn j)
        (secondStagePathTriangle n hn j)
        (rotated_path_elementary_collapse_pair n hn j))
      (secondStagePathEdge n hn i)
      (secondStagePathTriangle n hn i) := by
  classical
  have hecard (k : Fin n) :
      (secondStagePathEdge n hn k).card = 2 := by
    have hne :
        squareRotation n hn k
          (⟨0, by omega⟩ : Vertex n) ≠
        squareRotation n hn k
          (⟨2, by omega⟩ : Vertex n) := by
      intro h
      have hb := (squareRotation n hn k).injective h
      have hv : (0 : ℕ) = 2 := by
        simpa using congrArg Fin.val hb
      omega
    simp [secondStagePathEdge, hne]
  have htcard (k : Fin n) :
      (secondStagePathTriangle n hn k).card = 3 := by
    rw [secondStagePathTriangle_reorder n hn k]
    exact
      ((mem_survivingTriangles_iff n hn _).mp
        (rotated_path_triangle_survives n hn k)).1
  have hdistinct :
      secondStagePathTriangle n hn i ≠
        secondStagePathTriangle n hn j := by
    intro h
    rw [secondStagePathTriangle_reorder n hn i,
        secondStagePathTriangle_reorder n hn j] at h
    exact hij
      ((rotated_path_triangles_injective n hn) h)
  exact edge_triangle_pairs_compatible
    n (stageComplex n hn n)
    (secondStagePathEdge n hn i)
    (secondStagePathTriangle n hn i)
    (secondStagePathEdge n hn j)
    (secondStagePathTriangle n hn j)
    (rotated_path_elementary_collapse_pair n hn i)
    (rotated_path_elementary_collapse_pair n hn j)
    (hecard i) (htcard i)
    (hecard j) (htcard j)
    hdistinct

/-- The complex obtained by removing
    all indexed path collapse pairs in S. -/
noncomputable def secondStageAfter
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) : CutComplex n := by
  classical
  let K := stageComplex n hn n
  refine {
    IsFace := fun ρ =>
      K.IsFace ρ ∧
      ∀ i ∈ S,
        ρ ≠ (secondStagePathEdge n hn i :
          Set (Vertex n)) ∧
        ρ ≠ (secondStagePathTriangle n hn i :
          Set (Vertex n))
    empty_face := ?_
    downward_closed := ?_
  }
  · refine ⟨K.empty_face, ?_⟩
    intro i hi
    have hp :=
      rotated_path_elementary_collapse_pair
        n hn i
    obtain ⟨x, hx⟩ := hp.2.2.1
    have hproper := hp.2.2.2.1
    constructor
    · intro h
      have hxempty :
          x ∈ (∅ : Set (Vertex n)) := by
        rw [h]
        exact hx
      simp at hxempty
    · intro h
      have hxempty :
          x ∈ (∅ : Set (Vertex n)) := by
        rw [h]
        exact hproper.subset hx
      simp at hxempty
  · intro s t hts hs
    refine
      ⟨K.downward_closed s t hts hs.1, ?_⟩
    intro i hi
    have hp :=
      rotated_path_elementary_collapse_pair
        n hn i
    have hunique := hp.2.2.2.2.2
    have hproper := hp.2.2.2.1
    have havoid := hs.2 i hi
    constructor
    · intro htEq
      have hsub :
          (secondStagePathEdge n hn i :
            Set (Vertex n)) ⊆ s := by
        intro x hx
        apply hts
        rw [htEq]
        exact hx
      rcases hunique s hs.1 hsub with h | h
      · exact havoid.1 h
      · exact havoid.2 h
    · intro htEq
      have hsub :
          (secondStagePathEdge n hn i :
            Set (Vertex n)) ⊆ s := by
        intro x hx
        apply hts
        rw [htEq]
        exact hproper.subset hx
      rcases hunique s hs.1 hsub with h | h
      · exact havoid.1 h
      · exact havoid.2 h

/-- Characterization of faces after
    removing the indexed collapse pairs. -/
theorem secondStageAfter_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (ρ : Set (Vertex n)) :
    (secondStageAfter n hn S).IsFace ρ ↔
      (stageComplex n hn n).IsFace ρ ∧
      ∀ j ∈ S,
        ρ ≠ (secondStagePathEdge n hn j :
          Set (Vertex n)) ∧
        ρ ≠ (secondStagePathTriangle n hn j :
          Set (Vertex n)) := by
  rfl

/-- Every unused path collapse pair remains
    elementary after removing any subset
    of the other indexed pairs. -/
theorem secondStageAfter_pair_of_not_mem
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    IsElementaryCollapsePair n
      (secondStageAfter n hn S)
      (secondStagePathEdge n hn i)
      (secondStagePathTriangle n hn i) := by
  classical
  let e := secondStagePathEdge n hn i
  let t := secondStagePathTriangle n hn i
  have hp :
      IsElementaryCollapsePair n
        (stageComplex n hn n) e t :=
    rotated_path_elementary_collapse_pair n hn i
  rcases hp with
    ⟨heface, htface, hnonempty,
     hproper, hcard, hunique⟩
  refine ⟨?_, ?_, hnonempty,
    hproper, hcard, ?_⟩
  · apply (secondStageAfter_isFace_iff
      n hn S (e : Set (Vertex n))).2
    refine ⟨heface, ?_⟩
    intro j hj
    have hij : i ≠ j := by
      intro h
      apply hi
      simpa [h] using hj
    have hpij :=
      rotated_path_pairs_compatible
        n hn i j hij
    have heAfter := hpij.1
    change
      (stageComplex n hn n).IsFace
        (e : Set (Vertex n)) ∧
      (e : Set (Vertex n)) ≠
        (secondStagePathEdge n hn j :
          Set (Vertex n)) ∧
      (e : Set (Vertex n)) ≠
        (secondStagePathTriangle n hn j :
          Set (Vertex n))
      at heAfter
    exact ⟨heAfter.2.1, heAfter.2.2⟩
  · apply (secondStageAfter_isFace_iff
      n hn S (t : Set (Vertex n))).2
    refine ⟨htface, ?_⟩
    intro j hj
    have hij : i ≠ j := by
      intro h
      apply hi
      simpa [h] using hj
    have hpij :=
      rotated_path_pairs_compatible
        n hn i j hij
    have htAfter := hpij.2.1
    change
      (stageComplex n hn n).IsFace
        (t : Set (Vertex n)) ∧
      (t : Set (Vertex n)) ≠
        (secondStagePathEdge n hn j :
          Set (Vertex n)) ∧
      (t : Set (Vertex n)) ≠
        (secondStagePathTriangle n hn j :
          Set (Vertex n))
      at htAfter
    exact ⟨htAfter.2.1, htAfter.2.2⟩
  · intro ρ hρ hsub
    have hρK :
        (stageComplex n hn n).IsFace ρ :=
      ((secondStageAfter_isFace_iff
        n hn S ρ).mp hρ).1
    exact hunique ρ hρK hsub

/-- Two CutComplex structures are equal if
    they have exactly the same faces. -/
private theorem cutComplex_ext_of_iff
    {n : ℕ} {K L : CutComplex n}
    (h : ∀ ρ : Set (Vertex n),
      K.IsFace ρ ↔ L.IsFace ρ) :
    K = L := by
  cases K with
  | mk f hf hd =>
    cases L with
    | mk g hg hd' =>
      have hfg : f = g := by
        funext ρ
        exact propext (h ρ)
      cases hfg
      rfl

/-- Inserting an unused index corresponds
    exactly to one elementary collapse. -/
theorem secondStageAfter_insert_eq_collapse
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    secondStageAfter n hn (insert i S) =
      collapsedComplex n
        (secondStageAfter n hn S)
        (secondStagePathEdge n hn i)
        (secondStagePathTriangle n hn i)
        (secondStageAfter_pair_of_not_mem
          n hn S i hi) := by
  classical
  apply cutComplex_ext_of_iff
  intro ρ
  change
    (secondStageAfter n hn (insert i S)).IsFace ρ ↔
      (secondStageAfter n hn S).IsFace ρ ∧
      ρ ≠
        (secondStagePathEdge n hn i :
          Set (Vertex n)) ∧
      ρ ≠
        (secondStagePathTriangle n hn i :
          Set (Vertex n))
  rw [
    secondStageAfter_isFace_iff
      n hn (insert i S) ρ,
    secondStageAfter_isFace_iff
      n hn S ρ
  ]
  constructor
  · rintro ⟨hface, hall⟩
    have hiavoid :=
      hall i (by simp)
    refine
      ⟨⟨hface, ?_⟩,
        hiavoid.1, hiavoid.2⟩
    intro j hj
    apply hall j
    simp [hj]
  · rintro
      ⟨⟨hface, hall⟩, hneEdge, hneTriangle⟩
    refine ⟨hface, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with
      rfl | hjS
    · exact ⟨hneEdge, hneTriangle⟩
    · exact hall j hjS

/-- Indices of collapse pairs already removed
    before step k. -/
def secondStageIndexPrefix
    (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter
    (fun i : Fin n => i.val < k)

/-- No pair has been removed at step zero. -/
theorem secondStageIndexPrefix_zero
    (n : ℕ) :
    secondStageIndexPrefix n 0 = ∅ := by
  ext i
  simp [secondStageIndexPrefix]

/-- The next index is not yet removed. -/
theorem secondStageIndexPrefix_not_mem
    (n k : ℕ) (hk : k < n) :
    (⟨k, hk⟩ : Fin n) ∉
      secondStageIndexPrefix n k := by
  simp [secondStageIndexPrefix]

/-- Advancing one step inserts exactly
    the next index. -/
theorem secondStageIndexPrefix_succ
    (n k : ℕ) (hk : k < n) :
    secondStageIndexPrefix n (k + 1) =
      insert (⟨k, hk⟩ : Fin n)
        (secondStageIndexPrefix n k) := by
  ext j
  simp only [
    secondStageIndexPrefix,
    Finset.mem_filter,
    Finset.mem_univ,
    true_and,
    Finset.mem_insert
  ]
  constructor
  · intro hj
    by_cases hval : j.val = k
    · left
      exact Fin.ext hval
    · right
      omega
  · rintro (rfl | hj)
    · exact Nat.lt_succ_self k
    · omega

/-- After n steps all indices have been used. -/
theorem secondStageIndexPrefix_full
    (n : ℕ) :
    secondStageIndexPrefix n n =
      Finset.univ := by
  ext i
  simp only [
    secondStageIndexPrefix,
    Finset.mem_filter,
    Finset.mem_univ,
    true_and
  ]
  exact iff_true_intro i.isLt

/-- The complex after the first k
    path-triangle collapses. -/
noncomputable def secondStagePathChain
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) : CutComplex n :=
  secondStageAfter n hn
    (secondStageIndexPrefix n k)

/-- The chain starts at the final complex
    of the first collapse stage. -/
theorem secondStagePathChain_zero
    (n : ℕ) (hn : n ≥ 4) :
    secondStagePathChain n hn 0 =
      stageComplex n hn n := by
  unfold secondStagePathChain
  rw [secondStageIndexPrefix_zero]
  apply cutComplex_ext_of_iff
  intro ρ
  rw [secondStageAfter_isFace_iff]
  simp

/-- The next collapse pair is elementary
    in the current complex. -/
theorem secondStagePathChain_pair
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) (hk : k < n) :
    IsElementaryCollapsePair n
      (secondStagePathChain n hn k)
      (secondStagePathEdge n hn
        (⟨k, hk⟩ : Fin n))
      (secondStagePathTriangle n hn
        (⟨k, hk⟩ : Fin n)) := by
  unfold secondStagePathChain
  exact secondStageAfter_pair_of_not_mem
    n hn
    (secondStageIndexPrefix n k)
    (⟨k, hk⟩ : Fin n)
    (secondStageIndexPrefix_not_mem n k hk)

/-- Each transition is exactly one
    elementary collapse. -/
theorem secondStagePathChain_step
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) (hk : k < n) :
    secondStagePathChain n hn (k + 1) =
      collapsedComplex n
        (secondStagePathChain n hn k)
        (secondStagePathEdge n hn
          (⟨k, hk⟩ : Fin n))
        (secondStagePathTriangle n hn
          (⟨k, hk⟩ : Fin n))
        (secondStagePathChain_pair n hn k hk) := by
  unfold secondStagePathChain
  rw [secondStageIndexPrefix_succ n k hk]
  exact secondStageAfter_insert_eq_collapse
    n hn
    (secondStageIndexPrefix n k)
    (⟨k, hk⟩ : Fin n)
    (secondStageIndexPrefix_not_mem n k hk)

/-- After n collapses every indexed
    path-triangle pair has been removed. -/
theorem secondStagePathChain_full
    (n : ℕ) (hn : n ≥ 4) :
    secondStagePathChain n hn n =
      secondStageAfter n hn
        (Finset.univ : Finset (Fin n)) := by
  unfold secondStagePathChain
  rw [secondStageIndexPrefix_full]

/-- The indexed path triangles are distinct. -/
theorem secondStagePathTriangle_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStagePathTriangle n hn) := by
  intro i j hij
  rw [secondStagePathTriangle_reorder n hn i,
      secondStagePathTriangle_reorder n hn j] at hij
  exact rotated_path_triangles_injective
    n hn hij

/-- The family of triangles removed
    by the first n collapses. -/
noncomputable def secondStageRemovedTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  (Finset.univ : Finset (Fin n)).image
    (secondStagePathTriangle n hn)

/-- Exactly n distinct triangles are selected. -/
theorem secondStageRemovedTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageRemovedTriangles n hn).card = n := by
  classical
  unfold secondStageRemovedTriangles
  rw [Finset.card_image_of_injective
    (Finset.univ : Finset (Fin n))
    (secondStagePathTriangle_injective n hn)]
  simp

/-- Every indexed path triangle is absent
    after completing the first n collapses. -/
theorem secondStagePathChain_removed_triangle
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    ¬ (secondStagePathChain n hn n).IsFace
      ((secondStagePathTriangle n hn i)
        : Set (Vertex n)) := by
  intro hface
  rw [secondStagePathChain_full n hn] at hface
  have havoid :=
    ((secondStageAfter_isFace_iff
      n hn
      (Finset.univ : Finset (Fin n))
      ((secondStagePathTriangle n hn i)
        : Set (Vertex n))).mp hface).2
      i (Finset.mem_univ i)
  exact havoid.2 rfl

/-- Triangles remaining after removing
    the first indexed family. -/
noncomputable def secondStageRemainingTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  survivingTriangles n hn \
    secondStageRemovedTriangles n hn

/-- Every selected triangle belonged
    to the complex before its removal. -/
theorem secondStageRemovedTriangles_subset_surviving
    (n : ℕ) (hn : n ≥ 4) :
    secondStageRemovedTriangles n hn ⊆
      survivingTriangles n hn := by
  classical
  intro u hu
  unfold secondStageRemovedTriangles at hu
  obtain ⟨i, _, rfl⟩ :=
    Finset.mem_image.mp hu
  rw [secondStagePathTriangle_reorder n hn i]
  exact rotated_path_triangle_survives n hn i

/-- Exactly 4n triangles remain after
    the first n second-stage collapses. -/
theorem secondStageRemainingTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageRemainingTriangles n hn).card =
      4 * n := by
  classical
  have hsub :=
    secondStageRemovedTriangles_subset_surviving
      n hn
  have hcount :=
    Finset.card_sdiff_add_card_eq_card hsub
  change
    (secondStageRemainingTriangles n hn).card +
      (secondStageRemovedTriangles n hn).card =
        (survivingTriangles n hn).card
    at hcount
  rw [
    secondStageRemovedTriangles_card n hn,
    survivingTriangles_card_five_mul n hn
  ] at hcount
  omega

/-- Every selected free edge has two vertices. -/
theorem secondStagePathEdge_card_two
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStagePathEdge n hn i).card = 2 := by
  have ht :
      (secondStagePathTriangle n hn i).card = 3 := by
    rw [secondStagePathTriangle_reorder n hn i]
    exact
      ((mem_survivingTriangles_iff n hn _).mp
        (rotated_path_triangle_survives n hn i)).1
  have hne :
      squareRotation n hn i
        (⟨0, by omega⟩ : Vertex n) ≠
      squareRotation n hn i
        (⟨2, by omega⟩ : Vertex n) := by
    intro h
    have hb := (squareRotation n hn i).injective h
    have hv : (0 : ℕ) = 2 := by
      simpa using congrArg Fin.val hb
    omega
  simp [secondStagePathEdge, hne]

/-- Remaining triangles are exactly
    the three-vertex faces of the complex
    after the first n second-stage collapses. -/
theorem mem_secondStageRemainingTriangles_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    u ∈ secondStageRemainingTriangles n hn ↔
      u.card = 3 ∧
      (secondStagePathChain n hn n).IsFace
        (u : Set (Vertex n)) := by
  classical
  constructor
  · intro hu
    change
      u ∈ survivingTriangles n hn \
        secondStageRemovedTriangles n hn at hu
    have hd := Finset.mem_sdiff.mp hu
    have huold :=
      (mem_survivingTriangles_iff n hn u).mp hd.1
    refine ⟨huold.1, ?_⟩
    rw [secondStagePathChain_full n hn]
    apply
      (secondStageAfter_isFace_iff
        n hn
        (Finset.univ : Finset (Fin n))
        (u : Set (Vertex n))).2
    refine ⟨huold.2, ?_⟩
    intro i _
    constructor
    · intro heq
      have hc :
          u.card =
            (secondStagePathEdge n hn i).card :=
        congrArg Finset.card
          (Finset.coe_inj.mp heq)
      have hecard :=
        secondStagePathEdge_card_two n hn i
      omega
    · intro heq
      apply hd.2
      change
        u ∈ (Finset.univ : Finset (Fin n)).image
          (secondStagePathTriangle n hn)
      apply Finset.mem_image.mpr
      exact
        ⟨i, Finset.mem_univ i,
          (Finset.coe_inj.mp heq).symm⟩
  · rintro ⟨hcard, hface⟩
    rw [secondStagePathChain_full n hn] at hface
    have hafter :=
      (secondStageAfter_isFace_iff
        n hn
        (Finset.univ : Finset (Fin n))
        (u : Set (Vertex n))).mp hface
    change
      u ∈ survivingTriangles n hn \
        secondStageRemovedTriangles n hn
    apply Finset.mem_sdiff.mpr
    constructor
    · exact
        (mem_survivingTriangles_iff n hn u).2
          ⟨hcard, hafter.1⟩
    · intro hremoved
      unfold secondStageRemovedTriangles at hremoved
      obtain ⟨i, _, hui⟩ :=
        Finset.mem_image.mp hremoved
      have havoid :=
        (hafter.2 i (Finset.mem_univ i)).2
      apply havoid
      exact congrArg
        (fun s : Finset (Vertex n) =>
          (s : Set (Vertex n)))
        hui.symm

/-- All three-vertex faces after
    the first n second-stage collapses. -/
noncomputable def secondStageFinalTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    ((Finset.univ : Finset (Vertex n)).powersetCard 3).filter
      (fun u =>
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)))

/-- The actual final triangles are exactly
    the previously counted remaining ones. -/
theorem secondStageFinalTriangles_eq_remaining
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFinalTriangles n hn =
      secondStageRemainingTriangles n hn := by
  classical
  ext u
  simp only [
    secondStageFinalTriangles,
    Finset.mem_filter,
    Finset.mem_powersetCard,
    Finset.subset_univ,
    true_and,
    mem_secondStageRemainingTriangles_iff
  ]

/-- Exactly 4n three-vertex faces
    remain in the resulting complex. -/
theorem secondStageFinalTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFinalTriangles n hn).card =
      4 * n := by
  rw [secondStageFinalTriangles_eq_remaining n hn]
  exact secondStageRemainingTriangles_card n hn

/-- Every remaining triangle has a center
    in the Mobius ladder. -/
theorem secondStageFinalTriangles_has_center
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hu : u ∈ secondStageFinalTriangles n hn) :
    ∃ v : Vertex n,
      u ∈ mobiusCenteredTriples n v := by
  classical
  have hr :
      u ∈ secondStageRemainingTriangles n hn := by
    rw [← secondStageFinalTriangles_eq_remaining n hn]
    exact hu
  have hs :
      u ∈ survivingTriangles n hn :=
    (Finset.mem_sdiff.mp hr).1
  have hd :
      u ∈ dualTriangles n hn := by
    rw [dualTriangles_eq_surviving_union_canonical n hn]
    exact Finset.mem_union.mpr (Or.inl hs)
  have hc :
      u ∈ allMobiusCenteredTriples n := by
    rw [← dualTriangles_eq_allMobiusCenteredTriples n hn]
    exact hd
  exact
    (mem_allMobiusCenteredTriples_iff n u).mp hc

/-- Every remaining triangle has
    exactly one center. -/
theorem secondStageFinalTriangles_unique_center
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hu : u ∈ secondStageFinalTriangles n hn) :
    ∃! v : Vertex n,
      u ∈ mobiusCenteredTriples n v := by
  classical
  obtain ⟨v, hv⟩ :=
    secondStageFinalTriangles_has_center
      n hn u hu
  refine ⟨v, hv, ?_⟩
  intro w hw
  exact
    mobiusCenteredTriple_unique_center
      n hn w v u hw hv

/-- Remaining triangles with a fixed center. -/
noncomputable def secondStageCenteredRemaining
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    Finset (Finset (Vertex n)) :=
  (secondStageFinalTriangles n hn).filter
    (fun u => u ∈ mobiusCenteredTriples n v)

/-- Membership in the centered family. -/
theorem mem_secondStageCenteredRemaining_iff
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (u : Finset (Vertex n)) :
    u ∈ secondStageCenteredRemaining n hn v ↔
      u ∈ secondStageFinalTriangles n hn ∧
      u ∈ mobiusCenteredTriples n v := by
  simp [secondStageCenteredRemaining]

/-- All remaining triangles are covered
    by the centered families. -/
theorem secondStageFinalTriangles_eq_centered_union
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFinalTriangles n hn =
      (Finset.univ : Finset (Vertex n)).biUnion
        (secondStageCenteredRemaining n hn) := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨v, hv⟩ :=
      secondStageFinalTriangles_has_center
        n hn u hu
    apply Finset.mem_biUnion.mpr
    exact ⟨v, Finset.mem_univ v,
      (mem_secondStageCenteredRemaining_iff
        n hn v u).mpr ⟨hu, hv⟩⟩
  · intro hu
    obtain ⟨v, _, hv⟩ :=
      Finset.mem_biUnion.mp hu
    exact
      ((mem_secondStageCenteredRemaining_iff
        n hn v u).mp hv).1

/-- Different centers give disjoint
    families of remaining triangles. -/
theorem secondStageCenteredRemaining_disjoint
    (n : ℕ) (hn : n ≥ 4)
    (v w : Vertex n)
    (hvw : v ≠ w) :
    Disjoint
      (secondStageCenteredRemaining n hn v)
      (secondStageCenteredRemaining n hn w) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u huv huw
  have hv :=
    ((mem_secondStageCenteredRemaining_iff
      n hn v u).mp huv).2
  have hw :=
    ((mem_secondStageCenteredRemaining_iff
      n hn w u).mp huw).2
  exact hvw
    (mobiusCenteredTriple_unique_center
      n hn v w u hv hw)

/-- The total number of remaining triangles
    is the sum of the centered family sizes. -/
theorem secondStageCenteredRemaining_card_sum
    (n : ℕ) (hn : n ≥ 4) :
    (∑ v : Vertex n,
      (secondStageCenteredRemaining n hn v).card) =
        4 * n := by
  classical
  have hdisj :
      ((Finset.univ : Finset (Vertex n)) :
        Set (Vertex n)).PairwiseDisjoint
          (fun v =>
            secondStageCenteredRemaining n hn v) := by
    intro v _ w _ hvw
    exact secondStageCenteredRemaining_disjoint
      n hn v w hvw
  have hcount :
      (secondStageFinalTriangles n hn).card =
        ∑ v : Vertex n,
          (secondStageCenteredRemaining n hn v).card := by
    rw [secondStageFinalTriangles_eq_centered_union n hn]
    exact Finset.card_biUnion hdisj
  rw [secondStageFinalTriangles_card n hn] at hcount
  exact hcount.symm

/-- Remaining triples at a center are
    exactly its original centered triples,
    excluding both removed families. -/
theorem secondStageCenteredRemaining_eq_sdiff
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    secondStageCenteredRemaining n hn v =
      mobiusCenteredTriples n v \
        (canonicalTriangles n hn ∪
          secondStageRemovedTriangles n hn) := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨hfinal, hcenter⟩ :=
      (mem_secondStageCenteredRemaining_iff
        n hn v u).mp hu
    rw [secondStageFinalTriangles_eq_remaining n hn]
      at hfinal
    obtain ⟨hsurv, hnotRemoved⟩ :=
      Finset.mem_sdiff.mp hfinal
    have hnotCanon :
        u ∉ canonicalTriangles n hn := by
      intro hc
      exact
        (Finset.disjoint_left.mp
          (survivingTriangles_disjoint_canonicalTriangles
            n hn)) hsurv hc
    apply Finset.mem_sdiff.mpr
    refine ⟨hcenter, ?_⟩
    intro hu'
    rcases Finset.mem_union.mp hu' with hc | hr
    · exact hnotCanon hc
    · exact hnotRemoved hr
  · intro hu
    obtain ⟨hcenter, hnot⟩ :=
      Finset.mem_sdiff.mp hu
    have hnotCanon :
        u ∉ canonicalTriangles n hn := by
      intro hc
      exact hnot (Finset.mem_union.mpr (Or.inl hc))
    have hnotRemoved :
        u ∉ secondStageRemovedTriangles n hn := by
      intro hr
      exact hnot (Finset.mem_union.mpr (Or.inr hr))
    have hdual :
        u ∈ dualTriangles n hn := by
      rw [dualTriangles_eq_allMobiusCenteredTriples n hn]
      exact
        (mem_allMobiusCenteredTriples_iff n u).2
          ⟨v, hcenter⟩
    rw [dualTriangles_eq_surviving_union_canonical n hn]
      at hdual
    have hsurv :
        u ∈ survivingTriangles n hn := by
      rcases Finset.mem_union.mp hdual with hs | hc
      · exact hs
      · exact False.elim (hnotCanon hc)
    have hrem :
        u ∈ secondStageRemainingTriangles n hn :=
      Finset.mem_sdiff.mpr
        ⟨hsurv, hnotRemoved⟩
    have hfinal :
        u ∈ secondStageFinalTriangles n hn := by
      rw [secondStageFinalTriangles_eq_remaining n hn]
      exact hrem
    exact
      (mem_secondStageCenteredRemaining_iff
        n hn v u).2 ⟨hfinal, hcenter⟩

/-- Removed triangles belonging to
    a particular center. -/
noncomputable def secondStageCenteredRemoved
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    Finset (Finset (Vertex n)) :=
  mobiusCenteredTriples n v ∩
    (canonicalTriangles n hn ∪
      secondStageRemovedTriangles n hn)

/-- At each center, the number of remaining
    plus removed triangles is exactly three. -/
theorem secondStageCentered_card_add_removed
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    (secondStageCenteredRemaining n hn v).card +
      (secondStageCenteredRemoved n hn v).card =
        3 := by
  classical
  have hsub :
      secondStageCenteredRemoved n hn v ⊆
        mobiusCenteredTriples n v := by
    intro u hu
    exact (Finset.mem_inter.mp hu).1
  have hsdiff :
      mobiusCenteredTriples n v \
          secondStageCenteredRemoved n hn v =
        secondStageCenteredRemaining n hn v := by
    rw [secondStageCenteredRemaining_eq_sdiff n hn v]
    ext u
    simp only [
      secondStageCenteredRemoved,
      Finset.mem_sdiff,
      Finset.mem_inter
    ]
    tauto
  have hcount :=
    Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff,
      mobiusCenteredTriples_card_three n hn v]
    at hcount
  exact hcount

/-- Two distinct neighbors of a vertex
    determine a centered triple. -/
theorem centeredTriple_of_two_neighbors
    (n : ℕ)
    (v : Vertex n)
    (a : Vertex n)
    (b : Vertex n)
    (hab : a ≠ b)
    (hva : Adjacent n v a)
    (hvb : Adjacent n v b) :
    ({a, b, v} : Finset (Vertex n)) ∈
      mobiusCenteredTriples n v := by
  classical
  apply (mem_mobiusCenteredTriples_iff n v _).2
  refine ⟨{a, b}, ?_, ?_⟩
  · apply (mem_mobiusNeighborPairs_iff n v _).2
    constructor
    · simp [hab]
    · intro x hx
      simp only [Finset.mem_insert,
        Finset.mem_singleton] at hx
      rcases hx with hxa | hxb
      · rw [hxa]
        exact (mem_mobiusNeighbors_iff n v a).2 hva
      · rw [hxb]
        exact (mem_mobiusNeighbors_iff n v b).2 hvb
  · ext x
    simp only [Finset.mem_insert,
      Finset.mem_singleton]
    tauto

/-- Every indexed path triangle
    belongs to the centered family
    of its rotated middle vertex. -/
theorem secondStagePathTriangle_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStagePathTriangle n hn i ∈
      mobiusCenteredTriples n
        (squareRotation n hn i
          (⟨1, by omega⟩ : Vertex n)) := by
  classical
  let R := squareRotation n hn i
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨2, by omega⟩
  let c : Vertex n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a, b] at hv
    omega
  have hRab : R a ≠ R b := by
    intro h
    exact hab (R.injective h)
  have hca : Adjacent n c a := by
    unfold Adjacent
    dsimp [c, a]
    omega
  have hcb : Adjacent n c b := by
    unfold Adjacent
    dsimp [c, b]
    omega
  have hRca : Adjacent n (R c) (R a) :=
    (squareRotation_adjacent_iff n hn i c a).mp hca
  have hRcb : Adjacent n (R c) (R b) :=
    (squareRotation_adjacent_iff n hn i c b).mp hcb
  change
    ({R a, R b, R c} : Finset (Vertex n)) ∈
      mobiusCenteredTriples n (R c)
  exact centeredTriple_of_two_neighbors
    n (R c) (R a) (R b)
    hRab hRca hRcb


/-- Each canonical triangle is centered
    at the vertex indexed by i + 1. -/
theorem triangleAt_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    triangleAt n hn i ∈
      mobiusCenteredTriples n
        (squareIndexVertex n hn (i.val + 1)) := by
  classical
  let R := squareRotation n hn i
  let a : Vertex n := squareIndexVertex n hn 0
  let b : Vertex n := squareIndexVertex n hn (n + 1)
  let c : Vertex n := squareIndexVertex n hn 1
  have haVal : a.val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hbVal : b.val = n + 1 := by
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hcVal : c.val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    omega
  have hca : Adjacent n c a := by
    unfold Adjacent
    omega
  have hcb : Adjacent n c b := by
    unfold Adjacent
    omega
  have hRab : R a ≠ R b := by
    intro h
    exact hab (R.injective h)
  have hRca : Adjacent n (R c) (R a) :=
    (squareRotation_adjacent_iff n hn i c a).mp hca
  have hRcb : Adjacent n (R c) (R b) :=
    (squareRotation_adjacent_iff n hn i c b).mp hcb
  have ht :
      triangleAt n hn i =
        ({R a, R b, R c} : Finset (Vertex n)) := by
    rw [← squareRotation_triangle_image n hn i]
    change
      ({a, c, b} : Finset (Vertex n)).image R =
        ({R a, R b, R c} : Finset (Vertex n))
    simp only [
      Finset.image_insert,
      Finset.image_singleton
    ]
    ext x
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ]
    tauto
  have hc :
      R c =
        squareIndexVertex n hn (i.val + 1) := by
    simpa [R, c] using
      squareRotation_index_vertex n hn i 1
  rw [ht, ← hc]
  exact centeredTriple_of_two_neighbors
    n (R c) (R a) (R b)
    hRab hRca hRcb

/-- Canonical triangles and the removed
    path triangles are disjoint families. -/
theorem canonicalTriangles_disjoint_secondStageRemovedTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Disjoint
      (canonicalTriangles n hn)
      (secondStageRemovedTriangles n hn) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hcanon hremoved
  have hsurv :
      u ∈ survivingTriangles n hn :=
    secondStageRemovedTriangles_subset_surviving
      n hn hremoved
  exact
    (Finset.disjoint_left.mp
      (survivingTriangles_disjoint_canonicalTriangles
        n hn)) hsurv hcanon

/-- A canonical triangle never equals
    an indexed removed path triangle. -/
theorem triangleAt_ne_secondStagePathTriangle
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n) :
    triangleAt n hn i ≠
      secondStagePathTriangle n hn j := by
  classical
  intro h
  have hc :
      triangleAt n hn i ∈
        canonicalTriangles n hn := by
    unfold canonicalTriangles
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, rfl⟩
  have hr :
      triangleAt n hn i ∈
        secondStageRemovedTriangles n hn := by
    rw [h]
    unfold secondStageRemovedTriangles
    exact Finset.mem_image.mpr
      ⟨j, Finset.mem_univ j, rfl⟩
  exact
    (Finset.disjoint_left.mp
      (canonicalTriangles_disjoint_secondStageRemovedTriangles
        n hn)) hc hr

/-- The two removed triangle families
    contain exactly 2n distinct triangles. -/
theorem secondStageAllRemovedTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (canonicalTriangles n hn ∪
      secondStageRemovedTriangles n hn).card =
        2 * n := by
  classical
  rw [
    Finset.card_union_of_disjoint
      (canonicalTriangles_disjoint_secondStageRemovedTriangles
        n hn)
  ]
  rw [
    canonicalTriangles_card n hn,
    secondStageRemovedTriangles_card n hn
  ]
  omega

/-- Both removed triangle families have
    the same indexed center. -/
theorem secondStagePathTriangle_centered_at_index
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStagePathTriangle n hn i ∈
      mobiusCenteredTriples n
        (squareIndexVertex n hn (i.val + 1)) := by
  have hc :
      squareRotation n hn i
        (⟨1, by omega⟩ : Vertex n) =
      squareIndexVertex n hn (i.val + 1) := by
    have h1 :
        (⟨1, by omega⟩ : Vertex n) =
          squareIndexVertex n hn 1 := by
      apply Fin.ext
      change 1 = 1 % (2 * n)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [h1]
    rw [squareRotation_index_vertex n hn i 1]
  rw [← hc]
  exact secondStagePathTriangle_centered n hn i

/-- The indexed centers of the removed
    triangle families are pairwise distinct. -/
theorem secondStageCenterIndex_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (fun i : Fin n =>
        squareIndexVertex n hn (i.val + 1)) := by
  intro i j hij
  have hi :
      (squareIndexVertex n hn
        (i.val + 1)).val = i.val + 1 := by
    change (i.val + 1) % (2 * n) = i.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hj :
      (squareIndexVertex n hn
        (j.val + 1)).val = j.val + 1 := by
    change (j.val + 1) % (2 * n) = j.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hv := congrArg Fin.val hij
  rw [hi, hj] at hv
  apply Fin.ext
  omega

/-- Exactly the two indexed triangles
    are removed at the center i + 1. -/
theorem secondStageCenteredRemoved_eq_pair
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageCenteredRemoved n hn
        (squareIndexVertex n hn (i.val + 1)) =
      {triangleAt n hn i,
       secondStagePathTriangle n hn i} := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨hcenter, hremoved⟩ :=
      Finset.mem_inter.mp hu
    rcases Finset.mem_union.mp hremoved with
      hc | hp
    · unfold canonicalTriangles at hc
      obtain ⟨j, _, rfl⟩ :=
        Finset.mem_image.mp hc
      have hcentereq :
          squareIndexVertex n hn (i.val + 1) =
            squareIndexVertex n hn (j.val + 1) :=
        mobiusCenteredTriple_unique_center
          n hn
          (squareIndexVertex n hn (i.val + 1))
          (squareIndexVertex n hn (j.val + 1))
          (triangleAt n hn j)
          hcenter
          (triangleAt_centered n hn j)
      have hij : i = j :=
        (secondStageCenterIndex_injective n hn)
          hcentereq
      subst j
      simp
    · unfold secondStageRemovedTriangles at hp
      obtain ⟨j, _, rfl⟩ :=
        Finset.mem_image.mp hp
      have hcentereq :
          squareIndexVertex n hn (i.val + 1) =
            squareIndexVertex n hn (j.val + 1) :=
        mobiusCenteredTriple_unique_center
          n hn
          (squareIndexVertex n hn (i.val + 1))
          (squareIndexVertex n hn (j.val + 1))
          (secondStagePathTriangle n hn j)
          hcenter
          (secondStagePathTriangle_centered_at_index
            n hn j)
      have hij : i = j :=
        (secondStageCenterIndex_injective n hn)
          hcentereq
      subst j
      simp
  · intro hu
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hu
    rcases hu with h | h
    · subst u
      apply Finset.mem_inter.mpr
      constructor
      · exact triangleAt_centered n hn i
      · apply Finset.mem_union.mpr
        left
        unfold canonicalTriangles
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_univ i, rfl⟩
    · subst u
      apply Finset.mem_inter.mpr
      constructor
      · exact
          secondStagePathTriangle_centered_at_index
            n hn i
      · apply Finset.mem_union.mpr
        right
        unfold secondStageRemovedTriangles
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_univ i, rfl⟩

/-- Exactly two triangles are removed
    at every indexed center. -/
theorem secondStageCenteredRemoved_card_two
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageCenteredRemoved n hn
      (squareIndexVertex n hn (i.val + 1))).card =
        2 := by
  rw [secondStageCenteredRemoved_eq_pair n hn i]
  have hne :=
    triangleAt_ne_secondStagePathTriangle
      n hn i i
  simp [hne]

/-- Exactly one triangle remains
    at every indexed center. -/
theorem secondStageCenteredRemaining_card_one
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageCenteredRemaining n hn
      (squareIndexVertex n hn (i.val + 1))).card =
        1 := by
  have hsum :=
    secondStageCentered_card_add_removed
      n hn
      (squareIndexVertex n hn (i.val + 1))
  rw [secondStageCenteredRemoved_card_two n hn i]
    at hsum
  omega

/-- Centers affected by the two removed
    triangle families. -/
noncomputable def secondStageUsedCenters
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Vertex n) :=
  (Finset.univ : Finset (Fin n)).image
    (fun i =>
      squareIndexVertex n hn (i.val + 1))

/-- No triangles have been removed
    at a center outside the indexed family. -/
theorem secondStageCenteredRemoved_eq_empty
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (hv : v ∉ secondStageUsedCenters n hn) :
    secondStageCenteredRemoved n hn v = ∅ := by
  classical
  have hvIndex (i : Fin n) :
      v ≠ squareIndexVertex n hn (i.val + 1) := by
    intro h
    apply hv
    unfold secondStageUsedCenters
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, h.symm⟩
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨hcenter, hremoved⟩ :=
    Finset.mem_inter.mp hu
  rcases Finset.mem_union.mp hremoved with hc | hp
  · unfold canonicalTriangles at hc
    obtain ⟨i, _, rfl⟩ :=
      Finset.mem_image.mp hc
    have hcenterEq :
        v =
          squareIndexVertex n hn (i.val + 1) :=
      mobiusCenteredTriple_unique_center
        n hn
        v
        (squareIndexVertex n hn (i.val + 1))
        (triangleAt n hn i)
        hcenter
        (triangleAt_centered n hn i)
    exact hvIndex i hcenterEq
  · unfold secondStageRemovedTriangles at hp
    obtain ⟨i, _, rfl⟩ :=
      Finset.mem_image.mp hp
    have hcenterEq :
        v =
          squareIndexVertex n hn (i.val + 1) :=
      mobiusCenteredTriple_unique_center
        n hn
        v
        (squareIndexVertex n hn (i.val + 1))
        (secondStagePathTriangle n hn i)
        hcenter
        (secondStagePathTriangle_centered_at_index
          n hn i)
    exact hvIndex i hcenterEq

/-- All three original triangles remain
    at every unaffected center. -/
theorem secondStageCenteredRemaining_card_three
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (hv : v ∉ secondStageUsedCenters n hn) :
    (secondStageCenteredRemaining n hn v).card =
      3 := by
  have hzero :=
    secondStageCenteredRemoved_eq_empty
      n hn v hv
  have hsum :=
    secondStageCentered_card_add_removed
      n hn v
  rw [hzero] at hsum
  simpa using hsum

/-- Exactly n centers are affected
    by the removed triangle families. -/
theorem secondStageUsedCenters_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageUsedCenters n hn).card = n := by
  classical
  unfold secondStageUsedCenters
  rw [Finset.card_image_of_injective
    (Finset.univ : Finset (Fin n))
    (secondStageCenterIndex_injective n hn)]
  simp

/-- Exactly n centers remain unaffected
    by the two removed triangle families. -/
theorem secondStageUnusedCenters_card
    (n : ℕ) (hn : n ≥ 4) :
    ((Finset.univ : Finset (Vertex n)) \
      secondStageUsedCenters n hn).card = n := by
  classical
  have hsub :
      secondStageUsedCenters n hn ⊆
        (Finset.univ : Finset (Vertex n)) :=
    Finset.subset_univ _
  have hcount :=
    Finset.card_sdiff_add_card_eq_card hsub
  rw [secondStageUsedCenters_card n hn] at hcount
  simp only [
    Finset.card_univ,
    Fintype.card_fin
  ] at hcount
  omega

/-- At an affected center, the remaining
    triangles are precisely the original
    centered triples minus the two
    indexed removed triangles. -/
theorem secondStageCenteredRemaining_used_eq
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageCenteredRemaining n hn
        (squareIndexVertex n hn (i.val + 1)) =
      mobiusCenteredTriples n
        (squareIndexVertex n hn (i.val + 1)) \
        ({triangleAt n hn i,
          secondStagePathTriangle n hn i}
          : Finset (Finset (Vertex n))) := by
  classical
  let v : Vertex n :=
    squareIndexVertex n hn (i.val + 1)
  change secondStageCenteredRemaining n hn v = _
  rw [secondStageCenteredRemaining_eq_sdiff n hn v]
  have hrem :=
    secondStageCenteredRemoved_eq_pair n hn i
  change
    (mobiusCenteredTriples n v ∩
      (canonicalTriangles n hn ∪
        secondStageRemovedTriangles n hn)) =
      ({triangleAt n hn i,
        secondStagePathTriangle n hn i}
        : Finset (Finset (Vertex n))) at hrem
  ext u
  have hiff :=
    congrArg
      (fun S : Finset (Finset (Vertex n)) =>
        u ∈ S) hrem
  simp only [Finset.mem_inter] at hiff
  simp only [Finset.mem_sdiff]
  tauto

/-- At an unaffected center, all three
    original centered triples remain. -/
theorem secondStageCenteredRemaining_unused_eq
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (hv : v ∉ secondStageUsedCenters n hn) :
    secondStageCenteredRemaining n hn v =
      mobiusCenteredTriples n v := by
  classical
  rw [secondStageCenteredRemaining_eq_sdiff n hn v]
  apply Finset.Subset.antisymm
  · exact Finset.sdiff_subset
  · intro u hu
    apply Finset.mem_sdiff.mpr
    refine ⟨hu, ?_⟩
    intro hremoved
    have hmem :
        u ∈ secondStageCenteredRemoved n hn v := by
      exact Finset.mem_inter.mpr
        ⟨hu, hremoved⟩
    rw [secondStageCenteredRemoved_eq_empty
      n hn v hv] at hmem
    simp at hmem

/-- The third centered triangle at the
    indexed center i + 1. -/
noncomputable def secondStageThirdTriangle
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {squareRotation n hn i
      (⟨1, by omega⟩ : Vertex n),
   squareRotation n hn i
      (⟨2, by omega⟩ : Vertex n),
   squareRotation n hn i
      (squareIndexVertex n hn (n + 1))}

/-- The third indexed triangle belongs
    to the centered family at i + 1. -/
theorem secondStageThirdTriangle_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageThirdTriangle n hn i ∈
      mobiusCenteredTriples n
        (squareIndexVertex n hn (i.val + 1)) := by
  classical
  let R := squareRotation n hn i
  let a : Vertex n := ⟨2, by omega⟩
  let b : Vertex n :=
    squareIndexVertex n hn (n + 1)
  let c : Vertex n := ⟨1, by omega⟩
  have haVal : a.val = 2 := by
    rfl
  have hbVal : b.val = n + 1 := by
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hcVal : c.val = 1 := by
    rfl
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    omega
  have hca : Adjacent n c a := by
    unfold Adjacent
    omega
  have hcb : Adjacent n c b := by
    unfold Adjacent
    omega
  have hRab : R a ≠ R b := by
    intro h
    exact hab (R.injective h)
  have hRca : Adjacent n (R c) (R a) :=
    (squareRotation_adjacent_iff n hn i c a).mp hca
  have hRcb : Adjacent n (R c) (R b) :=
    (squareRotation_adjacent_iff n hn i c b).mp hcb
  have hcIndex :
      R c =
        squareIndexVertex n hn (i.val + 1) := by
    have h1 :
        c = squareIndexVertex n hn 1 := by
      apply Fin.ext
      change 1 = 1 % (2 * n)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [h1]
    exact squareRotation_index_vertex n hn i 1
  have hthird :
      ({R a, R b, R c} :
        Finset (Vertex n)) ∈
          mobiusCenteredTriples n (R c) :=
    centeredTriple_of_two_neighbors
      n (R c) (R a) (R b)
      hRab hRca hRcb
  have hset :
      secondStageThirdTriangle n hn i =
        ({R a, R b, R c} :
          Finset (Vertex n)) := by
    ext x
    change
      x ∈ ({R c, R a, R b} :
        Finset (Vertex n)) ↔
      x ∈ ({R a, R b, R c} :
        Finset (Vertex n))
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ]
    tauto
  rw [hset, ← hcIndex]
  exact hthird

/-- The third triangle differs from the
    canonical triangle at the same index. -/
theorem secondStageThirdTriangle_ne_canonical
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageThirdTriangle n hn i ≠
      triangleAt n hn i := by
  classical
  let R := squareRotation n hn i
  let p : Vertex n := ⟨2, by omega⟩
  let q : Vertex n :=
    squareIndexVertex n hn (n + 1)
  have hq : q.val = n + 1 := by
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hpVal : p.val = 2 := rfl
  have h0Val : (squareIndexVertex n hn 0).val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have h1Val : (squareIndexVertex n hn 1).val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  intro heq
  have hmem :
      R p ∈ triangleAt n hn i := by
    rw [← heq]
    change
      R p ∈
        ({R (⟨1, by omega⟩ : Vertex n),
          R p, R q} : Finset (Vertex n))
    simp
  rw [← squareRotation_triangle_image n hn i]
    at hmem
  obtain ⟨y, hy, hRy⟩ :=
    Finset.mem_image.mp hmem
  have hyp : y = p := R.injective hRy
  subst y
  simp only [
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hy
  rcases hy with h | h | h
  · have hv := congrArg Fin.val h
    rw [hpVal, h0Val] at hv
    omega
  · have hv := congrArg Fin.val h
    rw [hpVal, h1Val] at hv
    omega
  · have hv := congrArg Fin.val h
    rw [hpVal, hq] at hv
    omega

/-- The third triangle differs from the
    removed path triangle at the same index. -/
theorem secondStageThirdTriangle_ne_path
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageThirdTriangle n hn i ≠
      secondStagePathTriangle n hn i := by
  classical
  let R := squareRotation n hn i
  let q : Vertex n :=
    squareIndexVertex n hn (n + 1)
  have hq : q.val = n + 1 := by
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  intro heq
  have hmem :
      R q ∈ secondStagePathTriangle n hn i := by
    rw [← heq]
    change
      R q ∈
        ({R (⟨1, by omega⟩ : Vertex n),
          R (⟨2, by omega⟩ : Vertex n),
          R q} : Finset (Vertex n))
    simp
  change
    R q ∈
      ({R (⟨0, by omega⟩ : Vertex n),
        R (⟨2, by omega⟩ : Vertex n),
        R (⟨1, by omega⟩ : Vertex n)}
        : Finset (Vertex n)) at hmem
  simp only [
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hmem
  rcases hmem with h | h | h
  · have hv := congrArg Fin.val (R.injective h)
    rw [hq] at hv
    simp only at hv
    omega
  · have hv := congrArg Fin.val (R.injective h)
    rw [hq] at hv
    simp only at hv
    omega
  · have hv := congrArg Fin.val (R.injective h)
    rw [hq] at hv
    simp only at hv
    omega

/-- The third indexed triangle is
    the unique remaining triangle
    at its center. -/
theorem secondStageCenteredRemaining_eq_singleton
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageCenteredRemaining n hn
        (squareIndexVertex n hn (i.val + 1)) =
      {secondStageThirdTriangle n hn i} := by
  classical
  have hneCanon :=
    secondStageThirdTriangle_ne_canonical
      n hn i
  have hnePath :=
    secondStageThirdTriangle_ne_path
      n hn i
  have hmem :
      secondStageThirdTriangle n hn i ∈
        secondStageCenteredRemaining n hn
          (squareIndexVertex n hn (i.val + 1)) := by
    rw [secondStageCenteredRemaining_used_eq
      n hn i]
    apply Finset.mem_sdiff.mpr
    constructor
    · exact secondStageThirdTriangle_centered
        n hn i
    · intro hremoved
      simp only [
        Finset.mem_insert,
        Finset.mem_singleton
      ] at hremoved
      rcases hremoved with h | h
      · exact hneCanon h
      · exact hnePath h
  have hcard :=
    secondStageCenteredRemaining_card_one
      n hn i
  obtain ⟨u, hu⟩ :=
    Finset.card_eq_one.mp hcard
  have hU :
      secondStageThirdTriangle n hn i ∈
        ({u} : Finset (Finset (Vertex n))) := by
    rw [← hu]
    exact hmem
  have heq :
      secondStageThirdTriangle n hn i = u := by
    simpa only [Finset.mem_singleton] using hU
  rw [← heq] at hu
  exact hu

/-- A center is used exactly when its
    vertex index belongs to 1,...,n. -/
theorem secondStageUsedCenters_mem_iff
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    v ∈ secondStageUsedCenters n hn ↔
      1 ≤ v.val ∧ v.val ≤ n := by
  classical
  constructor
  · intro hv
    unfold secondStageUsedCenters at hv
    obtain ⟨i, _, rfl⟩ :=
      Finset.mem_image.mp hv
    have hval :
        (squareIndexVertex n hn
          (i.val + 1)).val = i.val + 1 := by
      change
        (i.val + 1) % (2 * n) = i.val + 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [hval]
    omega
  · rintro ⟨hv1, hvn⟩
    have hk : v.val - 1 < n := by
      omega
    let i : Fin n := ⟨v.val - 1, hk⟩
    have hi : i.val + 1 = v.val := by
      dsimp [i]
      omega
    have heq :
        squareIndexVertex n hn
          (i.val + 1) = v := by
      apply Fin.ext
      change
        (i.val + 1) % (2 * n) = v.val
      rw [hi]
      exact Nat.mod_eq_of_lt (by omega)
    unfold secondStageUsedCenters
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, heq⟩

/-- The unused centers are vertex zero
    and all vertices with index above n. -/
theorem secondStageUnusedCenters_mem_iff
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n) :
    v ∉ secondStageUsedCenters n hn ↔
      v.val = 0 ∨ n < v.val := by
  rw [secondStageUsedCenters_mem_iff n hn v]
  omega

/-- Every center outside 1,...,n
    retains all three centered triples. -/
theorem secondStageHighCenter_card_three
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (hv : v.val = 0 ∨ n < v.val) :
    (secondStageCenteredRemaining n hn v).card =
      3 := by
  apply secondStageCenteredRemaining_card_three
    n hn v
  exact
    (secondStageUnusedCenters_mem_iff
      n hn v).2 hv

/-- A centered triple is exactly a center
    together with two distinct neighbors. -/
theorem centeredTriple_iff_two_neighbors
    (n : ℕ)
    (v : Vertex n)
    (u : Finset (Vertex n)) :
    u ∈ mobiusCenteredTriples n v ↔
      ∃ a b : Vertex n,
        a ≠ b ∧
        Adjacent n v a ∧
        Adjacent n v b ∧
        u = ({a, b, v} :
          Finset (Vertex n)) := by
  classical
  constructor
  · intro hu
    obtain ⟨s, hs, huEq⟩ :=
      (mem_mobiusCenteredTriples_iff
        n v u).mp hu
    have hpair :=
      (mem_mobiusNeighborPairs_iff
        n v s).mp hs
    have hcard : s.card = 2 := hpair.1
    have hsub := hpair.2
    obtain ⟨a, b, hab, hsEq⟩ :=
      Finset.card_eq_two.mp hcard
    have ha : a ∈ s := by
      rw [hsEq]
      simp
    have hb : b ∈ s := by
      rw [hsEq]
      simp
    have hva : Adjacent n v a :=
      (mem_mobiusNeighbors_iff n v a).mp
        (hsub ha)
    have hvb : Adjacent n v b :=
      (mem_mobiusNeighbors_iff n v b).mp
        (hsub hb)
    refine ⟨a, b, hab, hva, hvb, ?_⟩
    rw [huEq, hsEq]
    ext x
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ]
    tauto
  · rintro ⟨a, b, hab, hva, hvb, rfl⟩
    exact centeredTriple_of_two_neighbors
      n v a b hab hva hvb

/-- A triangle remains at an unaffected
    center iff it consists of that center
    and two distinct adjacent vertices. -/
theorem secondStageUnusedTriangle_iff
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (hv : v ∉ secondStageUsedCenters n hn)
    (u : Finset (Vertex n)) :
    u ∈ secondStageCenteredRemaining n hn v ↔
      ∃ a b : Vertex n,
        a ≠ b ∧
        Adjacent n v a ∧
        Adjacent n v b ∧
        u = ({a, b, v} :
          Finset (Vertex n)) := by
  rw [secondStageCenteredRemaining_unused_eq
    n hn v hv]
  exact centeredTriple_iff_two_neighbors n v u

/-- The three neighbors of a vertex
    in the second half of the Mobius ladder,
    expressed as rotations of the
    three neighbors of vertex n. -/
theorem secondStageSecondHalf_neighbors
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    mobiusNeighbors n
      (⟨n + i.val, by omega⟩ : Vertex n) =
      ({squareRotation n hn i
          (⟨0, by omega⟩ : Vertex n),
        squareRotation n hn i
          (⟨n - 1, by omega⟩ : Vertex n),
        squareRotation n hn i
          (⟨n + 1, by omega⟩ : Vertex n)}
        : Finset (Vertex n)) := by
  classical
  rw [← squareRotation_n_eq_index n hn i]
  rw [mobiusNeighbors_rotation_image_general
    n hn i
    (⟨n, by omega⟩ : Vertex n)]
  rw [mobiusNeighbors_n_eq n hn]
  simp only [
    Finset.image_insert,
    Finset.image_singleton
  ]

/-- Vertex zero is an unused center. -/
theorem secondStageZero_unused
    (n : ℕ) (hn : n ≥ 4) :
    (⟨0, by omega⟩ : Vertex n) ∉
      secondStageUsedCenters n hn := by
  exact
    (secondStageUnusedCenters_mem_iff
      n hn
      (⟨0, by omega⟩ : Vertex n)).2
      (Or.inl rfl)

/-- Every center n+i with i positive
    belongs to the unused group. -/
theorem secondStageSecondHalf_unused
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (hi : 0 < i.val) :
    (⟨n + i.val, by omega⟩ : Vertex n) ∉
      secondStageUsedCenters n hn := by
  apply
    (secondStageUnusedCenters_mem_iff
      n hn
      (⟨n + i.val, by omega⟩ : Vertex n)).2
  right
  change n < n + i.val
  omega

/-- If a vertex has exactly three distinct
    neighbors a, b, c, its centered family
    consists of exactly three triangles. -/
theorem centeredTriples_eq_three_of_neighbors
    (n : ℕ)
    (v a b c : Vertex n)
    (hneighbors :
      mobiusNeighbors n v =
        ({a, b, c} : Finset (Vertex n)))
    (hab : a ≠ b)
    (hac : a ≠ c)
    (hbc : b ≠ c) :
    mobiusCenteredTriples n v =
      ({{a, b, v}, {a, c, v}, {b, c, v}} :
        Finset (Finset (Vertex n))) := by
  classical
  have hva : Adjacent n v a := by
    apply (mem_mobiusNeighbors_iff n v a).mp
    rw [hneighbors]
    simp
  have hvb : Adjacent n v b := by
    apply (mem_mobiusNeighbors_iff n v b).mp
    rw [hneighbors]
    simp
  have hvc : Adjacent n v c := by
    apply (mem_mobiusNeighbors_iff n v c).mp
    rw [hneighbors]
    simp
  ext u
  rw [centeredTriple_iff_two_neighbors n v u]
  constructor
  · rintro ⟨x, y, hxy, hvx, hvy, rfl⟩
    have hx :
        x = a ∨ x = b ∨ x = c := by
      have hm :
          x ∈ mobiusNeighbors n v :=
        (mem_mobiusNeighbors_iff n v x).2 hvx
      rw [hneighbors] at hm
      simpa only [
        Finset.mem_insert,
        Finset.mem_singleton
      ] using hm
    have hy :
        y = a ∨ y = b ∨ y = c := by
      have hm :
          y ∈ mobiusNeighbors n v :=
        (mem_mobiusNeighbors_iff n v y).2 hvy
      rw [hneighbors] at hm
      simpa only [
        Finset.mem_insert,
        Finset.mem_singleton
      ] using hm
    rcases hx with rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl <;>
      simp_all [
        Finset.insert_comm
      ]
  · intro hu
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hu
    rcases hu with h | h | h
    · subst u
      exact ⟨a, b, hab, hva, hvb, rfl⟩
    · subst u
      exact ⟨a, c, hac, hva, hvc, rfl⟩
    · subst u
      exact ⟨b, c, hbc, hvb, hvc, rfl⟩

/-- The three remaining triangles
    centered at vertex zero. -/
theorem secondStageZero_remaining_triangles
    (n : ℕ) (hn : n ≥ 4) :
    secondStageCenteredRemaining n hn
      (⟨0, by omega⟩ : Vertex n) =
      ({{(⟨1, by omega⟩ : Vertex n),
         (⟨n, by omega⟩ : Vertex n),
         (⟨0, by omega⟩ : Vertex n)},
        {(⟨1, by omega⟩ : Vertex n),
         (⟨2 * n - 1, by omega⟩ : Vertex n),
         (⟨0, by omega⟩ : Vertex n)},
        {(⟨n, by omega⟩ : Vertex n),
         (⟨2 * n - 1, by omega⟩ : Vertex n),
         (⟨0, by omega⟩ : Vertex n)}} :
        Finset (Finset (Vertex n))) := by
  classical
  let v : Vertex n := ⟨0, by omega⟩
  let a : Vertex n := ⟨1, by omega⟩
  let b : Vertex n := ⟨n, by omega⟩
  let c : Vertex n := ⟨2 * n - 1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change (1 : ℕ) = n at hv
    omega
  have hac : a ≠ c := by
    intro h
    have hv := congrArg Fin.val h
    change (1 : ℕ) = 2 * n - 1 at hv
    omega
  have hbc : b ≠ c := by
    intro h
    have hv := congrArg Fin.val h
    change n = 2 * n - 1 at hv
    omega
  have hneighbors :
      mobiusNeighbors n v =
        ({a, b, c} : Finset (Vertex n)) := by
    exact mobiusNeighbors_zero_eq n hn
  have hvunused :
      v ∉ secondStageUsedCenters n hn :=
    secondStageZero_unused n hn
  rw [secondStageCenteredRemaining_unused_eq
    n hn v hvunused]
  exact centeredTriples_eq_three_of_neighbors
    n v a b c
    hneighbors hab hac hbc

/-- The three remaining triangles at every
    unused center in the second half
    of the Mobius ladder. -/
theorem secondStageSecondHalf_remaining_triangles
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (hi : 0 < i.val) :
    secondStageCenteredRemaining n hn
      (⟨n + i.val, by omega⟩ : Vertex n) =
      ({{squareRotation n hn i
            (⟨0, by omega⟩ : Vertex n),
         squareRotation n hn i
            (⟨n - 1, by omega⟩ : Vertex n),
         (⟨n + i.val, by omega⟩ : Vertex n)},
        {squareRotation n hn i
            (⟨0, by omega⟩ : Vertex n),
         squareRotation n hn i
            (⟨n + 1, by omega⟩ : Vertex n),
         (⟨n + i.val, by omega⟩ : Vertex n)},
        {squareRotation n hn i
            (⟨n - 1, by omega⟩ : Vertex n),
         squareRotation n hn i
            (⟨n + 1, by omega⟩ : Vertex n),
         (⟨n + i.val, by omega⟩ : Vertex n)}} :
        Finset (Finset (Vertex n))) := by
  classical
  let R := squareRotation n hn i
  let v : Vertex n :=
    ⟨n + i.val, by omega⟩
  let a : Vertex n :=
    R (⟨0, by omega⟩ : Vertex n)
  let b : Vertex n :=
    R (⟨n - 1, by omega⟩ : Vertex n)
  let c : Vertex n :=
    R (⟨n + 1, by omega⟩ : Vertex n)
  have hab : a ≠ b := by
    intro h
    have hbase :
        (⟨0, by omega⟩ : Vertex n) =
          (⟨n - 1, by omega⟩ : Vertex n) :=
      R.injective h
    have hv : (0 : Nat) = n - 1 := by
      simpa using congrArg Fin.val hbase
    omega
  have hac : a ≠ c := by
    intro h
    have hbase :
        (⟨0, by omega⟩ : Vertex n) =
          (⟨n + 1, by omega⟩ : Vertex n) :=
      R.injective h
    have hv : (0 : Nat) = n + 1 := by
      simpa using congrArg Fin.val hbase
    omega
  have hbc : b ≠ c := by
    intro h
    have hbase :
        (⟨n - 1, by omega⟩ : Vertex n) =
          (⟨n + 1, by omega⟩ : Vertex n) :=
      R.injective h
    have hv : n - 1 = n + 1 := by
      simpa using congrArg Fin.val hbase
    omega
  have hneighbors :
      mobiusNeighbors n v =
        ({a, b, c} : Finset (Vertex n)) := by
    exact secondStageSecondHalf_neighbors n hn i
  have hvunused :
      v ∉ secondStageUsedCenters n hn :=
    secondStageSecondHalf_unused n hn i hi
  change
    secondStageCenteredRemaining n hn v =
      ({{a, b, v}, {a, c, v}, {b, c, v}} :
        Finset (Finset (Vertex n)))
  rw [secondStageCenteredRemaining_unused_eq
    n hn v hvunused]
  exact centeredTriples_eq_three_of_neighbors
    n v a b c
    hneighbors hab hac hbc

/-- Every face after the first n
    second-stage collapses has at most
    three vertices. -/
theorem secondStagePathChain_card_le_three
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hu :
      (secondStagePathChain n hn n).IsFace
        (u : Set (Vertex n))) :
    u.card ≤ 3 := by
  have hface :
      (stageComplex n hn n).IsFace
        (u : Set (Vertex n)) := by
    rw [secondStagePathChain_full n hn] at hu
    exact
      ((secondStageAfter_isFace_iff
        n hn
        (Finset.univ : Finset (Fin n))
        (u : Set (Vertex n))).mp hu).1
  exact final_stage_card_le_three
    n hn u hface

/-- The third indexed triangle is a face
    of the complex after the first n
    second-stage collapses. -/
theorem secondStageThirdTriangle_isFace
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStagePathChain n hn n).IsFace
      ((secondStageThirdTriangle n hn i)
        : Set (Vertex n)) := by
  classical
  have hcenter :
      secondStageThirdTriangle n hn i ∈
        secondStageCenteredRemaining n hn
          (squareIndexVertex n hn (i.val + 1)) := by
    rw [secondStageCenteredRemaining_eq_singleton
      n hn i]
    simp
  have hfinal :
      secondStageThirdTriangle n hn i ∈
        secondStageFinalTriangles n hn :=
    ((mem_secondStageCenteredRemaining_iff
      n hn
      (squareIndexVertex n hn (i.val + 1))
      (secondStageThirdTriangle n hn i)).mp
        hcenter).1
  have hremaining :
      secondStageThirdTriangle n hn i ∈
        secondStageRemainingTriangles n hn := by
    rw [← secondStageFinalTriangles_eq_remaining
      n hn]
    exact hfinal
  exact
    ((mem_secondStageRemainingTriangles_iff
      n hn
      (secondStageThirdTriangle n hn i)).mp
        hremaining).2

/-- Candidate edge for the third triangle
    at indices strictly below n - 1. -/
noncomputable def secondStageThirdCycleEdge
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {squareRotation n hn i
      (⟨1, by omega⟩ : Vertex n),
   squareRotation n hn i
      (⟨2, by omega⟩ : Vertex n)}

/-- The candidate edge has exactly
    two distinct vertices. -/
theorem secondStageThirdCycleEdge_card_two
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageThirdCycleEdge n hn i).card = 2 := by
  classical
  let R := squareRotation n hn i
  have h12 :
      (⟨1, by omega⟩ : Vertex n) ≠
      (⟨2, by omega⟩ : Vertex n) := by
    intro h
    have hv : (1 : ℕ) = 2 := by
      simpa using congrArg Fin.val h
    omega
  have hR :
      R (⟨1, by omega⟩ : Vertex n) ≠
      R (⟨2, by omega⟩ : Vertex n) := by
    intro h
    exact h12 (R.injective h)
  change
    ({R (⟨1, by omega⟩ : Vertex n),
      R (⟨2, by omega⟩ : Vertex n)}
      : Finset (Vertex n)).card = 2
  simp [hR]

/-- The candidate edge is contained
    in the corresponding third triangle. -/
theorem secondStageThirdCycleEdge_subset
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageThirdCycleEdge n hn i ⊆
      secondStageThirdTriangle n hn i := by
  classical
  intro x hx
  simp only [
    secondStageThirdCycleEdge,
    secondStageThirdTriangle,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hx ⊢
  tauto

/-- A two-vertex edge contained in exactly
    one triangle of the current complex
    determines an elementary collapse pair. -/
theorem secondStage_free_edge_of_unique_triangle
    (n : ℕ) (hn : n ≥ 4)
    (e t : Finset (Vertex n))
    (he : e.card = 2)
    (ht : t.card = 3)
    (htface :
      (secondStagePathChain n hn n).IsFace
        (t : Set (Vertex n)))
    (hesub : e ⊆ t)
    (hunique :
      ∀ u ∈ secondStageFinalTriangles n hn,
        e ⊆ u → u = t) :
    IsElementaryCollapsePair n
      (secondStagePathChain n hn n) e t := by
  classical
  have hne : e ≠ t := by
    intro h
    have hc := congrArg Finset.card h
    omega
  have hproper : e ⊂ t :=
    ssubset_of_subset_of_ne hesub hne
  have hfacee :
      (secondStagePathChain n hn n).IsFace
        (e : Set (Vertex n)) :=
    (secondStagePathChain n hn n).downward_closed
      (t : Set (Vertex n))
      (e : Set (Vertex n))
      (by
        intro x hx
        exact hesub hx)
      htface
  refine
    ⟨hfacee, htface,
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
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)) := by
      rw [hu_set]
      exact hρ
    have heu : e ⊆ u := by
      intro x hx
      have hxρ : x ∈ ρ := hρe hx
      simp [u, hxρ]
    have hle : u.card ≤ 3 :=
      secondStagePathChain_card_le_three
        n hn u hρu
    have hge : 2 ≤ u.card := by
      have hc := Finset.card_le_card heu
      omega
    have hu3 : u.card = 3 := by
      by_contra hnot
      have h2 : u.card = 2 := by
        omega
      have heq : e = u :=
        Finset.eq_of_subset_of_card_le
          heu (by omega)
      apply hρeq
      calc
        ρ = (u : Set (Vertex n)) :=
          hu_set.symm
        _ = (e : Set (Vertex n)) := by
          rw [← heq]
    have hu_mem :
        u ∈ secondStageFinalTriangles n hn := by
      rw [secondStageFinalTriangles_eq_remaining
        n hn]
      exact
        (mem_secondStageRemainingTriangles_iff
          n hn u).2
          ⟨hu3, hρu⟩
    have hu_t : u = t :=
      hunique u hu_mem heu
    calc
      ρ = (u : Set (Vertex n)) :=
        hu_set.symm
      _ = (t : Set (Vertex n)) :=
        congrArg
          (fun s : Finset (Vertex n) =>
            (s : Set (Vertex n))) hu_t

/-- The selected edge of every third
    indexed triangle is a face of the
    current second-stage complex. -/
theorem secondStageThirdCycleEdge_isFace
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStagePathChain n hn n).IsFace
      ((secondStageThirdCycleEdge n hn i)
        : Set (Vertex n)) := by
  classical
  have htriangle :
      (secondStagePathChain n hn n).IsFace
        ((secondStageThirdTriangle n hn i)
          : Set (Vertex n)) :=
    secondStageThirdTriangle_isFace n hn i
  have hsubset :
      (secondStageThirdCycleEdge n hn i :
        Set (Vertex n)) ⊆
      (secondStageThirdTriangle n hn i :
        Set (Vertex n)) := by
    intro x hx
    exact secondStageThirdCycleEdge_subset
      n hn i hx
  exact
    (secondStagePathChain n hn n).downward_closed
      (secondStageThirdTriangle n hn i :
        Set (Vertex n))
      (secondStageThirdCycleEdge n hn i :
        Set (Vertex n))
      hsubset
      htriangle

/-- Every remaining triangle with an
    indexed used center is the unique
    third triangle at that center. -/
theorem secondStageTriangle_at_used_center_eq_third
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (u : Finset (Vertex n))
    (hu : u ∈ secondStageFinalTriangles n hn)
    (hcenter :
      u ∈ mobiusCenteredTriples n
        (squareIndexVertex n hn (i.val + 1))) :
    u = secondStageThirdTriangle n hn i := by
  classical
  have hmem :
      u ∈ secondStageCenteredRemaining n hn
        (squareIndexVertex n hn (i.val + 1)) :=
    (mem_secondStageCenteredRemaining_iff
      n hn
      (squareIndexVertex n hn (i.val + 1))
      u).2 ⟨hu, hcenter⟩
  rw [secondStageCenteredRemaining_eq_singleton
    n hn i] at hmem
  simpa only [Finset.mem_singleton] using hmem

/-- Both endpoints of the candidate edge
    belong to the used-center family
    when the index is below n - 1. -/
theorem secondStageThirdCycleEdge_endpoints_used
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (hi : i.val + 1 < n) :
    ∀ v ∈ secondStageThirdCycleEdge n hn i,
      v ∈ secondStageUsedCenters n hn := by
  classical
  have hrot1 :
      squareRotation n hn i
        (⟨1, by omega⟩ : Vertex n) =
      squareIndexVertex n hn (i.val + 1) := by
    have hbase :
        (⟨1, by omega⟩ : Vertex n) =
          squareIndexVertex n hn 1 := by
      apply Fin.ext
      change 1 = 1 % (2 * n)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hbase]
    exact squareRotation_index_vertex n hn i 1
  have hrot2 :
      squareRotation n hn i
        (⟨2, by omega⟩ : Vertex n) =
      squareIndexVertex n hn (i.val + 2) := by
    have hbase :
        (⟨2, by omega⟩ : Vertex n) =
          squareIndexVertex n hn 2 := by
      apply Fin.ext
      change 2 = 2 % (2 * n)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hbase]
    exact squareRotation_index_vertex n hn i 2
  have hv1 :
      (squareIndexVertex n hn
        (i.val + 1)).val = i.val + 1 := by
    change
      (i.val + 1) % (2 * n) = i.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hv2 :
      (squareIndexVertex n hn
        (i.val + 2)).val = i.val + 2 := by
    change
      (i.val + 2) % (2 * n) = i.val + 2
    exact Nat.mod_eq_of_lt (by omega)
  have hused1 :
      squareIndexVertex n hn (i.val + 1) ∈
        secondStageUsedCenters n hn := by
    apply
      (secondStageUsedCenters_mem_iff
        n hn _).2
    rw [hv1]
    omega
  have hused2 :
      squareIndexVertex n hn (i.val + 2) ∈
        secondStageUsedCenters n hn := by
    apply
      (secondStageUsedCenters_mem_iff
        n hn _).2
    rw [hv2]
    omega
  intro v hv
  simp only [
    secondStageThirdCycleEdge,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hv
  rcases hv with h | h
  · rw [h, hrot1]
    exact hused1
  · rw [h, hrot2]
    exact hused2

/-- The two endpoints of the selected
    third-cycle edge are adjacent
    in the Mobius ladder. -/
theorem secondStageThirdCycleEdge_adjacent
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    Adjacent n
      (squareRotation n hn i
        (⟨1, by omega⟩ : Vertex n))
      (squareRotation n hn i
        (⟨2, by omega⟩ : Vertex n)) := by
  have hbase :
      Adjacent n
        (⟨1, by omega⟩ : Vertex n)
        (⟨2, by omega⟩ : Vertex n) := by
    unfold Adjacent
    norm_num; omega
  exact
    (squareRotation_adjacent_iff
      n hn i
      (⟨1, by omega⟩ : Vertex n)
      (⟨2, by omega⟩ : Vertex n)).mp
      hbase


/-- If a centered triangle contains the
    selected adjacent edge, its center
    must be one of the edge endpoints. -/
theorem secondStageThirdCycleEdge_center_endpoint
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (u : Finset (Vertex n))
    (v : Vertex n)
    (hcenter :
      u ∈ mobiusCenteredTriples n v)
    (hsubset :
      secondStageThirdCycleEdge n hn i ⊆ u) :
    v = squareRotation n hn i
          (⟨1, by omega⟩ : Vertex n) ∨
    v = squareRotation n hn i
          (⟨2, by omega⟩ : Vertex n) := by
  classical
  let a : Vertex n :=
    squareRotation n hn i
      (⟨1, by omega⟩ : Vertex n)
  let b : Vertex n :=
    squareRotation n hn i
      (⟨2, by omega⟩ : Vertex n)
  have hab : Adjacent n a b :=
    secondStageThirdCycleEdge_adjacent n hn i
  have ha : a ∈ u := by
    apply hsubset
    change a ∈ ({a, b} : Finset (Vertex n))
    simp
  have hb : b ∈ u := by
    apply hsubset
    change b ∈ ({a, b} : Finset (Vertex n))
    simp
  by_cases hva_eq : v = a
  · exact Or.inl hva_eq
  by_cases hvb_eq : v = b
  · exact Or.inr hvb_eq
  have hva : Adjacent n v a :=
    mobiusCenteredTriple_neighbor_of_mem
      n v a u hcenter ha (Ne.symm hva_eq)
  have hvb : Adjacent n v b :=
    mobiusCenteredTriple_neighbor_of_mem
      n v b u hcenter hb (Ne.symm hvb_eq)
  have hbv : Adjacent n b v := by
    unfold Adjacent at hvb ⊢
    tauto
  exact False.elim
    (mobius_no_three_cycles
      n hn a b v hab hbv hva)

/-- Every remaining triangle containing
    the selected edge is centered at
    one of its two endpoints. -/
theorem secondStageThirdCycleEdge_centered_at_endpoint
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (u : Finset (Vertex n))
    (hu : u ∈ secondStageFinalTriangles n hn)
    (hsub :
      secondStageThirdCycleEdge n hn i ⊆ u) :
    u ∈ mobiusCenteredTriples n
      (squareRotation n hn i
        (⟨1, by omega⟩ : Vertex n)) ∨
    u ∈ mobiusCenteredTriples n
      (squareRotation n hn i
        (⟨2, by omega⟩ : Vertex n)) := by
  classical
  obtain ⟨v, hv⟩ :=
    secondStageFinalTriangles_has_center
      n hn u hu
  have hcenter :=
    secondStageThirdCycleEdge_center_endpoint
      n hn i u v hv hsub
  rcases hcenter with h | h
  · left
    rw [← h]
    exact hv
  · right
    rw [← h]
    exact hv

/-- The next indexed third triangle does
    not contain the previous indexed center. -/
theorem secondStageThirdTriangle_next_avoids_previous
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (hi : i.val + 1 < n) :
    squareRotation n hn i
        (⟨1, by omega⟩ : Vertex n) ∉
      secondStageThirdTriangle n hn
        (⟨i.val + 1, hi⟩ : Fin n) := by
  classical
  let j : Fin n := ⟨i.val + 1, hi⟩
  let p : Vertex n :=
    squareRotation n hn i
      (⟨1, by omega⟩ : Vertex n)
  let a : Vertex n :=
    squareRotation n hn j
      (⟨1, by omega⟩ : Vertex n)
  let b : Vertex n :=
    squareRotation n hn j
      (⟨2, by omega⟩ : Vertex n)
  let c : Vertex n :=
    squareRotation n hn j
      (squareIndexVertex n hn (n + 1))
  have hbase1 :
      (⟨1, by omega⟩ : Vertex n) =
        squareIndexVertex n hn 1 := by
    apply Fin.ext
    change 1 = 1 % (2 * n)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hbase2 :
      (⟨2, by omega⟩ : Vertex n) =
        squareIndexVertex n hn 2 := by
    apply Fin.ext
    change 2 = 2 % (2 * n)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hp :
      p.val = i.val + 1 := by
    change
      (squareRotation n hn i
        (⟨1, by omega⟩ : Vertex n)).val =
          i.val + 1
    rw [hbase1]
    rw [squareRotation_index_vertex n hn i 1]
    change
      (i.val + 1) % (2 * n) = i.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  have ha :
      a.val = j.val + 1 := by
    change
      (squareRotation n hn j
        (⟨1, by omega⟩ : Vertex n)).val =
          j.val + 1
    rw [hbase1]
    rw [squareRotation_index_vertex n hn j 1]
    change
      (j.val + 1) % (2 * n) = j.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hb :
      b.val = j.val + 2 := by
    change
      (squareRotation n hn j
        (⟨2, by omega⟩ : Vertex n)).val =
          j.val + 2
    rw [hbase2]
    rw [squareRotation_index_vertex n hn j 2]
    change
      (j.val + 2) % (2 * n) = j.val + 2
    exact Nat.mod_eq_of_lt (by omega)
  have hc :
      c.val = (j.val + (n + 1)) % (2 * n) := by
    change
      (squareRotation n hn j
        (squareIndexVertex n hn (n + 1))).val =
          (j.val + (n + 1)) % (2 * n)
    rw [squareRotation_index_vertex n hn j (n + 1)]
    rfl
  intro hmem
  change p ∈ ({a, b, c} :
    Finset (Vertex n)) at hmem
  simp only [
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hmem
  rcases hmem with h | h | h
  · have hv := congrArg Fin.val h
    rw [hp, ha] at hv
    dsimp [j] at hv
    omega
  · have hv := congrArg Fin.val h
    rw [hp, hb] at hv
    dsimp [j] at hv
    omega
  · have hv := congrArg Fin.val h
    rw [hp, hc] at hv
    dsimp [j] at hv
    by_cases hlt :
        i.val + 1 + (n + 1) < 2 * n
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · have heq :
          i.val + 1 + (n + 1) = 2 * n := by
        omega
      rw [heq, Nat.mod_self] at hv
      omega

/-- For indices below n - 1, the selected
    edge belongs to exactly one remaining
    triangle of the second-stage complex. -/
theorem secondStageThirdCycleEdge_unique_triangle
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (hi : i.val + 1 < n)
    (u : Finset (Vertex n))
    (hu : u ∈ secondStageFinalTriangles n hn)
    (hsub :
      secondStageThirdCycleEdge n hn i ⊆ u) :
    u = secondStageThirdTriangle n hn i := by
  classical
  let j : Fin n := ⟨i.val + 1, hi⟩
  have hbase1 :
      (⟨1, by omega⟩ : Vertex n) =
        squareIndexVertex n hn 1 := by
    apply Fin.ext
    change 1 = 1 % (2 * n)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hbase2 :
      (⟨2, by omega⟩ : Vertex n) =
        squareIndexVertex n hn 2 := by
    apply Fin.ext
    change 2 = 2 % (2 * n)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hrot1 :
      squareRotation n hn i
        (⟨1, by omega⟩ : Vertex n) =
      squareIndexVertex n hn (i.val + 1) := by
    rw [hbase1]
    exact squareRotation_index_vertex n hn i 1
  have hrot2 :
      squareRotation n hn i
        (⟨2, by omega⟩ : Vertex n) =
      squareIndexVertex n hn (i.val + 2) := by
    rw [hbase2]
    exact squareRotation_index_vertex n hn i 2
  have hindex :
      i.val + 2 = j.val + 1 := by
    dsimp [j]
  have hcenters :=
    secondStageThirdCycleEdge_centered_at_endpoint
      n hn i u hu hsub
  rcases hcenters with hc | hc
  · rw [hrot1] at hc
    exact
      secondStageTriangle_at_used_center_eq_third
        n hn i u hu hc
  · rw [hrot2, hindex] at hc
    have huEq :
        u = secondStageThirdTriangle n hn j :=
      secondStageTriangle_at_used_center_eq_third
        n hn j u hu hc
    have hprevious :
        squareRotation n hn i
          (⟨1, by omega⟩ : Vertex n) ∈ u := by
      apply hsub
      simp [secondStageThirdCycleEdge]
    rw [huEq] at hprevious
    exact False.elim
      ((secondStageThirdTriangle_next_avoids_previous
        n hn i hi) hprevious)

/-- Every indexed third triangle below
    the final index admits an elementary
    collapse along its selected edge. -/
theorem secondStageThirdCycleEdge_collapse_pair
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (hi : i.val + 1 < n) :
    IsElementaryCollapsePair n
      (secondStagePathChain n hn n)
      (secondStageThirdCycleEdge n hn i)
      (secondStageThirdTriangle n hn i) := by
  classical
  have hlocal :
      secondStageThirdTriangle n hn i ∈
        secondStageCenteredRemaining n hn
          (squareIndexVertex n hn (i.val + 1)) := by
    rw [secondStageCenteredRemaining_eq_singleton
      n hn i]
    simp
  have hfinal :
      secondStageThirdTriangle n hn i ∈
        secondStageFinalTriangles n hn :=
    ((mem_secondStageCenteredRemaining_iff
      n hn
      (squareIndexVertex n hn (i.val + 1))
      (secondStageThirdTriangle n hn i)).mp
        hlocal).1
  have hremaining :
      secondStageThirdTriangle n hn i ∈
        secondStageRemainingTriangles n hn := by
    rw [← secondStageFinalTriangles_eq_remaining
      n hn]
    exact hfinal
  have hcard :
      (secondStageThirdTriangle n hn i).card =
        3 :=
    ((mem_secondStageRemainingTriangles_iff
      n hn
      (secondStageThirdTriangle n hn i)).mp
        hremaining).1
  apply secondStage_free_edge_of_unique_triangle
    n hn
    (secondStageThirdCycleEdge n hn i)
    (secondStageThirdTriangle n hn i)
    (secondStageThirdCycleEdge_card_two n hn i)
    hcard
    (secondStageThirdTriangle_isFace n hn i)
    (secondStageThirdCycleEdge_subset n hn i)
  intro u hu hsub
  exact secondStageThirdCycleEdge_unique_triangle
    n hn i hi u hu hsub

/-- Distinct indices determine distinct
    third-stage triangles. -/
theorem secondStageThirdTriangle_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStageThirdTriangle n hn) := by
  classical
  intro i j hij
  have hi :
      secondStageThirdTriangle n hn i ∈
        mobiusCenteredTriples n
          (squareIndexVertex n hn
            (i.val + 1)) :=
    secondStageThirdTriangle_centered n hn i
  have hj :
      secondStageThirdTriangle n hn i ∈
        mobiusCenteredTriples n
          (squareIndexVertex n hn
            (j.val + 1)) := by
    rw [hij]
    exact secondStageThirdTriangle_centered
      n hn j
  have hcenters :
      squareIndexVertex n hn (i.val + 1) =
        squareIndexVertex n hn (j.val + 1) :=
    mobiusCenteredTriple_unique_center
      n hn
      (squareIndexVertex n hn (i.val + 1))
      (squareIndexVertex n hn (j.val + 1))
      (secondStageThirdTriangle n hn i)
      hi hj
  exact
    (secondStageCenterIndex_injective n hn)
      hcenters

/-- Distinct indices determine distinct
    selected third-cycle edges. -/
theorem secondStageThirdCycleEdge_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStageThirdCycleEdge n hn) := by
  classical
  let a : Fin n → Vertex n :=
    fun k =>
      squareRotation n hn k
        (⟨1, by omega⟩ : Vertex n)
  let b : Fin n → Vertex n :=
    fun k =>
      squareRotation n hn k
        (⟨2, by omega⟩ : Vertex n)
  have haVal (k : Fin n) :
      (a k).val = k.val + 1 := by
    dsimp [a]
    have hbase :
        (⟨1, by omega⟩ : Vertex n) =
          squareIndexVertex n hn 1 := by
      apply Fin.ext
      change 1 = 1 % (2 * n)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hbase]
    rw [squareRotation_index_vertex n hn k 1]
    change
      (k.val + 1) % (2 * n) = k.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hbVal (k : Fin n) :
      (b k).val = k.val + 2 := by
    dsimp [b]
    have hbase :
        (⟨2, by omega⟩ : Vertex n) =
          squareIndexVertex n hn 2 := by
      apply Fin.ext
      change 2 = 2 % (2 * n)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hbase]
    rw [squareRotation_index_vertex n hn k 2]
    change
      (k.val + 2) % (2 * n) = k.val + 2
    exact Nat.mod_eq_of_lt (by omega)
  intro i j hij
  have hmemA :
      a i ∈ secondStageThirdCycleEdge n hn j := by
    rw [← hij]
    change a i ∈
      ({a i, b i} : Finset (Vertex n))
    simp
  have hmemB :
      b i ∈ secondStageThirdCycleEdge n hn j := by
    rw [← hij]
    change b i ∈
      ({a i, b i} : Finset (Vertex n))
    simp
  have hA :
      a i = a j ∨ a i = b j := by
    change a i ∈
      ({a j, b j} : Finset (Vertex n))
      at hmemA
    simpa only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] using hmemA
  have hB :
      b i = a j ∨ b i = b j := by
    change b i ∈
      ({a j, b j} : Finset (Vertex n))
      at hmemB
    simpa only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] using hmemB
  rcases hA with hAA | hAB
  · have hv := congrArg Fin.val hAA
    rw [haVal i, haVal j] at hv
    apply Fin.ext
    omega
  · rcases hB with hBA | hBB
    · have hv1 := congrArg Fin.val hAB
      have hv2 := congrArg Fin.val hBA
      rw [haVal i, hbVal j] at hv1
      rw [hbVal i, haVal j] at hv2
      apply Fin.ext
      omega
    · have hv := congrArg Fin.val hBB
      rw [hbVal i, hbVal j] at hv
      apply Fin.ext
      omega

/-- Every indexed third triangle
    has exactly three vertices. -/
theorem secondStageThirdTriangle_card_three
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageThirdTriangle n hn i).card = 3 := by
  classical
  have hlocal :
      secondStageThirdTriangle n hn i ∈
        secondStageCenteredRemaining n hn
          (squareIndexVertex n hn (i.val + 1)) := by
    rw [secondStageCenteredRemaining_eq_singleton
      n hn i]
    simp
  have hfinal :
      secondStageThirdTriangle n hn i ∈
        secondStageFinalTriangles n hn :=
    ((mem_secondStageCenteredRemaining_iff
      n hn
      (squareIndexVertex n hn (i.val + 1))
      (secondStageThirdTriangle n hn i)).mp
        hlocal).1
  rw [secondStageFinalTriangles_eq_remaining
    n hn] at hfinal
  exact
    ((mem_secondStageRemainingTriangles_iff
      n hn
      (secondStageThirdTriangle n hn i)).mp
        hfinal).1

/-- Two different indexed elementary pairs
    remain compatible after collapsing
    either one of them first. -/
theorem secondStageThirdCyclePairs_compatible
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n)
    (hi : i.val + 1 < n)
    (hj : j.val + 1 < n)
    (hij : i ≠ j) :
    IsElementaryCollapsePair n
      (collapsedComplex n
        (secondStagePathChain n hn n)
        (secondStageThirdCycleEdge n hn j)
        (secondStageThirdTriangle n hn j)
        (secondStageThirdCycleEdge_collapse_pair
          n hn j hj))
      (secondStageThirdCycleEdge n hn i)
      (secondStageThirdTriangle n hn i) := by
  classical
  have hpairi :
      IsElementaryCollapsePair n
        (secondStagePathChain n hn n)
        (secondStageThirdCycleEdge n hn i)
        (secondStageThirdTriangle n hn i) :=
    secondStageThirdCycleEdge_collapse_pair
      n hn i hi
  have hpairj :
      IsElementaryCollapsePair n
        (secondStagePathChain n hn n)
        (secondStageThirdCycleEdge n hn j)
        (secondStageThirdTriangle n hn j) :=
    secondStageThirdCycleEdge_collapse_pair
      n hn j hj
  have hdistinct :
      secondStageThirdTriangle n hn i ≠
        secondStageThirdTriangle n hn j := by
    intro h
    exact hij
      ((secondStageThirdTriangle_injective
        n hn) h)
  exact
    edge_triangle_pairs_compatible
      n
      (secondStagePathChain n hn n)
      (secondStageThirdCycleEdge n hn i)
      (secondStageThirdTriangle n hn i)
      (secondStageThirdCycleEdge n hn j)
      (secondStageThirdTriangle n hn j)
      hpairi
      hpairj
      (secondStageThirdCycleEdge_card_two
        n hn i)
      (secondStageThirdTriangle_card_three
        n hn i)
      (secondStageThirdCycleEdge_card_two
        n hn j)
      (secondStageThirdTriangle_card_three
        n hn j)
      hdistinct

/-- The selected edge of one indexed
    triangle cannot be contained in
    a different indexed third triangle. -/
theorem secondStageThirdCycleEdge_not_subset_other
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n)
    (hi : i.val + 1 < n)
    (hij : i ≠ j) :
    ¬ secondStageThirdCycleEdge n hn i ⊆
        secondStageThirdTriangle n hn j := by
  classical
  intro hsub
  have hcard :
      (secondStageThirdTriangle n hn j).card = 3 :=
    secondStageThirdTriangle_card_three
      n hn j
  have hface :
      (secondStagePathChain n hn n).IsFace
        ((secondStageThirdTriangle n hn j)
          : Set (Vertex n)) :=
    secondStageThirdTriangle_isFace
      n hn j
  have hfinal :
      secondStageThirdTriangle n hn j ∈
        secondStageFinalTriangles n hn := by
    rw [secondStageFinalTriangles_eq_remaining
      n hn]
    exact
      (mem_secondStageRemainingTriangles_iff
        n hn
        (secondStageThirdTriangle n hn j)).2
        ⟨hcard, hface⟩
  have heq :
      secondStageThirdTriangle n hn j =
        secondStageThirdTriangle n hn i :=
    secondStageThirdCycleEdge_unique_triangle
      n hn i hi
      (secondStageThirdTriangle n hn j)
      hfinal hsub
  have hji : j = i :=
    (secondStageThirdTriangle_injective
      n hn) heq
  exact hij hji.symm

/-- Valid indices for the third-cycle
    elementary collapse pairs. -/
def secondStageThirdCycleIndices
    (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter
    (fun i => i.val + 1 < n)

/-- Characterization of valid indices. -/
theorem mem_secondStageThirdCycleIndices_iff
    (n : ℕ) (i : Fin n) :
    i ∈ secondStageThirdCycleIndices n ↔
      i.val + 1 < n := by
  simp [secondStageThirdCycleIndices]

/-- All edges and triangles removed
    by a finite family of third-cycle
    elementary collapse pairs. -/
noncomputable def secondStageThirdCycleRemoved
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    Finset (Finset (Vertex n)) :=
  S.biUnion (fun i =>
    {secondStageThirdCycleEdge n hn i,
     secondStageThirdTriangle n hn i})

/-- A face belongs to the removed family
    exactly when it is an indexed edge
    or its corresponding triangle. -/
theorem mem_secondStageThirdCycleRemoved_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (u : Finset (Vertex n)) :
    u ∈ secondStageThirdCycleRemoved n hn S ↔
      ∃ i ∈ S,
        u = secondStageThirdCycleEdge n hn i ∨
        u = secondStageThirdTriangle n hn i := by
  classical
  unfold secondStageThirdCycleRemoved
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, hmem⟩
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hmem
    exact ⟨i, hi, hmem⟩
  · rintro ⟨i, hi, hmem⟩
    refine ⟨i, hi, ?_⟩
    simpa only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] using hmem

/-- Initially, no third-cycle
    faces have been removed. -/
theorem secondStageThirdCycleRemoved_empty
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdCycleRemoved n hn ∅ = ∅ := by
  classical
  simp [secondStageThirdCycleRemoved]

/-- Adding an index adds its edge
    and triangle to the removed family. -/
theorem secondStageThirdCycleRemoved_insert
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n) :
    secondStageThirdCycleRemoved n hn
        (insert i S) =
      ({secondStageThirdCycleEdge n hn i,
        secondStageThirdTriangle n hn i} :
          Finset (Finset (Vertex n))) ∪
        secondStageThirdCycleRemoved n hn S := by
  classical
  simp [secondStageThirdCycleRemoved]

/-- Every member of the removed family
    is a face of the starting complex. -/
theorem secondStageThirdCycleRemoved_isFace
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (u : Finset (Vertex n))
    (hu :
      u ∈ secondStageThirdCycleRemoved
        n hn S) :
    (secondStagePathChain n hn n).IsFace
      (u : Set (Vertex n)) := by
  classical
  obtain ⟨i, hi, h⟩ :=
    (mem_secondStageThirdCycleRemoved_iff
      n hn S u).mp hu
  rcases h with h | h
  · rw [h]
    exact secondStageThirdCycleEdge_isFace
      n hn i
  · rw [h]
    exact secondStageThirdTriangle_isFace
      n hn i

/-- Removed faces are upward closed
    relative to the starting complex,
    provided all selected indices are valid. -/
theorem secondStageThirdCycleRemoved_upward
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n)
    (s t : Finset (Vertex n))
    (hs :
      s ∈ secondStageThirdCycleRemoved n hn S)
    (hst : s ⊆ t)
    (htface :
      (secondStagePathChain n hn n).IsFace
        (t : Set (Vertex n))) :
    t ∈ secondStageThirdCycleRemoved n hn S := by
  classical
  obtain ⟨i, hi, hremoved⟩ :=
    (mem_secondStageThirdCycleRemoved_iff
      n hn S s).mp hs
  have hiValid : i.val + 1 < n :=
    (mem_secondStageThirdCycleIndices_iff
      n i).mp (hvalid hi)
  have he_sub_s :
      secondStageThirdCycleEdge n hn i ⊆ s := by
    rcases hremoved with rfl | rfl
    · exact Finset.Subset.rfl
    · exact secondStageThirdCycleEdge_subset
        n hn i
  have he_sub_t :
      (secondStageThirdCycleEdge n hn i :
        Set (Vertex n)) ⊆
        (t : Set (Vertex n)) := by
    intro x hx
    exact hst (he_sub_s hx)
  have hp :=
    secondStageThirdCycleEdge_collapse_pair
      n hn i hiValid
  have hunique :=
    hp.2.2.2.2.2
      (t : Set (Vertex n))
      htface
      he_sub_t
  apply
    (mem_secondStageThirdCycleRemoved_iff
      n hn S t).2
  refine ⟨i, hi, ?_⟩
  rcases hunique with htedge | httri
  · left
    exact Finset.coe_inj.mp htedge
  · right
    exact Finset.coe_inj.mp httri

/-- A face survives the selected
    third-cycle collapses exactly when
    it belongs to the starting complex
    and has not been removed. -/
def secondStageThirdCycleSurvives
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (u : Finset (Vertex n)) : Prop :=
  (secondStagePathChain n hn n).IsFace
    (u : Set (Vertex n)) ∧
  u ∉ secondStageThirdCycleRemoved n hn S

/-- The surviving face family is
    downward closed for valid
    third-cycle collapse indices. -/
theorem secondStageThirdCycleSurvives_downward
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n)
    (t u : Finset (Vertex n))
    (hu :
      secondStageThirdCycleSurvives
        n hn S u)
    (htu : t ⊆ u) :
    secondStageThirdCycleSurvives
      n hn S t := by
  classical
  change
    (secondStagePathChain n hn n).IsFace
      (u : Set (Vertex n)) ∧
    u ∉ secondStageThirdCycleRemoved n hn S
    at hu
  obtain ⟨huFace, huNotRemoved⟩ := hu
  change
    (secondStagePathChain n hn n).IsFace
      (t : Set (Vertex n)) ∧
    t ∉ secondStageThirdCycleRemoved n hn S
  constructor
  · exact
      (secondStagePathChain n hn n).downward_closed
        (u : Set (Vertex n))
        (t : Set (Vertex n))
        (by
          intro x hx
          exact htu hx)
        huFace
  · intro htRemoved
    apply huNotRemoved
    exact
      secondStageThirdCycleRemoved_upward
        n hn S hvalid
        t u
        htRemoved
        htu
        huFace

/-- The empty face is never removed
    by any third-cycle collapse pair. -/
theorem secondStageThirdCycleRemoved_empty_not_mem
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    (∅ : Finset (Vertex n)) ∉
      secondStageThirdCycleRemoved n hn S := by
  classical
  intro h
  obtain ⟨i, hi, hface⟩ :=
    (mem_secondStageThirdCycleRemoved_iff
      n hn S ∅).mp h
  rcases hface with he | ht
  · have hcard :=
      secondStageThirdCycleEdge_card_two
        n hn i
    rw [← he] at hcard
    simp at hcard
  · have hcard :=
      secondStageThirdTriangle_card_three
        n hn i
    rw [← ht] at hcard
    simp at hcard

/-- The empty face survives
    all selected third-cycle removals. -/
theorem secondStageThirdCycleSurvives_empty
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    secondStageThirdCycleSurvives
      n hn S ∅ := by
  classical
  unfold secondStageThirdCycleSurvives
  constructor
  · simpa using
      (secondStagePathChain n hn n).empty_face
  · exact
      secondStageThirdCycleRemoved_empty_not_mem
        n hn S

/-- The complex obtained after removing
    a valid finite family of third-cycle
    elementary collapse pairs. -/
noncomputable def secondStageThirdCycleAfter
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n) :
    CutComplex n := by
  classical
  refine {
    IsFace := fun s =>
      secondStageThirdCycleSurvives n hn S
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ s))
    empty_face := ?_
    downward_closed := ?_
  }
  · simpa using
      secondStageThirdCycleSurvives_empty
        n hn S
  · intro s t hts hs
    change
      secondStageThirdCycleSurvives n hn S
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ s))
      at hs
    have hsubset :
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ t)) ⊆
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ s)) := by
      intro x hx
      simp only [
        Finset.mem_filter,
        Finset.mem_univ,
        true_and
      ] at hx ⊢
      exact hts hx
    exact
      secondStageThirdCycleSurvives_downward
        n hn S hvalid
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ t))
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ s))
        hs
        hsubset
/-- Characterization of faces after
    a valid family of third-cycle
    elementary collapses. -/
theorem secondStageThirdCycleAfter_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n)
    (u : Finset (Vertex n)) :
    (secondStageThirdCycleAfter
      n hn S hvalid).IsFace
        (u : Set (Vertex n)) ↔
      (secondStagePathChain n hn n).IsFace
        (u : Set (Vertex n)) ∧
      u ∉ secondStageThirdCycleRemoved
        n hn S := by
  classical
  simp [secondStageThirdCycleAfter,
        secondStageThirdCycleSurvives]

/-- Before any third-cycle collapse,
    every face of the starting complex
    is preserved, and no new face appears. -/
theorem secondStageThirdCycleAfter_empty_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    (secondStageThirdCycleAfter n hn ∅
      (by simp)).IsFace
        (u : Set (Vertex n)) ↔
    (secondStagePathChain n hn n).IsFace
        (u : Set (Vertex n)) := by
  classical
  rw [secondStageThirdCycleAfter_isFace_iff]
  simp [secondStageThirdCycleRemoved_empty]



/-- Two CutComplex structures are equal
    if they have exactly the same faces. -/
private theorem thirdCycle_complex_ext
    {n : ℕ}
    (K L : CutComplex n)
    (h : ∀ s : Set (Vertex n),
      K.IsFace s ↔ L.IsFace s) :
    K = L := by
  cases K with
  | mk f hf hd =>
    cases L with
    | mk g hg he =>
      have hfg : f = g := by
        funext s
        exact propext (h s)
      cases hfg
      rfl

/-- The initial third-cycle complex
    equals the complex before any
    third-cycle collapses. -/
theorem secondStageThirdCycleAfter_empty_eq
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdCycleAfter n hn ∅
      (by simp) =
    secondStagePathChain n hn n := by
  classical
  apply thirdCycle_complex_ext
  intro s
  let u : Finset (Vertex n) :=
    Finset.univ.filter
      (fun x : Vertex n => x ∈ s)
  have hu :
      (u : Set (Vertex n)) = s := by
    ext x
    simp [u]
  have h :=
    secondStageThirdCycleAfter_empty_isFace_iff
      n hn u
  simpa only [hu] using h

/-- An indexed edge and its triangle
    cannot have been removed unless
    their index belongs to S. -/
theorem secondStageThirdCycle_pair_not_removed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    secondStageThirdCycleEdge n hn i ∉
      secondStageThirdCycleRemoved n hn S ∧
    secondStageThirdTriangle n hn i ∉
      secondStageThirdCycleRemoved n hn S := by
  classical
  constructor
  · intro h
    obtain ⟨j, hj, hface⟩ :=
      (mem_secondStageThirdCycleRemoved_iff
        n hn S
        (secondStageThirdCycleEdge n hn i)).mp h
    rcases hface with heq | heq
    · have hij : i = j :=
        (secondStageThirdCycleEdge_injective
          n hn) heq
      apply hi
      rw [hij]
      exact hj
    · have hcardE :=
        secondStageThirdCycleEdge_card_two
          n hn i
      have hcardT :=
        secondStageThirdTriangle_card_three
          n hn j
      rw [heq] at hcardE
      omega
  · intro h
    obtain ⟨j, hj, hface⟩ :=
      (mem_secondStageThirdCycleRemoved_iff
        n hn S
        (secondStageThirdTriangle n hn i)).mp h
    rcases hface with heq | heq
    · have hcardT :=
        secondStageThirdTriangle_card_three
          n hn i
      have hcardE :=
        secondStageThirdCycleEdge_card_two
          n hn j
      rw [heq] at hcardT
      omega
    · have hij : i = j :=
        (secondStageThirdTriangle_injective
          n hn) heq
      apply hi
      rw [hij]
      exact hj

/-- An unused third-cycle collapse pair
    remains elementary after removing
    any valid family of other pairs. -/
theorem secondStageThirdCycle_pair_after
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n)
    (i : Fin n)
    (hi :
      i ∈ secondStageThirdCycleIndices n)
    (hnot : i ∉ S) :
    IsElementaryCollapsePair n
      (secondStageThirdCycleAfter n hn S hvalid)
      (secondStageThirdCycleEdge n hn i)
      (secondStageThirdTriangle n hn i) := by
  classical
  have hiValid : i.val + 1 < n :=
    (mem_secondStageThirdCycleIndices_iff
      n i).mp hi
  have hpair :=
    secondStageThirdCycleEdge_collapse_pair
      n hn i hiValid
  rcases hpair with
    ⟨hfacee, hfacet, hnonempty,
      hproper, hcard, hunique⟩
  have hnotRemoved :=
    secondStageThirdCycle_pair_not_removed
      n hn S i hnot
  refine ⟨?_, ?_, hnonempty,
    hproper, hcard, ?_⟩
  · exact
      (secondStageThirdCycleAfter_isFace_iff
        n hn S hvalid
        (secondStageThirdCycleEdge n hn i)).2
        ⟨hfacee, hnotRemoved.1⟩
  · exact
      (secondStageThirdCycleAfter_isFace_iff
        n hn S hvalid
        (secondStageThirdTriangle n hn i)).2
        ⟨hfacet, hnotRemoved.2⟩
  · intro ρ hρ hρe
    let u : Finset (Vertex n) :=
      Finset.univ.filter
        (fun x : Vertex n => x ∈ ρ)
    have hu_set :
        (u : Set (Vertex n)) = ρ := by
      ext x
      simp [u]
    have hρu :
        (secondStageThirdCycleAfter
          n hn S hvalid).IsFace
          (u : Set (Vertex n)) := by
      rw [hu_set]
      exact hρ
    have hbase_u :
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)) :=
      ((secondStageThirdCycleAfter_isFace_iff
        n hn S hvalid u).mp hρu).1
    have hbase :
        (secondStagePathChain n hn n).IsFace
          ρ := by
      rw [← hu_set]
      exact hbase_u
    exact hunique ρ hbase hρe

/-- Adding one valid index removes
    exactly its selected edge and triangle
    from the current complex. -/
theorem secondStageThirdCycleAfter_insert_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n)
    (i : Fin n)
    (hi :
      i ∈ secondStageThirdCycleIndices n)
    (u : Finset (Vertex n)) :
    (secondStageThirdCycleAfter n hn
      (insert i S)
      (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hvalid hj)).IsFace
          (u : Set (Vertex n)) ↔
    (secondStageThirdCycleAfter
      n hn S hvalid).IsFace
        (u : Set (Vertex n)) ∧
    u ≠ secondStageThirdCycleEdge n hn i ∧
    u ≠ secondStageThirdTriangle n hn i := by
  classical
  rw [secondStageThirdCycleAfter_isFace_iff
    n hn (insert i S)]
  rw [secondStageThirdCycleAfter_isFace_iff
    n hn S hvalid u]
  rw [secondStageThirdCycleRemoved_insert]
  simp only [
    Finset.mem_union,
    Finset.mem_insert,
    Finset.mem_singleton,
    not_or
  ]
  tauto

/-- Adding one unused valid index is
    exactly one elementary collapse
    of the current third-cycle complex. -/
theorem secondStageThirdCycleAfter_insert_eq_collapsed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n)
    (i : Fin n)
    (hi :
      i ∈ secondStageThirdCycleIndices n)
    (hnot : i ∉ S) :
    secondStageThirdCycleAfter n hn
      (insert i S)
      (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hvalid hj) =
    collapsedComplex n
      (secondStageThirdCycleAfter n hn S hvalid)
      (secondStageThirdCycleEdge n hn i)
      (secondStageThirdTriangle n hn i)
      (secondStageThirdCycle_pair_after
        n hn S hvalid i hi hnot) := by
  classical
  apply thirdCycle_complex_ext
  intro s
  let u : Finset (Vertex n) :=
    Finset.univ.filter
      (fun x : Vertex n => x ∈ s)
  have hu :
      (u : Set (Vertex n)) = s := by
    ext x
    simp [u]
  have hstep :=
    secondStageThirdCycleAfter_insert_isFace_iff
      n hn S hvalid i hi u
  have hp :
      IsElementaryCollapsePair n
        (secondStageThirdCycleAfter n hn S hvalid)
        (secondStageThirdCycleEdge n hn i)
        (secondStageThirdTriangle n hn i) :=
    secondStageThirdCycle_pair_after
      n hn S hvalid i hi hnot
  have hcollapsed :
      (collapsedComplex n
        (secondStageThirdCycleAfter n hn S hvalid)
        (secondStageThirdCycleEdge n hn i)
        (secondStageThirdTriangle n hn i)
        hp).IsFace (u : Set (Vertex n)) ↔
      (secondStageThirdCycleAfter
        n hn S hvalid).IsFace
          (u : Set (Vertex n)) ∧
      u ≠ secondStageThirdCycleEdge n hn i ∧
      u ≠ secondStageThirdTriangle n hn i := by
    change
      ((secondStageThirdCycleAfter
          n hn S hvalid).IsFace
            (u : Set (Vertex n)) ∧
       (u : Set (Vertex n)) ≠
         (secondStageThirdCycleEdge n hn i :
           Set (Vertex n)) ∧
       (u : Set (Vertex n)) ≠
         (secondStageThirdTriangle n hn i :
           Set (Vertex n))) ↔
      ((secondStageThirdCycleAfter
          n hn S hvalid).IsFace
            (u : Set (Vertex n)) ∧
       u ≠ secondStageThirdCycleEdge n hn i ∧
       u ≠ secondStageThirdTriangle n hn i)
    simp only [ne_eq, Finset.coe_inj]
  rw [← hu]
  exact hstep.trans hcollapsed.symm

/-- Adding an unused valid third-cycle
    index gives one elementary collapse. -/
theorem secondStageThirdCycle_one_step
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n)
    (i : Fin n)
    (hi :
      i ∈ secondStageThirdCycleIndices n)
    (hnot : i ∉ S) :
    OneStepCollapse n
      (secondStageThirdCycleAfter
        n hn S hvalid)
      (secondStageThirdCycleAfter
        n hn (insert i S)
        (by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hi
          · exact hvalid hj)) := by
  classical
  refine ⟨
    secondStageThirdCycleEdge n hn i,
    secondStageThirdTriangle n hn i,
    secondStageThirdCycle_pair_after
      n hn S hvalid i hi hnot,
    ?_
  ⟩
  exact
    (secondStageThirdCycleAfter_insert_eq_collapsed
      n hn S hvalid i hi hnot).symm


/-- Every valid finite family of
    third-cycle collapse pairs can
    be removed by a finite sequence
    of elementary collapses. -/
theorem secondStageThirdCycle_chain_to
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (hvalid :
      S ⊆ secondStageThirdCycleIndices n) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStagePathChain n hn n)
      (secondStageThirdCycleAfter
        n hn S hvalid) := by
  classical
  have hchain :
      ∀ (T : Finset (Fin n))
        (hT :
          T ⊆ secondStageThirdCycleIndices n),
        Relation.ReflTransGen (OneStepCollapse n)
          (secondStagePathChain n hn n)
          (secondStageThirdCycleAfter
            n hn T hT) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro hT
        rw [secondStageThirdCycleAfter_empty_eq n hn]
    | @insert i T hnot ih =>
        intro hT
        have hTsub :
            T ⊆ secondStageThirdCycleIndices n := by
          intro j hj
          apply hT
          exact Finset.mem_insert_of_mem hj
        have hi :
            i ∈ secondStageThirdCycleIndices n := by
          apply hT
          exact Finset.mem_insert_self i T
        have hprev :=
          ih hTsub
        have hstep :=
          secondStageThirdCycle_one_step
            n hn T hTsub i hi hnot
        exact
          Relation.ReflTransGen.tail
            hprev hstep
  exact hchain S hvalid

/-- The entire valid third-cycle family
    can be removed by a finite sequence
    of elementary collapses. -/
theorem secondStageThirdCycle_full_chain
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStagePathChain n hn n)
      (secondStageThirdCycleAfter
        n hn
        (secondStageThirdCycleIndices n)
        (by
          intro i hi
          exact hi)) := by
  exact
    secondStageThirdCycle_chain_to
      n hn
      (secondStageThirdCycleIndices n)
      (by
        intro i hi
        exact hi)

/-- There are exactly n - 1 valid
    third-cycle collapse indices. -/
theorem secondStageThirdCycleIndices_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleIndices n).card =
      n - 1 := by
  classical
  let f : Fin (n - 1) → Fin n :=
    fun k => ⟨k.val, by omega⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Fin.ext
    simpa [f] using congrArg Fin.val h
  have hset :
      secondStageThirdCycleIndices n =
        (Finset.univ :
          Finset (Fin (n - 1))).image f := by
    ext i
    rw [mem_secondStageThirdCycleIndices_iff]
    constructor
    · intro hi
      apply Finset.mem_image.mpr
      refine ⟨⟨i.val, by omega⟩,
        Finset.mem_univ _, ?_⟩
      apply Fin.ext
      rfl
    · intro hi
      obtain ⟨j, _, hji⟩ :=
        Finset.mem_image.mp hi
      have hv : j.val = i.val := by
        simpa [f] using congrArg Fin.val hji
      have hjbound : j.val < n - 1 :=
        j.isLt
      omega
  calc
    (secondStageThirdCycleIndices n).card =
        ((Finset.univ :
          Finset (Fin (n - 1))).image f).card := by
            rw [hset]
    _ = (Finset.univ :
          Finset (Fin (n - 1))).card :=
            Finset.card_image_of_injective _ hinj
    _ = n - 1 := by simp

/-- The valid third-cycle indices
    are exactly all indices except
    the final one. -/
theorem secondStageThirdCycleIndices_eq_erase_last
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdCycleIndices n =
      (Finset.univ : Finset (Fin n)).erase
        (⟨n - 1, by omega⟩ : Fin n) := by
  classical
  ext i
  rw [mem_secondStageThirdCycleIndices_iff]
  simp only [
    Finset.mem_erase,
    Finset.mem_univ,
    and_true
  ]
  constructor
  · intro hi heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  · intro hne
    have hiLt : i.val < n := i.isLt
    by_contra hbound
    have hv : i.val = n - 1 := by
      omega
    apply hne
    apply Fin.ext
    exact hv

/-- The last third-stage triangle
    consists of vertices 0, n, n+1. -/
theorem secondStageThirdTriangle_last_eq
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdTriangle n hn
      (⟨n - 1, by omega⟩ : Fin n) =
    ({squareIndexVertex n hn n,
      squareIndexVertex n hn (n + 1),
      squareIndexVertex n hn 0} :
      Finset (Vertex n)) := by
  classical
  let j : Fin n := ⟨n - 1, by omega⟩
  have hbase1 :
      (⟨1, by omega⟩ : Vertex n) =
        squareIndexVertex n hn 1 := by
    apply Fin.ext
    change 1 = 1 % (2 * n)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hbase2 :
      (⟨2, by omega⟩ : Vertex n) =
        squareIndexVertex n hn 2 := by
    apply Fin.ext
    change 2 = 2 % (2 * n)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hR1 :
      squareRotation n hn j
        (⟨1, by omega⟩ : Vertex n) =
      squareIndexVertex n hn n := by
    rw [hbase1]
    rw [squareRotation_index_vertex n hn j 1]
    have hv : j.val + 1 = n := by
      dsimp [j]
      omega
    rw [hv]
  have hR2 :
      squareRotation n hn j
        (⟨2, by omega⟩ : Vertex n) =
      squareIndexVertex n hn (n + 1) := by
    rw [hbase2]
    rw [squareRotation_index_vertex n hn j 2]
    have hv : j.val + 2 = n + 1 := by
      dsimp [j]
      omega
    rw [hv]
  have hRq :
      squareRotation n hn j
        (squareIndexVertex n hn (n + 1)) =
      squareIndexVertex n hn 0 := by
    rw [squareRotation_index_vertex
      n hn j (n + 1)]
    apply Fin.ext
    change
      (j.val + (n + 1)) % (2 * n) =
        0 % (2 * n)
    have hv :
        j.val + (n + 1) = 2 * n := by
      dsimp [j]
      omega
    rw [hv]
    simp
  change
    ({squareRotation n hn j
        (⟨1, by omega⟩ : Vertex n),
      squareRotation n hn j
        (⟨2, by omega⟩ : Vertex n),
      squareRotation n hn j
        (squareIndexVertex n hn (n + 1))} :
        Finset (Vertex n)) = _
  rw [hR1, hR2, hRq]

/-- Candidate free edge of the last
    remaining indexed third triangle. -/
noncomputable def secondStageLastEdge
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Vertex n) :=
  {squareIndexVertex n hn 0,
   squareIndexVertex n hn (n + 1)}

/-- The candidate edge has two
    distinct vertices. -/
theorem secondStageLastEdge_card_two
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageLastEdge n hn).card = 2 := by
  classical
  have h0 :
      (squareIndexVertex n hn 0).val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hn1 :
      (squareIndexVertex n hn (n + 1)).val =
        n + 1 := by
    change
      (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hne :
      squareIndexVertex n hn 0 ≠
        squareIndexVertex n hn (n + 1) := by
    intro h
    have hv := congrArg Fin.val h
    rw [h0, hn1] at hv
    omega
  simp [secondStageLastEdge, hne]

/-- The candidate edge belongs
    to the last third triangle. -/
theorem secondStageLastEdge_subset
    (n : ℕ) (hn : n ≥ 4) :
    secondStageLastEdge n hn ⊆
      secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n) := by
  classical
  rw [secondStageThirdTriangle_last_eq n hn]
  intro x hx
  simp only [
    secondStageLastEdge,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hx
  rcases hx with rfl | rfl
  · simp
  · simp

/-- The last indexed third triangle
    survives the complete sequence of
    the other third-cycle collapses. -/
theorem secondStageLastTriangle_survives_full_chain
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleAfter n hn
      (secondStageThirdCycleIndices n)
      (by
        intro i hi
        exact hi)).IsFace
      ((secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n))
          : Set (Vertex n)) := by
  classical
  let j : Fin n := ⟨n - 1, by omega⟩
  have hjnot :
      j ∉ secondStageThirdCycleIndices n := by
    intro hj
    have hlt :=
      (mem_secondStageThirdCycleIndices_iff
        n j).mp hj
    dsimp [j] at hlt
    omega
  have hnotRemoved :
      secondStageThirdTriangle n hn j ∉
        secondStageThirdCycleRemoved n hn
          (secondStageThirdCycleIndices n) :=
    (secondStageThirdCycle_pair_not_removed
      n hn
      (secondStageThirdCycleIndices n)
      j hjnot).2
  have hface :
      (secondStagePathChain n hn n).IsFace
        ((secondStageThirdTriangle n hn j)
          : Set (Vertex n)) :=
    secondStageThirdTriangle_isFace n hn j
  exact
    (secondStageThirdCycleAfter_isFace_iff
      n hn
      (secondStageThirdCycleIndices n)
      (by
        intro i hi
        exact hi)
      (secondStageThirdTriangle n hn j)).2
      ⟨hface, hnotRemoved⟩

/-- The candidate edge of the last
    indexed triangle survives the
    complete third-cycle collapse chain. -/
theorem secondStageLastEdge_isFace_full_chain
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleAfter n hn
      (secondStageThirdCycleIndices n)
      (by
        intro i hi
        exact hi)).IsFace
      ((secondStageLastEdge n hn)
        : Set (Vertex n)) := by
  classical
  have htriangle :
      (secondStageThirdCycleAfter n hn
        (secondStageThirdCycleIndices n)
        (by
          intro i hi
          exact hi)).IsFace
        ((secondStageThirdTriangle n hn
          (⟨n - 1, by omega⟩ : Fin n))
          : Set (Vertex n)) :=
    secondStageLastTriangle_survives_full_chain
      n hn
  have hsubset :
      (secondStageLastEdge n hn :
        Set (Vertex n)) ⊆
      (secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n) :
          Set (Vertex n)) := by
    intro x hx
    exact secondStageLastEdge_subset
      n hn hx
  exact
    (secondStageThirdCycleAfter n hn
      (secondStageThirdCycleIndices n)
      (by
        intro i hi
        exact hi)).downward_closed
      (secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n) :
          Set (Vertex n))
      (secondStageLastEdge n hn :
        Set (Vertex n))
      hsubset
      htriangle

/-- Any common neighbor of vertices
    0 and n+1 is either 1 or n. -/
theorem secondStageLastEdge_common_neighbor
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (ha :
      Adjacent n v
        (squareIndexVertex n hn 0))
    (hb :
      Adjacent n v
        (squareIndexVertex n hn (n + 1))) :
    v = squareIndexVertex n hn 1 ∨
    v = squareIndexVertex n hn n := by
  have h0 :
      (squareIndexVertex n hn 0).val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hn1 :
      (squareIndexVertex n hn (n + 1)).val =
        n + 1 := by
    change
      (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  have h1 :
      (squareIndexVertex n hn 1).val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hnval :
      (squareIndexVertex n hn n).val = n := by
    change n % (2 * n) = n
    exact Nat.mod_eq_of_lt (by omega)
  unfold Adjacent at ha hb
  rw [h0] at ha
  rw [hn1] at hb
  have hvbound : v.val < 2 * n := v.isLt
  have hv :
      v.val = 1 ∨ v.val = n := by
    rcases ha with ⟨_, ha⟩
    rcases hb with ⟨_, hb⟩
    omega
  rcases hv with hv | hv
  · left
    apply Fin.ext
    rw [h1]
    exact hv
  · right
    apply Fin.ext
    rw [hnval]
    exact hv

/-- The two endpoints of the last
    candidate edge are not adjacent
    in the Mobius ladder. -/
theorem secondStageLastEdge_nonadjacent
    (n : ℕ) (hn : n ≥ 4) :
    ¬ Adjacent n
      (squareIndexVertex n hn 0)
      (squareIndexVertex n hn (n + 1)) := by
  have h0 :
      (squareIndexVertex n hn 0).val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hn1 :
      (squareIndexVertex n hn (n + 1)).val =
        n + 1 := by
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  intro h
  unfold Adjacent at h
  rw [h0, hn1] at h
  omega

/-- A centered triangle containing the
    last candidate edge can only be
    centered at vertex 1 or vertex n. -/
theorem secondStageLastEdge_center_cases
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (v : Vertex n)
    (hcenter :
      u ∈ mobiusCenteredTriples n v)
    (hsub :
      secondStageLastEdge n hn ⊆ u) :
    v = squareIndexVertex n hn 1 ∨
    v = squareIndexVertex n hn n := by
  classical
  let a : Vertex n :=
    squareIndexVertex n hn 0
  let b : Vertex n :=
    squareIndexVertex n hn (n + 1)
  have hab : a ≠ b := by
    intro h
    have hc :=
      secondStageLastEdge_card_two n hn
    change
      ({a, b} : Finset (Vertex n)).card = 2
      at hc
    rw [h] at hc
    simp at hc
  have ha : a ∈ u := by
    apply hsub
    change a ∈ ({a, b} : Finset (Vertex n))
    simp
  have hb : b ∈ u := by
    apply hsub
    change b ∈ ({a, b} : Finset (Vertex n))
    simp
  have hnonadj : ¬ Adjacent n a b :=
    secondStageLastEdge_nonadjacent n hn
  have hane : a ≠ v := by
    intro hav
    have hbne : b ≠ v := by
      intro hbv
      exact hab (hav.trans hbv.symm)
    have hvb : Adjacent n v b :=
      mobiusCenteredTriple_neighbor_of_mem
        n v b u hcenter hb hbne
    rw [← hav] at hvb
    exact hnonadj hvb
  have hbne : b ≠ v := by
    intro hbv
    have hane' : a ≠ v := by
      intro hav
      exact hab (hav.trans hbv.symm)
    have hva : Adjacent n v a :=
      mobiusCenteredTriple_neighbor_of_mem
        n v a u hcenter ha hane'
    rw [← hbv] at hva
    have hab_adj : Adjacent n a b := by
      unfold Adjacent at hva ⊢
      tauto
    exact hnonadj hab_adj
  have hva : Adjacent n v a :=
    mobiusCenteredTriple_neighbor_of_mem
      n v a u hcenter ha hane
  have hvb : Adjacent n v b :=
    mobiusCenteredTriple_neighbor_of_mem
      n v b u hcenter hb hbne
  exact secondStageLastEdge_common_neighbor
    n hn v hva hvb

/-- The first indexed third triangle
    has vertices 1, 2, and n+1. -/
theorem secondStageThirdTriangle_zero_eq
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdTriangle n hn
      (⟨0, by omega⟩ : Fin n) =
    ({squareIndexVertex n hn 1,
      squareIndexVertex n hn 2,
      squareIndexVertex n hn (n + 1)} :
        Finset (Vertex n)) := by
  classical
  let j : Fin n := ⟨0, by omega⟩
  have hbase1 :
      (⟨1, by omega⟩ : Vertex n) =
        squareIndexVertex n hn 1 := by
    apply Fin.ext
    change 1 = 1 % (2 * n)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hbase2 :
      (⟨2, by omega⟩ : Vertex n) =
        squareIndexVertex n hn 2 := by
    apply Fin.ext
    change 2 = 2 % (2 * n)
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hR1 :
      squareRotation n hn j
        (⟨1, by omega⟩ : Vertex n) =
      squareIndexVertex n hn 1 := by
    rw [hbase1]
    rw [squareRotation_index_vertex n hn j 1]
  have hR2 :
      squareRotation n hn j
        (⟨2, by omega⟩ : Vertex n) =
      squareIndexVertex n hn 2 := by
    rw [hbase2]
    rw [squareRotation_index_vertex n hn j 2]
  have hRq :
      squareRotation n hn j
        (squareIndexVertex n hn (n + 1)) =
      squareIndexVertex n hn (n + 1) := by
    rw [squareRotation_index_vertex n hn j (n + 1)]
    simp [j]
  change
    ({squareRotation n hn j
        (⟨1, by omega⟩ : Vertex n),
      squareRotation n hn j
        (⟨2, by omega⟩ : Vertex n),
      squareRotation n hn j
        (squareIndexVertex n hn (n + 1))} :
        Finset (Vertex n)) = _
  rw [hR1, hR2, hRq]

/-- The last candidate edge is not
    contained in the first indexed
    third-stage triangle. -/
theorem secondStageLastEdge_not_subset_zero
    (n : ℕ) (hn : n ≥ 4) :
    ¬ secondStageLastEdge n hn ⊆
      secondStageThirdTriangle n hn
        (⟨0, by omega⟩ : Fin n) := by
  classical
  have h0 :
      (squareIndexVertex n hn 0).val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have h1 :
      (squareIndexVertex n hn 1).val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h2 :
      (squareIndexVertex n hn 2).val = 2 := by
    change 2 % (2 * n) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have hn1 :
      (squareIndexVertex n hn (n + 1)).val =
        n + 1 := by
    change (n + 1) % (2 * n) = n + 1
    exact Nat.mod_eq_of_lt (by omega)
  intro hsub
  have hmem :
      squareIndexVertex n hn 0 ∈
        secondStageThirdTriangle n hn
          (⟨0, by omega⟩ : Fin n) := by
    apply hsub
    simp [secondStageLastEdge]
  rw [secondStageThirdTriangle_zero_eq
    n hn] at hmem
  simp only [
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hmem
  rcases hmem with h | h | h
  · have hv := congrArg Fin.val h
    rw [h0, h1] at hv
    omega
  · have hv := congrArg Fin.val h
    rw [h0, h2] at hv
    omega
  · have hv := congrArg Fin.val h
    rw [h0, hn1] at hv
    omega

/-- The last candidate edge is contained
    in exactly one triangle of the
    second-stage final triangle family. -/
theorem secondStageLastEdge_unique_triangle
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hu :
      u ∈ secondStageFinalTriangles n hn)
    (hsub :
      secondStageLastEdge n hn ⊆ u) :
    u = secondStageThirdTriangle n hn
      (⟨n - 1, by omega⟩ : Fin n) := by
  classical
  obtain ⟨v, hv⟩ :=
    secondStageFinalTriangles_has_center
      n hn u hu
  have hcases :=
    secondStageLastEdge_center_cases
      n hn u v hv hsub
  rcases hcases with hfirst | hlast
  · -- The center cannot be vertex 1.
    rw [hfirst] at hv
    have hcenter0 :
        u ∈ mobiusCenteredTriples n
          (squareIndexVertex n hn
            ((⟨0, by omega⟩ : Fin n).val + 1)) := by
      simpa using hv
    have heq :
        u = secondStageThirdTriangle n hn
          (⟨0, by omega⟩ : Fin n) :=
      secondStageTriangle_at_used_center_eq_third
        n hn
        (⟨0, by omega⟩ : Fin n)
        u hu hcenter0
    have hbad :
        secondStageLastEdge n hn ⊆
          secondStageThirdTriangle n hn
            (⟨0, by omega⟩ : Fin n) := by
      rw [← heq]
      exact hsub
    exact False.elim
      ((secondStageLastEdge_not_subset_zero
        n hn) hbad)
  · -- The center must be vertex n.
    rw [hlast] at hv
    let j : Fin n := ⟨n - 1, by omega⟩
    have hjval :
        j.val + 1 = n := by
      dsimp [j]
      omega
    have hcenterLast :
        u ∈ mobiusCenteredTriples n
          (squareIndexVertex n hn
            (j.val + 1)) := by
      rw [hjval]
      exact hv
    change
      u = secondStageThirdTriangle n hn j
    exact
      secondStageTriangle_at_used_center_eq_third
        n hn j u hu hcenterLast

/-- The last indexed third triangle
    admits an elementary collapse
    along its selected candidate edge
    in the starting third-cycle complex. -/
theorem secondStageLastEdge_base_collapse_pair
    (n : ℕ) (hn : n ≥ 4) :
    IsElementaryCollapsePair n
      (secondStagePathChain n hn n)
      (secondStageLastEdge n hn)
      (secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n)) := by
  classical
  let j : Fin n := ⟨n - 1, by omega⟩
  exact
    secondStage_free_edge_of_unique_triangle
      n hn
      (secondStageLastEdge n hn)
      (secondStageThirdTriangle n hn j)
      (secondStageLastEdge_card_two n hn)
      (secondStageThirdTriangle_card_three
        n hn j)
      (secondStageThirdTriangle_isFace
        n hn j)
      (secondStageLastEdge_subset n hn)
      (secondStageLastEdge_unique_triangle n hn)

/-- The last third-cycle collapse pair
    remains elementary after all other
    indexed third-cycle collapses. -/
theorem secondStageLastEdge_final_collapse_pair
    (n : ℕ) (hn : n ≥ 4) :
    IsElementaryCollapsePair n
      (secondStageThirdCycleAfter n hn
        (secondStageThirdCycleIndices n)
        (by
          intro i hi
          exact hi))
      (secondStageLastEdge n hn)
      (secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n)) := by
  classical
  have hpair :=
    secondStageLastEdge_base_collapse_pair
      n hn
  rcases hpair with
    ⟨hfacee, hfacet, hnonempty,
      hproper, hcard, hunique⟩
  refine ⟨?_, ?_, hnonempty,
    hproper, hcard, ?_⟩
  · exact
      secondStageLastEdge_isFace_full_chain
        n hn
  · exact
      secondStageLastTriangle_survives_full_chain
        n hn
  · intro ρ hρ hρe
    let u : Finset (Vertex n) :=
      Finset.univ.filter
        (fun x : Vertex n => x ∈ ρ)
    have hu_set :
        (u : Set (Vertex n)) = ρ := by
      ext x
      simp [u]
    have hρu :
        (secondStageThirdCycleAfter n hn
          (secondStageThirdCycleIndices n)
          (by
            intro i hi
            exact hi)).IsFace
          (u : Set (Vertex n)) := by
      rw [hu_set]
      exact hρ
    have hbase_u :
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)) :=
      ((secondStageThirdCycleAfter_isFace_iff
        n hn
        (secondStageThirdCycleIndices n)
        (by
          intro i hi
          exact hi)
        u).mp hρu).1
    have hbase :
        (secondStagePathChain n hn n).IsFace
          ρ := by
      rw [← hu_set]
      exact hbase_u
    exact hunique ρ hbase hρe

/-- The complete third-cycle collapse
    sequence, including the last
    remaining indexed triangle. -/
theorem secondStageThirdCycle_complete_chain
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStagePathChain n hn n)
      (collapsedComplex n
        (secondStageThirdCycleAfter n hn
          (secondStageThirdCycleIndices n)
          (by
            intro i hi
            exact hi))
        (secondStageLastEdge n hn)
        (secondStageThirdTriangle n hn
          (⟨n - 1, by omega⟩ : Fin n))
        (secondStageLastEdge_final_collapse_pair
          n hn)) := by
  classical
  apply Relation.ReflTransGen.tail
    (secondStageThirdCycle_full_chain n hn)
  refine ⟨
    secondStageLastEdge n hn,
    secondStageThirdTriangle n hn
      (⟨n - 1, by omega⟩ : Fin n),
    secondStageLastEdge_final_collapse_pair n hn,
    ?_
  ⟩
  rfl

/-- The complex obtained after all
    third-cycle elementary collapses,
    including the last triangle. -/
noncomputable def secondStageThirdCycleFinal
    (n : ℕ) (hn : n ≥ 4) :
    CutComplex n :=
  collapsedComplex n
    (secondStageThirdCycleAfter n hn
      (secondStageThirdCycleIndices n)
      (by
        intro i hi
        exact hi))
    (secondStageLastEdge n hn)
    (secondStageThirdTriangle n hn
      (⟨n - 1, by omega⟩ : Fin n))
    (secondStageLastEdge_final_collapse_pair
      n hn)

/-- The complete third-cycle collapse
    sequence reaches the named
    final complex. -/
theorem secondStageThirdCycle_reaches_final
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStagePathChain n hn n)
      (secondStageThirdCycleFinal n hn) := by
  exact secondStageThirdCycle_complete_chain
    n hn

/-- Exact characterization of the faces
    in the final third-cycle complex. -/
theorem secondStageThirdCycleFinal_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    (secondStageThirdCycleFinal n hn).IsFace
      (u : Set (Vertex n)) ↔
    (secondStagePathChain n hn n).IsFace
      (u : Set (Vertex n)) ∧
    u ∉ secondStageThirdCycleRemoved n hn
      (secondStageThirdCycleIndices n) ∧
    u ≠ secondStageLastEdge n hn ∧
    u ≠ secondStageThirdTriangle n hn
      (⟨n - 1, by omega⟩ : Fin n) := by
  classical
  change
    ((secondStageThirdCycleAfter n hn
        (secondStageThirdCycleIndices n)
        (by simp)).IsFace
          (u : Set (Vertex n)) ∧
     (u : Set (Vertex n)) ≠
       (secondStageLastEdge n hn :
         Set (Vertex n)) ∧
     (u : Set (Vertex n)) ≠
       (secondStageThirdTriangle n hn
         (⟨n - 1, by omega⟩ : Fin n) :
           Set (Vertex n))) ↔
    ((secondStagePathChain n hn n).IsFace
       (u : Set (Vertex n)) ∧
     u ∉ secondStageThirdCycleRemoved n hn
       (secondStageThirdCycleIndices n) ∧
     u ≠ secondStageLastEdge n hn ∧
     u ≠ secondStageThirdTriangle n hn
       (⟨n - 1, by omega⟩ : Fin n))
  rw [secondStageThirdCycleAfter_isFace_iff
    n hn
    (secondStageThirdCycleIndices n)
    (by
      intro j hj
      exact hj)
    u]
  simp only [ne_eq, Finset.coe_inj]
  tauto

/-- All indexed triangles selected
    for the third collapse cycle. -/
noncomputable def secondStageThirdTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  Finset.univ.image
    (secondStageThirdTriangle n hn)

/-- The third collapse cycle selects
    exactly n distinct triangles. -/
theorem secondStageThirdTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdTriangles n hn).card =
      n := by
  classical
  unfold secondStageThirdTriangles
  calc
    (Finset.univ.image
      (secondStageThirdTriangle n hn)).card =
        (Finset.univ : Finset (Fin n)).card := by
          exact
            Finset.card_image_of_injective _
              (secondStageThirdTriangle_injective
                n hn)
    _ = n := by
      simp

/-- Every indexed third-cycle triangle
    belongs to the triangle family of
    the complex before the third cycle. -/
theorem secondStageThirdTriangles_subset_final
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdTriangles n hn ⊆
      secondStageFinalTriangles n hn := by
  classical
  intro u hu
  unfold secondStageThirdTriangles at hu
  obtain ⟨i, _, rfl⟩ :=
    Finset.mem_image.mp hu
  rw [secondStageFinalTriangles_eq_remaining n hn]
  apply
    (mem_secondStageRemainingTriangles_iff
      n hn _).2
  exact ⟨
    secondStageThirdTriangle_card_three n hn i,
    secondStageThirdTriangle_isFace n hn i
  ⟩

/-- A removed face of cardinality three
    must be one of the indexed
    third-cycle triangles. -/
theorem secondStageThirdCycleRemoved_card_three_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hcard : u.card = 3) :
    u ∈ secondStageThirdCycleRemoved n hn
      (secondStageThirdCycleIndices n) ↔
    ∃ i ∈ secondStageThirdCycleIndices n,
      u = secondStageThirdTriangle n hn i := by
  classical
  rw [mem_secondStageThirdCycleRemoved_iff]
  constructor
  · rintro ⟨i, hi, heq⟩
    refine ⟨i, hi, ?_⟩
    rcases heq with hedge | htriangle
    · have hecard :=
        secondStageThirdCycleEdge_card_two
          n hn i
      rw [hedge] at hcard
      omega
    · exact htriangle
  · rintro ⟨i, hi, htriangle⟩
    exact ⟨i, hi, Or.inr htriangle⟩

/-- Every indexed third-cycle triangle
    belongs either to the valid indexed
    family or is the final triangle. -/
theorem mem_secondStageThirdTriangles_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    u ∈ secondStageThirdTriangles n hn ↔
      (∃ i ∈ secondStageThirdCycleIndices n,
        u = secondStageThirdTriangle n hn i) ∨
      u = secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n) := by
  classical
  unfold secondStageThirdTriangles
  constructor
  · intro hu
    obtain ⟨i, _, rfl⟩ :=
      Finset.mem_image.mp hu
    by_cases hi :
        i ∈ secondStageThirdCycleIndices n
    · left
      exact ⟨i, hi, rfl⟩
    · right
      have hnot :
          ¬ i.val + 1 < n := by
        intro hlt
        apply hi
        exact
          (mem_secondStageThirdCycleIndices_iff
            n i).2 hlt
      have hv : i.val = n - 1 := by
        have hbound := i.isLt
        omega
      have hlast :
          i = (⟨n - 1, by omega⟩ : Fin n) := by
        apply Fin.ext
        exact hv
      exact
        congrArg
          (secondStageThirdTriangle n hn)
          hlast
  · intro hu
    rcases hu with ⟨i, hi, heq⟩ | heq
    · subst u
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_univ _, rfl⟩
    · subst u
      exact Finset.mem_image.mpr
        ⟨(⟨n - 1, by omega⟩ : Fin n),
          Finset.mem_univ _, rfl⟩

/-- A three-vertex face survives the
    complete third-cycle collapse exactly
    when it was a face of the starting
    complex and was not one of the
    n selected third-cycle triangles. -/
theorem secondStageThirdCycleFinal_triangle_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hcard : u.card = 3) :
    (secondStageThirdCycleFinal n hn).IsFace
      (u : Set (Vertex n)) ↔
    (secondStagePathChain n hn n).IsFace
      (u : Set (Vertex n)) ∧
    u ∉ secondStageThirdTriangles n hn := by
  classical
  rw [secondStageThirdCycleFinal_isFace_iff]
  have hedge :
      u ≠ secondStageLastEdge n hn := by
    intro he
    have htwo :=
      secondStageLastEdge_card_two n hn
    rw [← he] at htwo
    omega
  have hremoved :
      (u ∈ secondStageThirdCycleRemoved n hn
        (secondStageThirdCycleIndices n) ∨
       u = secondStageThirdTriangle n hn
         (⟨n - 1, by omega⟩ : Fin n)) ↔
      u ∈ secondStageThirdTriangles n hn := by
    rw [
      secondStageThirdCycleRemoved_card_three_iff
        n hn u hcard,
      mem_secondStageThirdTriangles_iff
        n hn u
    ]
  constructor
  · rintro ⟨hbase, hnotRemoved, _, hnotLast⟩
    refine ⟨hbase, ?_⟩
    intro hu
    rcases hremoved.mpr hu with hr | hl
    · exact hnotRemoved hr
    · exact hnotLast hl
  · rintro ⟨hbase, hnotTri⟩
    refine ⟨hbase, ?_, hedge, ?_⟩
    · intro hr
      apply hnotTri
      exact hremoved.mp (Or.inl hr)
    · intro hl
      apply hnotTri
      exact hremoved.mp (Or.inr hl)


/-- The triangles from the previous stage
    which survive the complete third-cycle
    collapse sequence. -/
noncomputable def secondStageThirdCycleFinalTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    (secondStageFinalTriangles n hn).filter
      (fun u =>
        (secondStageThirdCycleFinal n hn).IsFace
          (u : Set (Vertex n)))

/-- The surviving triangle family is
    exactly the original triangle family
    minus the n selected triangles. -/
theorem secondStageThirdCycleFinalTriangles_eq_sdiff
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdCycleFinalTriangles n hn =
      secondStageFinalTriangles n hn \
        secondStageThirdTriangles n hn := by
  classical
  have hbase :
      ∀ u : Finset (Vertex n),
        u ∈ secondStageFinalTriangles n hn →
        u.card = 3 ∧
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)) := by
    intro u hu
    rw [secondStageFinalTriangles_eq_remaining n hn] at hu
    exact (mem_secondStageRemainingTriangles_iff n hn u).mp hu
  ext u
  simp only [secondStageThirdCycleFinalTriangles, Finset.mem_filter,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨hu, hf⟩
    have hb := hbase u hu
    have hsurv :=
      (secondStageThirdCycleFinal_triangle_isFace_iff
        n hn u hb.1).mp hf
    exact ⟨hu, hsurv.2⟩
  · rintro ⟨hu, hnot⟩
    have hb := hbase u hu
    have hf :
        (secondStageThirdCycleFinal n hn).IsFace
          (u : Set (Vertex n)) :=
      (secondStageThirdCycleFinal_triangle_isFace_iff
        n hn u hb.1).mpr ⟨hb.2, hnot⟩
    exact ⟨hu, hf⟩

/-- Exactly 3n three-vertex faces
    remain after the complete
    third-cycle collapse sequence. -/
theorem secondStageThirdCycleFinalTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleFinalTriangles
      n hn).card = 3 * n := by
  classical
  rw [
    secondStageThirdCycleFinalTriangles_eq_sdiff
      n hn
  ]
  have hsub :
      secondStageThirdTriangles n hn ⊆
        secondStageFinalTriangles n hn :=
    secondStageThirdTriangles_subset_final n hn
  have hcount :=
    Finset.card_sdiff_add_card_eq_card hsub
  rw [
    secondStageThirdTriangles_card n hn,
    secondStageFinalTriangles_card n hn
  ] at hcount
  omega

/-- The final triangle family contains
    exactly all three-vertex faces
    of the resulting complex. -/
theorem mem_secondStageThirdCycleFinalTriangles_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    u ∈ secondStageThirdCycleFinalTriangles n hn ↔
      u.card = 3 ∧
      (secondStageThirdCycleFinal n hn).IsFace
        (u : Set (Vertex n)) := by
  classical
  simp only [
    secondStageThirdCycleFinalTriangles,
    Finset.mem_filter
  ]
  constructor
  · rintro ⟨hu, hf⟩
    rw [secondStageFinalTriangles_eq_remaining
      n hn] at hu
    have hc :=
      ((mem_secondStageRemainingTriangles_iff
        n hn u).mp hu).1
    exact ⟨hc, hf⟩
  · rintro ⟨hc, hf⟩
    have hbase :
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)) :=
      ((secondStageThirdCycleFinal_triangle_isFace_iff
        n hn u hc).mp hf).1
    refine ⟨?_, hf⟩
    rw [secondStageFinalTriangles_eq_remaining
      n hn]
    exact
      (mem_secondStageRemainingTriangles_iff
        n hn u).2
        ⟨hc, hbase⟩

/-- All two-vertex faces of the
    complex after the complete
    third-cycle collapse sequence. -/
noncomputable def secondStageThirdCycleFinalEdges
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    (Finset.univ :
      Finset (Finset (Vertex n))).filter
        (fun e =>
          e.card = 2 ∧
          (secondStageThirdCycleFinal n hn).IsFace
            (e : Set (Vertex n)))

/-- Exact characterization of the
    remaining edges in the final
    third-cycle complex. -/
theorem mem_secondStageThirdCycleFinalEdges_iff
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n)) :
    e ∈ secondStageThirdCycleFinalEdges n hn ↔
      e.card = 2 ∧
      (secondStageThirdCycleFinal n hn).IsFace
        (e : Set (Vertex n)) := by
  classical
  simp [secondStageThirdCycleFinalEdges]

/-- A two-vertex face survives the
    complete third-cycle collapse
    exactly when it belongs to the
    starting complex and was not removed. -/
theorem secondStageThirdCycleFinal_edge_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n))
    (hcard : e.card = 2) :
    (secondStageThirdCycleFinal n hn).IsFace
      (e : Set (Vertex n)) ↔
    (secondStagePathChain n hn n).IsFace
      (e : Set (Vertex n)) ∧
    e ∉ secondStageThirdCycleRemoved n hn
      (secondStageThirdCycleIndices n) ∧
    e ≠ secondStageLastEdge n hn := by
  classical
  have hne :
      e ≠ secondStageThirdTriangle n hn
        (⟨n - 1, by omega⟩ : Fin n) := by
    intro heq
    have htri :=
      secondStageThirdTriangle_card_three
        n hn
        (⟨n - 1, by omega⟩ : Fin n)
    rw [← heq] at htri
    omega
  rw [secondStageThirdCycleFinal_isFace_iff
    n hn e]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · rintro ⟨hface, hnotRemoved, hnotLastEdge⟩
    exact ⟨hface, hnotRemoved, hnotLastEdge, hne⟩

/-- A removed face of cardinality two
    must be one of the selected
    third-cycle edges. -/
theorem secondStageThirdCycleRemoved_card_two_iff
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n))
    (hcard : e.card = 2) :
    e ∈ secondStageThirdCycleRemoved n hn
      (secondStageThirdCycleIndices n) ↔
    ∃ i ∈ secondStageThirdCycleIndices n,
      e = secondStageThirdCycleEdge n hn i := by
  classical
  rw [mem_secondStageThirdCycleRemoved_iff]
  constructor
  · rintro ⟨i, hi, heq⟩
    refine ⟨i, hi, ?_⟩
    rcases heq with hedge | htriangle
    · exact hedge
    · have htri :=
        secondStageThirdTriangle_card_three
          n hn i
      rw [htriangle] at hcard
      omega
  · rintro ⟨i, hi, hedge⟩
    exact ⟨i, hi, Or.inl hedge⟩

/-- The final selected edge is distinct
    from every edge removed during
    the first n-1 third-cycle collapses. -/
theorem secondStageLastEdge_ne_selected
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (hi :
      i ∈ secondStageThirdCycleIndices n) :
    secondStageLastEdge n hn ≠
      secondStageThirdCycleEdge n hn i := by
  classical
  have hface :=
    secondStageLastEdge_isFace_full_chain
      n hn
  have hnotRemoved :
      secondStageLastEdge n hn ∉
        secondStageThirdCycleRemoved n hn
          (secondStageThirdCycleIndices n) :=
    ((secondStageThirdCycleAfter_isFace_iff
      n hn
      (secondStageThirdCycleIndices n)
      (by
        intro j hj
        exact hj)
      (secondStageLastEdge n hn)).mp hface).2
  intro heq
  apply hnotRemoved
  exact
    (mem_secondStageThirdCycleRemoved_iff
      n hn
      (secondStageThirdCycleIndices n)
      (secondStageLastEdge n hn)).2
      ⟨i, hi, Or.inl heq⟩

/-- Edges selected by the first
    n-1 third-cycle collapses. -/
noncomputable def secondStageThirdCycleSelectedEdges
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  (secondStageThirdCycleIndices n).image
    (secondStageThirdCycleEdge n hn)

/-- Exactly n-1 distinct edges
    are selected before the final
    third-cycle collapse. -/
theorem secondStageThirdCycleSelectedEdges_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleSelectedEdges
      n hn).card = n - 1 := by
  classical
  unfold secondStageThirdCycleSelectedEdges
  calc
    ((secondStageThirdCycleIndices n).image
      (secondStageThirdCycleEdge n hn)).card =
        (secondStageThirdCycleIndices n).card := by
          exact Finset.card_image_of_injective _
            (secondStageThirdCycleEdge_injective n hn)
    _ = n - 1 :=
      secondStageThirdCycleIndices_card n hn

/-- Membership in the selected edge family. -/
theorem mem_secondStageThirdCycleSelectedEdges_iff
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n)) :
    e ∈ secondStageThirdCycleSelectedEdges n hn ↔
      ∃ i ∈ secondStageThirdCycleIndices n,
        e = secondStageThirdCycleEdge n hn i := by
  classical
  unfold secondStageThirdCycleSelectedEdges
  constructor
  · intro he
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp he
    exact ⟨i, hi, h.symm⟩
  · rintro ⟨i, hi, he⟩
    exact Finset.mem_image.mpr
      ⟨i, hi, he.symm⟩

/-- The last edge is not among
    the previously selected edges. -/
theorem secondStageLastEdge_not_mem_selected
    (n : ℕ) (hn : n ≥ 4) :
    secondStageLastEdge n hn ∉
      secondStageThirdCycleSelectedEdges n hn := by
  classical
  intro h
  obtain ⟨i, hi, heq⟩ :=
    (mem_secondStageThirdCycleSelectedEdges_iff
      n hn (secondStageLastEdge n hn)).mp h
  exact (secondStageLastEdge_ne_selected
    n hn i hi) heq

/-- All edges removed during
    the complete third collapse cycle. -/
noncomputable def secondStageThirdCycleAllRemovedEdges
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  insert (secondStageLastEdge n hn)
    (secondStageThirdCycleSelectedEdges n hn)

/-- Exact membership in the complete
    removed edge family. -/
theorem mem_secondStageThirdCycleAllRemovedEdges_iff
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n)) :
    e ∈ secondStageThirdCycleAllRemovedEdges n hn ↔
      e = secondStageLastEdge n hn ∨
      ∃ i ∈ secondStageThirdCycleIndices n,
        e = secondStageThirdCycleEdge n hn i := by
  classical
  unfold secondStageThirdCycleAllRemovedEdges
  rw [Finset.mem_insert]
  rw [mem_secondStageThirdCycleSelectedEdges_iff]

/-- Exactly n distinct edges are
    removed during the third cycle. -/
theorem secondStageThirdCycleAllRemovedEdges_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleAllRemovedEdges
      n hn).card = n := by
  classical
  unfold secondStageThirdCycleAllRemovedEdges
  rw [Finset.card_insert_of_notMem
    (secondStageLastEdge_not_mem_selected n hn)]
  rw [secondStageThirdCycleSelectedEdges_card n hn]
  omega

/-- An edge survives the complete
    third cycle exactly when it is
    an original edge not selected
    for removal. -/
theorem mem_secondStageThirdCycleFinalEdges_precise_iff
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n)) :
    e ∈ secondStageThirdCycleFinalEdges n hn ↔
      e.card = 2 ∧
      (secondStagePathChain n hn n).IsFace
        (e : Set (Vertex n)) ∧
      e ∉ secondStageThirdCycleAllRemovedEdges
        n hn := by
  classical
  rw [mem_secondStageThirdCycleFinalEdges_iff]
  constructor
  · rintro ⟨hc, hf⟩
    obtain ⟨hb, hnotRem, hnotLast⟩ :=
      (secondStageThirdCycleFinal_edge_isFace_iff
        n hn e hc).mp hf
    refine ⟨hc, hb, ?_⟩
    intro hmem
    rcases
      (mem_secondStageThirdCycleAllRemovedEdges_iff
        n hn e).mp hmem with hl | ⟨i, hi, heq⟩
    · exact hnotLast hl
    · apply hnotRem
      apply
        (secondStageThirdCycleRemoved_card_two_iff
          n hn e hc).2
      exact ⟨i, hi, heq⟩
  · rintro ⟨hc, hb, hnot⟩
    refine ⟨hc, ?_⟩
    apply
      (secondStageThirdCycleFinal_edge_isFace_iff
        n hn e hc).2
    refine ⟨hb, ?_, ?_⟩
    · intro hr
      apply hnot
      apply
        (mem_secondStageThirdCycleAllRemovedEdges_iff
          n hn e).2
      right
      exact
        (secondStageThirdCycleRemoved_card_two_iff
          n hn e hc).mp hr
    · intro hl
      apply hnot
      exact
        (mem_secondStageThirdCycleAllRemovedEdges_iff
          n hn e).2 (Or.inl hl)

/-- All edges in the complex before
    the third cycle of collapses. -/
noncomputable def secondStageThirdCycleBaseEdges
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    (Finset.univ :
      Finset (Finset (Vertex n))).filter
        (fun e =>
          e.card = 2 ∧
          (secondStagePathChain n hn n).IsFace
            (e : Set (Vertex n)))

/-- Exact membership in the base
    edge family. -/
theorem mem_secondStageThirdCycleBaseEdges_iff
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n)) :
    e ∈ secondStageThirdCycleBaseEdges n hn ↔
      e.card = 2 ∧
      (secondStagePathChain n hn n).IsFace
        (e : Set (Vertex n)) := by
  classical
  simp [secondStageThirdCycleBaseEdges]

/-- Every edge removed during the
    third cycle was an edge of the
    complex before that cycle. -/
theorem secondStageThirdCycleAllRemovedEdges_subset_base
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdCycleAllRemovedEdges n hn ⊆
      secondStageThirdCycleBaseEdges n hn := by
  classical
  intro e he
  rcases
    (mem_secondStageThirdCycleAllRemovedEdges_iff
      n hn e).mp he with hlast | hselected
  · rw [hlast]
    apply
      (mem_secondStageThirdCycleBaseEdges_iff
        n hn (secondStageLastEdge n hn)).2
    constructor
    · exact secondStageLastEdge_card_two n hn
    · exact
        (secondStageLastEdge_base_collapse_pair
          n hn).1
  · obtain ⟨i, hi, heq⟩ := hselected
    rw [heq]
    apply
      (mem_secondStageThirdCycleBaseEdges_iff
        n hn
        (secondStageThirdCycleEdge n hn i)).2
    constructor
    · exact
        secondStageThirdCycleEdge_card_two
          n hn i
    · exact
        secondStageThirdCycleEdge_isFace
          n hn i

/-- The final edge family is exactly
    the base edge family minus all
    edges removed in the third cycle. -/
theorem secondStageThirdCycleFinalEdges_eq_sdiff
    (n : ℕ) (hn : n ≥ 4) :
    secondStageThirdCycleFinalEdges n hn =
      secondStageThirdCycleBaseEdges n hn \
        secondStageThirdCycleAllRemovedEdges
          n hn := by
  classical
  ext e
  rw [
    mem_secondStageThirdCycleFinalEdges_precise_iff
      n hn e,
    Finset.mem_sdiff,
    mem_secondStageThirdCycleBaseEdges_iff
      n hn e
  ]
  tauto

/-- The number of surviving edges
    plus n equals the number of
    edges before the third cycle. -/
theorem secondStageThirdCycleFinalEdges_card_add
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleFinalEdges n hn).card +
      n =
    (secondStageThirdCycleBaseEdges n hn).card := by
  classical
  rw [
    secondStageThirdCycleFinalEdges_eq_sdiff
      n hn
  ]
  have hcount :=
    Finset.card_sdiff_add_card_eq_card
      (secondStageThirdCycleAllRemovedEdges_subset_base
        n hn)
  rw [
    secondStageThirdCycleAllRemovedEdges_card
      n hn
  ] at hcount
  exact hcount

/-- Every base edge either survives
    or belongs to the removed family. -/
theorem secondStageThirdCycleBaseEdge_cases
    (n : ℕ) (hn : n ≥ 4)
    (e : Finset (Vertex n)) :
    e ∈ secondStageThirdCycleBaseEdges n hn ↔
      e ∈ secondStageThirdCycleFinalEdges n hn ∨
      e ∈ secondStageThirdCycleAllRemovedEdges n hn := by
  classical
  constructor
  · intro he
    by_cases hr :
        e ∈ secondStageThirdCycleAllRemovedEdges n hn
    · exact Or.inr hr
    · left
      rw [secondStageThirdCycleFinalEdges_eq_sdiff]
      exact Finset.mem_sdiff.mpr ⟨he, hr⟩
  · intro h
    rcases h with hf | hr
    · rw [secondStageThirdCycleFinalEdges_eq_sdiff] at hf
      exact (Finset.mem_sdiff.mp hf).1
    · exact
        secondStageThirdCycleAllRemovedEdges_subset_base
          n hn hr

/-- No removed edge can also
    be a surviving edge. -/
theorem secondStageThirdCycleFinalEdges_disjoint_removed
    (n : ℕ) (hn : n ≥ 4) :
    Disjoint
      (secondStageThirdCycleFinalEdges n hn)
      (secondStageThirdCycleAllRemovedEdges n hn) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e hf hr
  rw [secondStageThirdCycleFinalEdges_eq_sdiff] at hf
  exact (Finset.mem_sdiff.mp hf).2 hr

/-- Exact edge-count difference. -/
theorem secondStageThirdCycleFinalEdges_card_sub
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleFinalEdges n hn).card =
      (secondStageThirdCycleBaseEdges n hn).card - n := by
  have h :=
    secondStageThirdCycleFinalEdges_card_add n hn
  omega

/-- Once the base-edge count is known,
    the final edge-count formula follows. -/
theorem secondStageThirdCycleFinalEdges_count_of_base
    (n : ℕ) (hn : n ≥ 4)
    (hbase :
      (secondStageThirdCycleBaseEdges n hn).card +
        2 * n = 2 * n * n) :
    (secondStageThirdCycleFinalEdges n hn).card +
      3 * n = 2 * n * n := by
  have h :=
    secondStageThirdCycleFinalEdges_card_add n hn
  omega

/-- Every face remaining after the third
    collapse cycle has at most 3 vertices. -/
theorem secondStageFourthCycle_card_le_three
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hu :
      (secondStageThirdCycleFinal n hn).IsFace
        (u : Set (Vertex n))) :
    u.card ≤ 3 := by
  have hbase :=
    ((secondStageThirdCycleFinal_isFace_iff
      n hn u).mp hu).1
  exact secondStagePathChain_card_le_three
    n hn u hbase

/-- The complex after the third cycle
    still contains a triangle. -/
theorem secondStageFourthCycle_has_triangle
    (n : ℕ) (hn : n ≥ 4) :
    ∃ u : Finset (Vertex n),
      u.card = 3 ∧
      (secondStageThirdCycleFinal n hn).IsFace
        (u : Set (Vertex n)) := by
  classical
  have hpos :
      0 <
        (secondStageThirdCycleFinalTriangles
          n hn).card := by
    rw [secondStageThirdCycleFinalTriangles_card
      n hn]
    omega
  obtain ⟨u, hu⟩ :=
    Finset.card_pos.mp hpos
  exact ⟨u,
    (mem_secondStageThirdCycleFinalTriangles_iff
      n hn u).mp hu⟩

/-- Candidate edge for the next
    elementary collapse. -/
noncomputable def secondStageFourthCycleCandidateEdge
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Vertex n) :=
  {squareIndexVertex n hn 1,
   squareIndexVertex n hn (2 * n - 1)}

/-- Candidate triangle centered
    at vertex zero. -/
noncomputable def secondStageFourthCycleCandidateTriangle
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Vertex n) :=
  {squareIndexVertex n hn 0,
   squareIndexVertex n hn 1,
   squareIndexVertex n hn (2 * n - 1)}

/-- The candidate edge has
    exactly two vertices. -/
theorem secondStageFourthCycleCandidateEdge_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFourthCycleCandidateEdge
      n hn).card = 2 := by
  classical
  have h1 :
      (squareIndexVertex n hn 1).val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hl :
      (squareIndexVertex n hn (2 * n - 1)).val =
        2 * n - 1 := by
    change
      (2 * n - 1) % (2 * n) =
        2 * n - 1
    exact Nat.mod_eq_of_lt (by omega)
  have hne :
      squareIndexVertex n hn 1 ≠
        squareIndexVertex n hn (2 * n - 1) := by
    intro h
    have hv := congrArg Fin.val h
    rw [h1, hl] at hv
    omega
  simp [secondStageFourthCycleCandidateEdge, hne]

/-- The candidate edge is contained
    in its selected triangle. -/
theorem secondStageFourthCycleCandidateEdge_subset
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthCycleCandidateEdge n hn ⊆
      secondStageFourthCycleCandidateTriangle
        n hn := by
  classical
  intro x hx
  simp only [
    secondStageFourthCycleCandidateEdge,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hx
  rcases hx with rfl | rfl
  · simp [secondStageFourthCycleCandidateTriangle]
  · simp [secondStageFourthCycleCandidateTriangle]

/-- The endpoints of the fourth-cycle
    candidate edge are not adjacent. -/
theorem secondStageFourthCycleCandidateEdge_nonadjacent
    (n : ℕ) (hn : n ≥ 4) :
    ¬ Adjacent n
      (squareIndexVertex n hn 1)
      (squareIndexVertex n hn (2 * n - 1)) := by
  have h1 :
      (squareIndexVertex n hn 1).val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hl :
      (squareIndexVertex n hn (2 * n - 1)).val =
        2 * n - 1 := by
    change (2 * n - 1) % (2 * n) = 2 * n - 1
    exact Nat.mod_eq_of_lt (by omega)
  intro h
  unfold Adjacent at h
  rw [h1, hl] at h
  omega

/-- Vertex zero is the only common
    neighbor of the two endpoints. -/
theorem secondStageFourthCycleCandidateEdge_common_neighbor
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (ha : Adjacent n v
      (squareIndexVertex n hn 1))
    (hb : Adjacent n v
      (squareIndexVertex n hn (2 * n - 1))) :
    v = squareIndexVertex n hn 0 := by
  have h1 :
      (squareIndexVertex n hn 1).val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hl :
      (squareIndexVertex n hn (2 * n - 1)).val =
        2 * n - 1 := by
    change (2 * n - 1) % (2 * n) = 2 * n - 1
    exact Nat.mod_eq_of_lt (by omega)
  have h0 :
      (squareIndexVertex n hn 0).val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hbound : v.val < 2 * n := v.isLt
  unfold Adjacent at ha hb
  rw [h1] at ha
  rw [hl] at hb
  have hv : v.val = 0 := by
    rcases ha with ⟨_, ha⟩
    rcases hb with ⟨_, hb⟩
    omega
  apply Fin.ext
  rw [h0]
  exact hv

/-- The candidate triangle contains
    exactly three distinct vertices. -/
theorem secondStageFourthCycleCandidateTriangle_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFourthCycleCandidateTriangle
      n hn).card = 3 := by
  classical
  let a := squareIndexVertex n hn 0
  let b := squareIndexVertex n hn 1
  let c := squareIndexVertex n hn (2 * n - 1)
  have ha : a.val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hb : b.val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hc : c.val = 2 * n - 1 := by
    change (2 * n - 1) % (2 * n) = 2 * n - 1
    exact Nat.mod_eq_of_lt (by omega)
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    rw [ha, hb] at hv
    omega
  have hac : a ≠ c := by
    intro h
    have hv := congrArg Fin.val h
    rw [ha, hc] at hv
    omega
  have hbc : b ≠ c := by
    intro h
    have hv := congrArg Fin.val h
    rw [hb, hc] at hv
    omega
  change ({a, b, c} : Finset (Vertex n)).card = 3
  simp [hab, hac, hbc]

/-- The candidate triangle is
    centered at vertex zero. -/
theorem secondStageFourthCycleCandidateTriangle_centered
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthCycleCandidateTriangle n hn ∈
      mobiusCenteredTriples n
        (squareIndexVertex n hn 0) := by
  classical
  let a := squareIndexVertex n hn 1
  let b := squareIndexVertex n hn (2 * n - 1)
  let v := squareIndexVertex n hn 0
  have ha : a.val = 1 := by
    change 1 % (2 * n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hb : b.val = 2 * n - 1 := by
    change (2 * n - 1) % (2 * n) = 2 * n - 1
    exact Nat.mod_eq_of_lt (by omega)
  have hv : v.val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hab : a ≠ b := by
    intro h
    have hval := congrArg Fin.val h
    rw [ha, hb] at hval
    omega
  have hva : Adjacent n v a := by
    unfold Adjacent
    rw [ha, hv]
    constructor
    · omega
    · left
      omega
  have hvb : Adjacent n v b := by
    unfold Adjacent
    rw [hb, hv]
    constructor
    · omega
    · right
      right
      left
      exact ⟨rfl, by omega⟩
  apply
    (centeredTriple_iff_two_neighbors n v
      (secondStageFourthCycleCandidateTriangle n hn)).2
  refine ⟨a, b, hab, hva, hvb, ?_⟩
  ext x
  simp [secondStageFourthCycleCandidateTriangle, a, b, v]; tauto

/-- The fourth-cycle candidate triangle
    belongs to the triangle family
    before the third cycle. -/
theorem secondStageFourthCycleCandidateTriangle_in_base
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthCycleCandidateTriangle n hn ∈
      secondStageFinalTriangles n hn := by
  classical
  let v : Vertex n :=
    squareIndexVertex n hn 0
  have hvunused :
      v ∉ secondStageUsedCenters n hn := by
    exact secondStageZero_unused n hn
  have hrem :
      secondStageFourthCycleCandidateTriangle n hn ∈
        secondStageCenteredRemaining n hn v := by
    rw [secondStageCenteredRemaining_unused_eq
      n hn v hvunused]
    exact
      secondStageFourthCycleCandidateTriangle_centered
        n hn
  exact
    ((mem_secondStageCenteredRemaining_iff
      n hn v
      (secondStageFourthCycleCandidateTriangle n hn)
      ).mp hrem).1

/-- The candidate triangle is a face
    of the complex before the third cycle. -/
theorem secondStageFourthCycleCandidateTriangle_isFace_base
    (n : ℕ) (hn : n ≥ 4) :
    (secondStagePathChain n hn n).IsFace
      ((secondStageFourthCycleCandidateTriangle n hn)
        : Set (Vertex n)) := by
  have hmem :=
    secondStageFourthCycleCandidateTriangle_in_base
      n hn
  rw [secondStageFinalTriangles_eq_remaining
    n hn] at hmem
  exact
    ((mem_secondStageRemainingTriangles_iff
      n hn
      (secondStageFourthCycleCandidateTriangle n hn)
    ).mp hmem).2

/-- The candidate edge is a face
    before the third cycle. -/
theorem secondStageFourthCycleCandidateEdge_isFace_base
    (n : ℕ) (hn : n ≥ 4) :
    (secondStagePathChain n hn n).IsFace
      ((secondStageFourthCycleCandidateEdge n hn)
        : Set (Vertex n)) := by
  have ht :=
    secondStageFourthCycleCandidateTriangle_isFace_base
      n hn
  have hs :
      (secondStageFourthCycleCandidateEdge n hn :
        Set (Vertex n)) ⊆
      (secondStageFourthCycleCandidateTriangle n hn :
        Set (Vertex n)) := by
    intro x hx
    exact
      secondStageFourthCycleCandidateEdge_subset
        n hn hx
  exact
    (secondStagePathChain n hn n).downward_closed
      (secondStageFourthCycleCandidateTriangle n hn :
        Set (Vertex n))
      (secondStageFourthCycleCandidateEdge n hn :
        Set (Vertex n))
      hs ht

/-- The candidate triangle was not
    selected for the third cycle. -/
theorem secondStageFourthCycleCandidateTriangle_not_selected
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthCycleCandidateTriangle n hn ∉
      secondStageThirdTriangles n hn := by
  classical
  intro hselected
  obtain ⟨v, hv, hunique⟩ :=
    secondStageFinalTriangles_unique_center
      n hn
      (secondStageFourthCycleCandidateTriangle n hn)
      (secondStageFourthCycleCandidateTriangle_in_base
        n hn)
  have hc0 :
      secondStageFourthCycleCandidateTriangle n hn ∈
        mobiusCenteredTriples n
          (squareIndexVertex n hn 0) :=
    secondStageFourthCycleCandidateTriangle_centered
      n hn
  unfold secondStageThirdTriangles at hselected
  obtain ⟨i, _, hti⟩ :=
    Finset.mem_image.mp hselected
  have hci :
      secondStageFourthCycleCandidateTriangle n hn ∈
        mobiusCenteredTriples n
          (squareIndexVertex n hn (i.val + 1)) := by
    rw [← hti]
    exact secondStageThirdTriangle_centered n hn i
  have hcenters :
      squareIndexVertex n hn 0 =
        squareIndexVertex n hn (i.val + 1) := by
    calc
      squareIndexVertex n hn 0 = v :=
        hunique _ hc0
      _ = squareIndexVertex n hn (i.val + 1) :=
        (hunique _ hci).symm
  have h0 :
      (squareIndexVertex n hn 0).val = 0 := by
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hiBound : i.val < n := i.isLt
  have hiVal :
      (squareIndexVertex n hn (i.val + 1)).val =
        i.val + 1 := by
    change
      (i.val + 1) % (2 * n) = i.val + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hv := congrArg Fin.val hcenters
  rw [h0, hiVal] at hv
  omega

/-- The candidate triangle survives
    the complete third cycle. -/
theorem secondStageFourthCycleCandidateTriangle_isFace_final
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleFinal n hn).IsFace
      ((secondStageFourthCycleCandidateTriangle n hn)
        : Set (Vertex n)) := by
  apply
    (secondStageThirdCycleFinal_triangle_isFace_iff
      n hn
      (secondStageFourthCycleCandidateTriangle n hn)
      (secondStageFourthCycleCandidateTriangle_card
        n hn)).2
  constructor
  · exact
      secondStageFourthCycleCandidateTriangle_isFace_base
        n hn
  · exact
      secondStageFourthCycleCandidateTriangle_not_selected
        n hn

/-- The candidate edge also survives
    the complete third cycle. -/
theorem secondStageFourthCycleCandidateEdge_isFace_final
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageThirdCycleFinal n hn).IsFace
      ((secondStageFourthCycleCandidateEdge n hn)
        : Set (Vertex n)) := by
  have ht :=
    secondStageFourthCycleCandidateTriangle_isFace_final
      n hn
  have hs :
      (secondStageFourthCycleCandidateEdge n hn :
        Set (Vertex n)) ⊆
      (secondStageFourthCycleCandidateTriangle n hn :
        Set (Vertex n)) := by
    intro x hx
    exact
      secondStageFourthCycleCandidateEdge_subset
        n hn hx
  exact
    (secondStageThirdCycleFinal n hn).downward_closed
      (secondStageFourthCycleCandidateTriangle n hn :
        Set (Vertex n))
      (secondStageFourthCycleCandidateEdge n hn :
        Set (Vertex n))
      hs ht

/-- The candidate belongs to the complete
    final triangle and edge families. -/
theorem secondStageFourthCycleCandidate_membership
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthCycleCandidateTriangle n hn ∈
      secondStageThirdCycleFinalTriangles n hn ∧
    secondStageFourthCycleCandidateEdge n hn ∈
      secondStageThirdCycleFinalEdges n hn := by
  constructor
  · apply
      (mem_secondStageThirdCycleFinalTriangles_iff
        n hn
        (secondStageFourthCycleCandidateTriangle n hn)).2
    exact ⟨
      secondStageFourthCycleCandidateTriangle_card n hn,
      secondStageFourthCycleCandidateTriangle_isFace_final
        n hn⟩
  · apply
      (mem_secondStageThirdCycleFinalEdges_iff
        n hn
        (secondStageFourthCycleCandidateEdge n hn)).2
    exact ⟨
      secondStageFourthCycleCandidateEdge_card n hn,
      secondStageFourthCycleCandidateEdge_isFace_final
        n hn⟩

/-- The candidate edge belongs to only
    one triangle before the third cycle. -/
theorem secondStageFourthCycleCandidateEdge_unique_triangle_base
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hu : u ∈ secondStageFinalTriangles n hn)
    (hsub :
      secondStageFourthCycleCandidateEdge n hn ⊆ u) :
    u = secondStageFourthCycleCandidateTriangle n hn := by
  classical
  obtain ⟨v, hcenter⟩ :=
    secondStageFinalTriangles_has_center n hn u hu
  let a := squareIndexVertex n hn 1
  let b := squareIndexVertex n hn (2 * n - 1)
  let v0 := squareIndexVertex n hn 0
  have hab : a ≠ b := by
    intro h
    have hc :=
      secondStageFourthCycleCandidateEdge_card n hn
    change ({a, b} : Finset (Vertex n)).card = 2 at hc
    rw [h] at hc
    simp at hc
  have ha : a ∈ u := hsub (by
    simp only [secondStageFourthCycleCandidateEdge,
      Finset.mem_insert, Finset.mem_singleton]
    exact Or.inl rfl)
  have hb : b ∈ u := hsub (by
    simp only [secondStageFourthCycleCandidateEdge,
      Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr rfl)
  have hnonadj : ¬ Adjacent n a b :=
    secondStageFourthCycleCandidateEdge_nonadjacent n hn
  have hane : a ≠ v := by
    intro hav
    have hbne : b ≠ v := by
      intro hbv
      exact hab (hav.trans hbv.symm)
    have hvb : Adjacent n v b :=
      mobiusCenteredTriple_neighbor_of_mem
        n v b u hcenter hb hbne
    rw [← hav] at hvb
    exact hnonadj hvb
  have hbne : b ≠ v := by
    intro hbv
    have hane' : a ≠ v := by
      intro hav
      exact hab (hav.trans hbv.symm)
    have hva : Adjacent n v a :=
      mobiusCenteredTriple_neighbor_of_mem
        n v a u hcenter ha hane'
    rw [← hbv] at hva
    have habadj : Adjacent n a b := by
      unfold Adjacent at hva ⊢
      tauto
    exact hnonadj habadj
  have hva : Adjacent n v a :=
    mobiusCenteredTriple_neighbor_of_mem
      n v a u hcenter ha hane
  have hvb : Adjacent n v b :=
    mobiusCenteredTriple_neighbor_of_mem
      n v b u hcenter hb hbne
  have hv0 : v = v0 :=
    secondStageFourthCycleCandidateEdge_common_neighbor
      n hn v hva hvb
  have hvmem : v ∈ u := by
    obtain ⟨x, y, hxy, hvx, hvy, heq⟩ :=
      (centeredTriple_iff_two_neighbors n v u).mp
        hcenter
    rw [heq]
    simp
  have ht_sub :
      secondStageFourthCycleCandidateTriangle n hn ⊆
        u := by
    intro x hx
    simp only [
      secondStageFourthCycleCandidateTriangle,
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hx
    rcases hx with h | h | h
    · subst x
      change v0 ∈ u
      rw [← hv0]
      exact hvmem
    · subst x
      exact ha
    · subst x
      exact hb
  have hbase := hu
  rw [secondStageFinalTriangles_eq_remaining n hn]
    at hbase
  have hucard : u.card = 3 :=
    ((mem_secondStageRemainingTriangles_iff
      n hn u).mp hbase).1
  have htcard :=
    secondStageFourthCycleCandidateTriangle_card n hn
  have heq :=
    Finset.eq_of_subset_of_card_le ht_sub
      (by omega)
  exact heq.symm

/-- The candidate is an elementary
    collapse pair in the base complex. -/
theorem secondStageFourthCycleCandidate_base_pair
    (n : ℕ) (hn : n ≥ 4) :
    IsElementaryCollapsePair n
      (secondStagePathChain n hn n)
      (secondStageFourthCycleCandidateEdge n hn)
      (secondStageFourthCycleCandidateTriangle n hn) := by
  classical
  exact
    secondStage_free_edge_of_unique_triangle
      n hn
      (secondStageFourthCycleCandidateEdge n hn)
      (secondStageFourthCycleCandidateTriangle n hn)
      (secondStageFourthCycleCandidateEdge_card n hn)
      (secondStageFourthCycleCandidateTriangle_card n hn)
      (secondStageFourthCycleCandidateTriangle_isFace_base
        n hn)
      (secondStageFourthCycleCandidateEdge_subset n hn)
      (secondStageFourthCycleCandidateEdge_unique_triangle_base
        n hn)

/-- The elementary pair remains valid
    after the complete third cycle. -/
theorem secondStageFourthCycleCandidate_final_pair
    (n : ℕ) (hn : n ≥ 4) :
    IsElementaryCollapsePair n
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthCycleCandidateEdge n hn)
      (secondStageFourthCycleCandidateTriangle n hn) := by
  classical
  have hp :=
    secondStageFourthCycleCandidate_base_pair n hn
  rcases hp with
    ⟨he, ht, hnonempty, hproper, hcard, hunique⟩
  refine ⟨?_, ?_, hnonempty, hproper, hcard, ?_⟩
  · exact
      secondStageFourthCycleCandidateEdge_isFace_final
        n hn
  · exact
      secondStageFourthCycleCandidateTriangle_isFace_final
        n hn
  · intro ρ hρ hρe
    let u : Finset (Vertex n) :=
      Finset.univ.filter
        (fun x : Vertex n => x ∈ ρ)
    have hu_set :
        (u : Set (Vertex n)) = ρ := by
      ext x
      simp [u]
    have hρu :
        (secondStageThirdCycleFinal n hn).IsFace
          (u : Set (Vertex n)) := by
      rw [hu_set]
      exact hρ
    have hbase_u :
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)) :=
      ((secondStageThirdCycleFinal_isFace_iff
        n hn u).mp hρu).1
    have hbase :
        (secondStagePathChain n hn n).IsFace
          ρ := by
      rw [← hu_set]
      exact hbase_u
    exact hunique ρ hbase hρe

/-- The first elementary collapse
    of the next reduction stage. -/
theorem secondStageFourthCycleCandidate_one_step
    (n : ℕ) (hn : n ≥ 4) :
    OneStepCollapse n
      (secondStageThirdCycleFinal n hn)
      (collapsedComplex n
        (secondStageThirdCycleFinal n hn)
        (secondStageFourthCycleCandidateEdge n hn)
        (secondStageFourthCycleCandidateTriangle n hn)
        (secondStageFourthCycleCandidate_final_pair n hn)) := by
  classical
  refine ⟨
    secondStageFourthCycleCandidateEdge n hn,
    secondStageFourthCycleCandidateTriangle n hn,
    secondStageFourthCycleCandidate_final_pair n hn,
    ?_
  ⟩
  rfl

/-- The complex after the first
    fourth-stage elementary collapse. -/
noncomputable def secondStageFourthCycleFirst
    (n : ℕ) (hn : n ≥ 4) :
    CutComplex n :=
  collapsedComplex n
    (secondStageThirdCycleFinal n hn)
    (secondStageFourthCycleCandidateEdge n hn)
    (secondStageFourthCycleCandidateTriangle n hn)
    (secondStageFourthCycleCandidate_final_pair n hn)

/-- The first fourth-stage reduction
    is an elementary collapse. -/
theorem secondStageFourthCycleFirst_step
    (n : ℕ) (hn : n ≥ 4) :
    OneStepCollapse n
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthCycleFirst n hn) := by
  exact secondStageFourthCycleCandidate_one_step n hn

/-- The new complex is reachable
    from the original third-cycle input. -/
theorem secondStageFourthCycleFirst_reachable
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStagePathChain n hn n)
      (secondStageFourthCycleFirst n hn) := by
  exact Relation.ReflTransGen.tail
    (secondStageThirdCycle_reaches_final n hn)
    (secondStageFourthCycleFirst_step n hn)

/-- Exact face characterization
    after the first fourth-stage collapse. -/
theorem secondStageFourthCycleFirst_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    (secondStageFourthCycleFirst n hn).IsFace
      (u : Set (Vertex n)) ↔
    (secondStageThirdCycleFinal n hn).IsFace
      (u : Set (Vertex n)) ∧
    u ≠ secondStageFourthCycleCandidateEdge n hn ∧
    u ≠ secondStageFourthCycleCandidateTriangle n hn := by
  classical
  change
    ((secondStageThirdCycleFinal n hn).IsFace
      (u : Set (Vertex n)) ∧
     (u : Set (Vertex n)) ≠
       (secondStageFourthCycleCandidateEdge n hn :
         Set (Vertex n)) ∧
     (u : Set (Vertex n)) ≠
       (secondStageFourthCycleCandidateTriangle n hn :
         Set (Vertex n))) ↔ _
  simp only [ne_eq, Finset.coe_inj]

/-- Triangle family after
    the first fourth-stage collapse. -/
noncomputable def secondStageFourthCycleFirstTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) := by
  classical
  exact
    (secondStageThirdCycleFinalTriangles n hn).erase
      (secondStageFourthCycleCandidateTriangle n hn)

/-- The triangle family contains exactly
    all three-vertex faces of the new complex. -/
theorem mem_secondStageFourthCycleFirstTriangles_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    u ∈ secondStageFourthCycleFirstTriangles n hn ↔
      u.card = 3 ∧
      (secondStageFourthCycleFirst n hn).IsFace
        (u : Set (Vertex n)) := by
  classical
  unfold secondStageFourthCycleFirstTriangles
  rw [Finset.mem_erase]
  constructor
  · rintro ⟨hne, hu⟩
    obtain ⟨hc, hf⟩ :=
      (mem_secondStageThirdCycleFinalTriangles_iff
        n hn u).mp hu
    refine ⟨hc, ?_⟩
    apply
      (secondStageFourthCycleFirst_isFace_iff
        n hn u).2
    refine ⟨hf, ?_, hne⟩
    intro he
    have htwo :=
      secondStageFourthCycleCandidateEdge_card n hn
    rw [← he] at htwo
    omega
  · rintro ⟨hc, hf⟩
    obtain ⟨hprev, _, hne⟩ :=
      (secondStageFourthCycleFirst_isFace_iff
        n hn u).mp hf
    exact ⟨hne,
      (mem_secondStageThirdCycleFinalTriangles_iff
        n hn u).2 ⟨hc, hprev⟩⟩

/-- Exactly one triangle was removed
    by the first fourth-stage collapse. -/
theorem secondStageFourthCycleFirstTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFourthCycleFirstTriangles n hn).card +
      1 = 3 * n := by
  classical
  unfold secondStageFourthCycleFirstTriangles
  have hmem :=
    (secondStageFourthCycleCandidate_membership
      n hn).1
  have hcount :=
    Finset.card_erase_add_one hmem
  rw [secondStageThirdCycleFinalTriangles_card
    n hn] at hcount
  exact hcount

/-- Centers for the first family of
    fourth-stage collapse candidates:
    0, n+1, ..., 2n-1. -/
noncomputable def secondStageFourthRimCenter
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Vertex n :=
  squareIndexVertex n hn
    (if i.val = 0 then 0 else n + i.val)

/-- Left rim neighbor of a candidate center. -/
noncomputable def secondStageFourthRimLeft
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Vertex n :=
  squareIndexVertex n hn
    (if i.val = 0 then 2 * n - 1
     else n + i.val - 1)

/-- Right rim neighbor of a candidate center. -/
noncomputable def secondStageFourthRimRight
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Vertex n :=
  squareIndexVertex n hn
    (if i.val = 0 then 1
     else n + i.val + 1)

/-- Indexed candidate edge. -/
noncomputable def secondStageFourthRimEdge
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {secondStageFourthRimRight n hn i,
   secondStageFourthRimLeft n hn i}

/-- Indexed candidate triangle. -/
noncomputable def secondStageFourthRimTriangle
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {secondStageFourthRimCenter n hn i,
   secondStageFourthRimRight n hn i,
   secondStageFourthRimLeft n hn i}

/-- Complete indexed candidate family. -/
noncomputable def secondStageFourthRimTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  Finset.univ.image
    (secondStageFourthRimTriangle n hn)

/-- Complete indexed candidate edge family. -/
noncomputable def secondStageFourthRimEdges
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  Finset.univ.image
    (secondStageFourthRimEdge n hn)

/-- The zero-indexed candidate equals
    the triangle already verified. -/
theorem secondStageFourthRimTriangle_zero
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthRimTriangle n hn
      (⟨0, by omega⟩ : Fin n) =
    secondStageFourthCycleCandidateTriangle n hn := by
  rfl

/-- The zero-indexed edge equals
    the previously verified edge. -/
theorem secondStageFourthRimEdge_zero
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthRimEdge n hn
      (⟨0, by omega⟩ : Fin n) =
    secondStageFourthCycleCandidateEdge n hn := by
  rfl

/-- Positive indices select centers
    in the second half of the ladder. -/
theorem secondStageFourthRimCenter_pos
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) (hi : 0 < i.val) :
    secondStageFourthRimCenter n hn i =
      squareIndexVertex n hn (n + i.val) := by
  simp [secondStageFourthRimCenter,
    Nat.ne_of_gt hi]

/-- A free pair remains free in a
    subcomplex whenever both of its
    faces are still present. -/
theorem elementaryCollapsePair_of_face_inclusion
    (n : ℕ)
    (K L : CutComplex n)
    (e t : Finset (Vertex n))
    (hpair : IsElementaryCollapsePair n K e t)
    (hsub :
      ∀ s : Set (Vertex n),
        L.IsFace s → K.IsFace s)
    (he : L.IsFace (e : Set (Vertex n)))
    (ht : L.IsFace (t : Set (Vertex n))) :
    IsElementaryCollapsePair n L e t := by
  rcases hpair with
    ⟨_, _, hnonempty, hproper, hcard, hunique⟩
  refine ⟨he, ht, hnonempty, hproper,
    hcard, ?_⟩
  intro s hs hse
  exact hunique s (hsub s hs) hse

#check secondStageFourthRimCenter
#check secondStageFourthRimEdge
#check secondStageFourthRimTriangle
#check secondStageFourthRimTriangles
#check secondStageFourthRimEdges
#check secondStageFourthRimTriangle_zero
#check secondStageFourthRimEdge_zero
#check secondStageFourthRimCenter_pos
#check elementaryCollapsePair_of_face_inclusion
#print axioms secondStageFourthRimTriangle_zero
#print axioms elementaryCollapsePair_of_face_inclusion
#check secondStageFourthCycleFirst
#check secondStageFourthCycleFirst_step
#check secondStageFourthCycleFirst_reachable
#check secondStageFourthCycleFirst_isFace_iff
#check secondStageFourthCycleFirstTriangles
#check mem_secondStageFourthCycleFirstTriangles_iff
#check secondStageFourthCycleFirstTriangles_card
#print axioms secondStageFourthCycleFirst_reachable
#print axioms mem_secondStageFourthCycleFirstTriangles_iff
#print axioms secondStageFourthCycleFirstTriangles_card
#check secondStageFourthCycleCandidateEdge_unique_triangle_base
#check secondStageFourthCycleCandidate_base_pair
#check secondStageFourthCycleCandidate_final_pair
#check secondStageFourthCycleCandidate_one_step
#print axioms secondStageFourthCycleCandidate_final_pair
#print axioms secondStageFourthCycleCandidate_one_step
#check secondStageFourthCycleCandidateTriangle_not_selected
#check secondStageFourthCycleCandidateTriangle_isFace_final
#check secondStageFourthCycleCandidateEdge_isFace_final
#check secondStageFourthCycleCandidate_membership
#print axioms secondStageFourthCycleCandidateTriangle_not_selected
#print axioms secondStageFourthCycleCandidate_membership
#check secondStageFourthCycleCandidateTriangle_in_base
#check secondStageFourthCycleCandidateTriangle_isFace_base
#check secondStageFourthCycleCandidateEdge_isFace_base
#print axioms secondStageFourthCycleCandidateTriangle_in_base
#print axioms secondStageFourthCycleCandidateEdge_isFace_base
#check secondStageFourthCycleCandidateEdge_nonadjacent
#check secondStageFourthCycleCandidateEdge_common_neighbor
#check secondStageFourthCycleCandidateTriangle_card
#check secondStageFourthCycleCandidateTriangle_centered
#print axioms secondStageFourthCycleCandidateEdge_common_neighbor
#print axioms secondStageFourthCycleCandidateTriangle_centered
#check secondStageFourthCycle_card_le_three
#check secondStageFourthCycle_has_triangle
#check secondStageFourthCycleCandidateEdge
#check secondStageFourthCycleCandidateTriangle
#check secondStageFourthCycleCandidateEdge_card
#check secondStageFourthCycleCandidateEdge_subset
#print axioms secondStageFourthCycle_has_triangle
#print axioms secondStageFourthCycleCandidateEdge_subset
#check secondStageThirdCycleBaseEdge_cases
#check secondStageThirdCycleFinalEdges_disjoint_removed
#check secondStageThirdCycleFinalEdges_card_sub
#check secondStageThirdCycleFinalEdges_count_of_base
#print axioms secondStageThirdCycleFinalEdges_count_of_base
#check secondStageThirdCycleBaseEdges
#check mem_secondStageThirdCycleBaseEdges_iff
#check secondStageThirdCycleAllRemovedEdges_subset_base
#check secondStageThirdCycleFinalEdges_eq_sdiff
#check secondStageThirdCycleFinalEdges_card_add
#print axioms secondStageThirdCycleFinalEdges_eq_sdiff
#print axioms secondStageThirdCycleFinalEdges_card_add
#check mem_secondStageThirdCycleSelectedEdges_iff
#check secondStageLastEdge_not_mem_selected
#check secondStageThirdCycleAllRemovedEdges
#check mem_secondStageThirdCycleAllRemovedEdges_iff
#check secondStageThirdCycleAllRemovedEdges_card
#check mem_secondStageThirdCycleFinalEdges_precise_iff
#print axioms secondStageThirdCycleAllRemovedEdges_card
#print axioms mem_secondStageThirdCycleFinalEdges_precise_iff
#check secondStageThirdCycleSelectedEdges_card
#print axioms secondStageThirdCycleSelectedEdges_card
#check secondStageLastEdge_ne_selected
#print axioms secondStageLastEdge_ne_selected
#check secondStageThirdCycleRemoved_card_two_iff
#print axioms secondStageThirdCycleRemoved_card_two_iff
#check secondStageThirdCycleFinal_edge_isFace_iff
#print axioms secondStageThirdCycleFinal_edge_isFace_iff
#check secondStageThirdCycleFinalEdges
#check mem_secondStageThirdCycleFinalEdges_iff
#print axioms mem_secondStageThirdCycleFinalEdges_iff
#check mem_secondStageThirdCycleFinalTriangles_iff
#print axioms mem_secondStageThirdCycleFinalTriangles_iff
#check secondStageThirdCycleFinalTriangles_card
#print axioms secondStageThirdCycleFinalTriangles_card
#check secondStageThirdCycleFinalTriangles
#check secondStageThirdCycleFinalTriangles_eq_sdiff
#print axioms secondStageThirdCycleFinalTriangles_eq_sdiff
#check secondStageThirdCycleFinal_triangle_isFace_iff
#print axioms secondStageThirdCycleFinal_triangle_isFace_iff
#check mem_secondStageThirdTriangles_iff
#print axioms mem_secondStageThirdTriangles_iff
#check secondStageThirdCycleRemoved_card_three_iff
#print axioms secondStageThirdCycleRemoved_card_three_iff
#check secondStageThirdTriangles_subset_final
#print axioms secondStageThirdTriangles_subset_final
#check secondStageThirdTriangles
#check secondStageThirdTriangles_card
#print axioms secondStageThirdTriangles_card
#check secondStageThirdCycleFinal_isFace_iff
#print axioms secondStageThirdCycleFinal_isFace_iff
#check secondStageThirdCycleFinal
#check secondStageThirdCycle_reaches_final
#print axioms secondStageThirdCycle_reaches_final
#check secondStageThirdCycle_complete_chain
#print axioms secondStageThirdCycle_complete_chain
#check secondStageLastEdge_final_collapse_pair
#print axioms secondStageLastEdge_final_collapse_pair
#check secondStageLastEdge_base_collapse_pair
#print axioms secondStageLastEdge_base_collapse_pair
#check secondStageLastEdge_unique_triangle
#print axioms secondStageLastEdge_unique_triangle
#check secondStageLastEdge_not_subset_zero
#print axioms secondStageLastEdge_not_subset_zero
#check secondStageThirdTriangle_zero_eq
#print axioms secondStageThirdTriangle_zero_eq
#check secondStageLastEdge_center_cases
#print axioms secondStageLastEdge_center_cases
#check secondStageLastEdge_nonadjacent
#print axioms secondStageLastEdge_nonadjacent
#check secondStageLastEdge_common_neighbor
#print axioms secondStageLastEdge_common_neighbor
#check secondStageLastEdge_isFace_full_chain
#print axioms secondStageLastEdge_isFace_full_chain
#check secondStageLastTriangle_survives_full_chain
#print axioms secondStageLastTriangle_survives_full_chain
#check secondStageLastEdge
#check secondStageLastEdge_card_two
#check secondStageLastEdge_subset
#check secondStageThirdTriangle_last_eq
#print axioms secondStageThirdTriangle_last_eq
#check secondStageThirdCycleIndices_eq_erase_last
#print axioms secondStageThirdCycleIndices_eq_erase_last
#check secondStageThirdCycleIndices_card
#print axioms secondStageThirdCycleIndices_card
#check secondStageThirdCycle_full_chain
#print axioms secondStageThirdCycle_full_chain
#check secondStageThirdCycle_chain_to
#print axioms secondStageThirdCycle_chain_to
#check secondStageThirdCycle_one_step
#print axioms secondStageThirdCycle_one_step
#check secondStageThirdCycleAfter_insert_eq_collapsed
#check secondStageThirdCycleAfter_insert_isFace_iff
#check secondStageThirdCycle_pair_after
#check secondStageThirdCycle_pair_not_removed
#check secondStageThirdCycleAfter_empty_eq
#check secondStageThirdCycleAfter_empty_isFace_iff
#check secondStageThirdCycleAfter_isFace_iff
#check secondStageThirdCycleRemoved_empty_not_mem
#check secondStageThirdCycleSurvives_empty
#check secondStageThirdCycleAfter
#check secondStageThirdCycleSurvives
#check secondStageThirdCycleSurvives_downward
#check secondStageThirdCycleRemoved_upward
#check secondStageThirdCycleRemoved_insert
#check secondStageThirdCycleRemoved_isFace
#check secondStageThirdCycleIndices
#check mem_secondStageThirdCycleIndices_iff
#check secondStageThirdCycleRemoved
#check mem_secondStageThirdCycleRemoved_iff
#check secondStageThirdCycleRemoved_empty
#check secondStageThirdCycleEdge_not_subset_other
#check secondStageThirdTriangle_card_three
#check secondStageThirdCyclePairs_compatible
#check secondStageThirdCycleEdge_injective
#check secondStageThirdTriangle_injective
#check secondStageThirdCycleEdge_collapse_pair
#check secondStageThirdCycleEdge_unique_triangle
#check secondStageThirdTriangle_next_avoids_previous
#check secondStageThirdCycleEdge_centered_at_endpoint
#check secondStageThirdCycleEdge_center_endpoint
#check secondStageThirdCycleEdge_adjacent
#check mobius_no_three_cycles
#check secondStageThirdCycleEdge_endpoints_used
#check secondStageTriangle_at_used_center_eq_third
#check secondStageThirdCycleEdge_isFace
#check secondStage_free_edge_of_unique_triangle
#check secondStageThirdCycleEdge_card_two
#check secondStageThirdCycleEdge_subset
#check secondStageThirdTriangle_isFace
#check secondStagePathChain_card_le_three
#check secondStageSecondHalf_remaining_triangles
#check secondStageZero_remaining_triangles
#check centeredTriples_eq_three_of_neighbors
#check secondStageSecondHalf_neighbors
#check secondStageZero_unused
#check secondStageSecondHalf_unused
#check centeredTriple_iff_two_neighbors
#check secondStageUnusedTriangle_iff
#check secondStageUsedCenters_mem_iff
#check secondStageUnusedCenters_mem_iff
#check secondStageHighCenter_card_three
#check secondStageThirdTriangle_ne_canonical
#check secondStageThirdTriangle_ne_path
#check secondStageCenteredRemaining_eq_singleton
#check secondStageThirdTriangle_centered
#check secondStageCenteredRemaining_used_eq
#check secondStageCenteredRemaining_unused_eq
#check secondStageUsedCenters_card
#check secondStageUnusedCenters_card
#check secondStageCenteredRemoved_eq_empty
#check secondStageCenteredRemaining_card_three
#check secondStageCenteredRemoved_eq_pair
#check secondStageCenteredRemoved_card_two
#check secondStageCenteredRemaining_card_one
#check secondStageCenterIndex_injective
#check secondStagePathTriangle_centered_at_index
#check secondStageAllRemovedTriangles_card
#check canonicalTriangles_disjoint_secondStageRemovedTriangles
#check triangleAt_ne_secondStagePathTriangle
#check triangleAt_centered
#check secondStagePathTriangle_centered
#check secondStageCenteredRemoved
#check secondStageCentered_card_add_removed
#check secondStageCenteredRemaining_eq_sdiff
#check secondStageCenteredRemaining_card_sum
#check secondStageFinalTriangles_eq_centered_union
#check secondStageCenteredRemaining_disjoint
#check secondStageFinalTriangles_has_center
#check secondStageFinalTriangles_unique_center
#check secondStageFinalTriangles_eq_remaining
#check secondStageFinalTriangles_card
#check secondStagePathEdge_card_two
#check mem_secondStageRemainingTriangles_iff
#check secondStageRemovedTriangles_subset_surviving
#check secondStageRemainingTriangles_card
#check secondStagePathTriangle_injective
#check secondStageRemovedTriangles_card
#check secondStagePathChain_removed_triangle
#check secondStagePathChain_zero
#check secondStagePathChain_pair
#check secondStagePathChain_step
#check secondStagePathChain_full
#check secondStageAfter_insert_eq_collapse
#check secondStageAfter_isFace_iff
#check secondStageAfter_pair_of_not_mem
#check secondStageAfter
#check rotated_path_pairs_compatible
#check rotated_path_triangles_injective
#check rotated_small_vertex_val
#check edge_triangle_pairs_compatible
#check elementary_pair_survives_other_collapse
#check rotated_path_elementary_collapse_pair
#check rotated_path_triangle_survives
#check maximal_dual_face_rotated
#check maximal_dual_triangle_survives
#check rotated_surviving_triangle_unique
#check rotated_dual_three_unique_center
#check rotated_path_endpoints_common_neighbor
#check dual_three_zero_two_unique_center
#check dual_three_nonedge_common_neighbor
#check collapse_removes_triangle
#check collapse_preserves_other_triangles
#check finalStage_free_edge_of_unique_triangle
#check finalStagePairs_card_choose
#check survivingTriangles_card_five_mul
#check dualEuler_cycle_rank_formula
#check IsElementaryCollapsePair

end MobiusTopology
