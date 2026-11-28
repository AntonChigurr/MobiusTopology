import MobiusTopology.SequentialFourCycleRotations

/-!
# Classification of Four-Cycles and Four-Faces

Eight original declarations extracted from SequentialCollapses.lean.
Statements and proof bodies are preserved byte for byte.
-/

namespace MobiusTopology

/-- Rotation by i sends vertex zero to vertex i. -/
theorem squareRotation_zero_eq_index
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (squareRotation n hn i)
      (⟨0, by omega⟩ : Vertex n) =
    (⟨i.val, by omega⟩ : Vertex n) := by
  have hzero :
      squareIndexVertex n hn 0 =
        (⟨0, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change 0 % (2 * n) = 0
    exact Nat.mod_eq_of_lt (by omega)
  have hindex :
      squareIndexVertex n hn i.val =
        (⟨i.val, by omega⟩ : Vertex n) := by
    apply Fin.ext
    change i.val % (2 * n) = i.val
    exact Nat.mod_eq_of_lt (by omega)
  have hrot :=
    squareRotation_index_vertex n hn i 0
  simpa only [hzero, Nat.add_zero, hindex]
    using hrot

/-- Every simple four-cycle containing a vertex
    in the first half is a canonical square. -/
theorem four_cycle_first_half_eq_some_square
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (b c d : Vertex n)
    (hib : Adjacent n
      (⟨i.val, by omega⟩ : Vertex n) b)
    (hbc : Adjacent n b c)
    (hcd : Adjacent n c d)
    (hid : Adjacent n
      (⟨i.val, by omega⟩ : Vertex n) d)
    (hbd : b ≠ d)
    (hci :
      c ≠ (⟨i.val, by omega⟩ : Vertex n)) :
    ∃ j : Fin n,
      ({(⟨i.val, by omega⟩ : Vertex n),
        b, c, d} : Finset (Vertex n)) =
      squareAt n hn j := by
  let R := squareRotation n hn i
  let b' : Vertex n := R.symm b
  let c' : Vertex n := R.symm c
  let d' : Vertex n := R.symm d
  have hbase :
      R (⟨0, by omega⟩ : Vertex n) =
        (⟨i.val, by omega⟩ : Vertex n) :=
    squareRotation_zero_eq_index n hn i
  have h0b' :
      Adjacent n
        (R (⟨0, by omega⟩ : Vertex n))
        (R b') := by
    simpa only [b', hbase, R.apply_symm_apply]
      using hib
  have hbc' : Adjacent n (R b') (R c') := by
    simpa only [b', c', R.apply_symm_apply]
      using hbc
  have hcd' : Adjacent n (R c') (R d') := by
    simpa only [c', d', R.apply_symm_apply]
      using hcd
  have h0d' :
      Adjacent n
        (R (⟨0, by omega⟩ : Vertex n))
        (R d') := by
    simpa only [d', hbase, R.apply_symm_apply]
      using hid
  have hbd' : b' ≠ d' := by
    intro heq
    apply hbd
    have h := congrArg R heq
    simpa only [b', d', R.apply_symm_apply]
      using h
  have hc0' :
      c' ≠ (⟨0, by omega⟩ : Vertex n) := by
    intro heq
    apply hci
    have h := congrArg R heq
    simpa only [c', R.apply_symm_apply, hbase]
      using h
  obtain ⟨j, hj⟩ :=
    four_cycle_rotated_zero_eq_some_square
      n hn i b' c' d'
      h0b' hbc' hcd' h0d' hbd' hc0'
  refine ⟨j, ?_⟩
  have hb'' : R b' = b := by
    simp [b']
  have hc'' : R c' = c := by
    simp [c']
  have hd'' : R d' = d := by
    simp [d']
  simpa only [R, hbase, hb'', hc'', hd''] using hj

/-- Every simple four-cycle intersects
    the first half of the Mobius ladder. -/
theorem four_cycle_meets_first_half
    (n : ℕ) (hn : n ≥ 4)
    (a b c d : Vertex n)
    (hab : Adjacent n a b)
    (hbc : Adjacent n b c)
    (hcd : Adjacent n c d)
    (had : Adjacent n a d)
    (hac : a ≠ c)
    (hbd : b ≠ d) :
    a.val < n ∨ b.val < n ∨
    c.val < n ∨ d.val < n := by
  by_contra h
  push Not at h
  rcases h with ⟨ha, hb, hc, hd⟩
  have hacval : a.val ≠ c.val := by
    intro heq
    exact hac (Fin.ext heq)
  have hbdval : b.val ≠ d.val := by
    intro heq
    exact hbd (Fin.ext heq)
  have haTop : a.val < 2 * n := a.isLt
  have hbTop : b.val < 2 * n := b.isLt
  have hcTop : c.val < 2 * n := c.isLt
  have hdTop : d.val < 2 * n := d.isLt
  unfold Adjacent at hab hbc hcd had
  omega

/-- Every vertex in the first half
    is represented by an index in Fin n. -/
theorem first_half_vertex_has_index
    (n : ℕ)
    (a : Vertex n)
    (ha : a.val < n) :
    ∃ i : Fin n,
      a = (⟨i.val, by omega⟩ : Vertex n) := by
  refine ⟨⟨a.val, ha⟩, ?_⟩
  apply Fin.ext
  rfl

/-- Every simple four-cycle of the Mobius ladder
    is one of the canonical indexed squares. -/
theorem four_cycle_eq_some_square
    (n : ℕ) (hn : n ≥ 4)
    (a b c d : Vertex n)
    (hab : Adjacent n a b)
    (hbc : Adjacent n b c)
    (hcd : Adjacent n c d)
    (had : Adjacent n a d)
    (hac : a ≠ c)
    (hbd : b ≠ d) :
    ∃ j : Fin n,
      ({a, b, c, d} : Finset (Vertex n)) =
        squareAt n hn j := by
  have hsymm (x y : Vertex n)
      (hxy : Adjacent n x y) :
      Adjacent n y x := by
    unfold Adjacent at hxy ⊢
    tauto
  have hshift (x y z w : Vertex n) :
      ({x, y, z, w} : Finset (Vertex n)) =
      ({y, z, w, x} : Finset (Vertex n)) := by
    ext v
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ]
    tauto
  rcases four_cycle_meets_first_half
      n hn a b c d
      hab hbc hcd had hac hbd with
    ha | hb | hc | hd
  · -- Case 1: a belongs to the first half.
    obtain ⟨i, hi⟩ :=
      first_half_vertex_has_index n a ha
    simpa [hi] using
      (four_cycle_first_half_eq_some_square
        n hn i b c d
        (by simpa [hi] using hab)
        (by simpa [hi] using hbc)
        (by simpa [hi] using hcd)
        (by simpa [hi] using had)
        (by simpa [hi] using hbd)
        (by simpa [hi] using hac.symm))
  · -- Case 2: b belongs to the first half.
    obtain ⟨i, hi⟩ :=
      first_half_vertex_has_index n b hb
    obtain ⟨j, hj⟩ :=
      four_cycle_first_half_eq_some_square
        n hn i c d a
        (by simpa [hi] using hbc)
        (by simpa [hi] using hcd)
        (by simpa [hi] using (hsymm a d had))
        (by simpa [hi] using (hsymm a b hab))
        (by simpa [hi] using hac.symm)
        (by simpa [hi] using hbd.symm)
    have hj' : ({b, c, d, a} : Finset (Vertex n)) = squareAt n hn j := by
      simpa [hi] using hj
    exact ⟨j, (hshift a b c d).trans hj'⟩
  · -- Case 3: c belongs to the first half.
    obtain ⟨i, hi⟩ :=
      first_half_vertex_has_index n c hc
    obtain ⟨j, hj⟩ :=
      four_cycle_first_half_eq_some_square
        n hn i d a b
        (by simpa [hi] using hcd)
        (by simpa [hi] using (hsymm a d had))
        (by simpa [hi] using hab)
        (by simpa [hi] using (hsymm b c hbc))
        (by simpa [hi] using hbd.symm)
        (by simpa [hi] using hac)
    have hj' : ({c, d, a, b} : Finset (Vertex n)) = squareAt n hn j := by
      simpa [hi] using hj
    exact ⟨j,
      (hshift a b c d).trans
        ((hshift b c d a).trans hj')⟩
  · -- Case 4: d belongs to the first half.
    obtain ⟨i, hi⟩ :=
      first_half_vertex_has_index n d hd
    obtain ⟨j, hj⟩ :=
      four_cycle_first_half_eq_some_square
        n hn i a b c
        (by simpa [hi] using (hsymm a d had))
        (by simpa [hi] using hab)
        (by simpa [hi] using hbc)
        (by simpa [hi] using (hsymm c d hcd))
        (by simpa [hi] using hac)
        (by simpa [hi] using hbd)
    have hj' : ({d, a, b, c} : Finset (Vertex n)) = squareAt n hn j := by
      simpa [hi] using hj
    exact ⟨j,
      (hshift a b c d).trans
        ((hshift b c d a).trans
          ((hshift c d a b).trans hj'))⟩

/-- Every four-vertex dual face is
    a canonical indexed square. -/
theorem dual_four_face_eq_some_square
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n))
    (hs : IsDualFace n (s : Set (Vertex n)))
    (hcard : s.card = 4) :
    ∃ j : Fin n, s = squareAt n hn j := by
  obtain ⟨a, b, c, d,
    hab, hac, had, hbc, hbd, hcd,
    heq, hcycle⟩ :=
    dual_four_face_has_cycle_pattern
      n hn s hs hcard
  have hsymm (x y : Vertex n)
      (hxy : Adjacent n x y) :
      Adjacent n y x := by
    unfold Adjacent at hxy ⊢
    tauto
  rcases hcycle with h | h | h
  · -- Cycle a -> b -> c -> d -> a.
    rcases h with ⟨hAB, hBC, hCD, hAD⟩
    obtain ⟨j, hj⟩ :=
      four_cycle_eq_some_square
        n hn a b c d
        hAB hBC hCD hAD hac hbd
    exact ⟨j, heq.trans hj⟩
  · -- Cycle a -> b -> d -> c -> a.
    rcases h with ⟨hAB, hBD, hCD, hAC⟩
    obtain ⟨j, hj⟩ :=
      four_cycle_eq_some_square
        n hn a b d c
        hAB hBD (hsymm c d hCD) hAC
        had hbc
    refine ⟨j, ?_⟩
    calc
      s = ({a, b, c, d} :
        Finset (Vertex n)) := heq
      _ = ({a, b, d, c} :
        Finset (Vertex n)) := by
          ext v
          simp only [
            Finset.mem_insert,
            Finset.mem_singleton
          ]
          tauto
      _ = squareAt n hn j := hj
  · -- Cycle a -> c -> b -> d -> a.
    rcases h with ⟨hAC, hBC, hBD, hAD⟩
    obtain ⟨j, hj⟩ :=
      four_cycle_eq_some_square
        n hn a c b d
        hAC (hsymm b c hBC) hBD hAD
        hab hcd
    refine ⟨j, ?_⟩
    calc
      s = ({a, b, c, d} :
        Finset (Vertex n)) := heq
      _ = ({a, c, b, d} :
        Finset (Vertex n)) := by
          ext v
          simp only [
            Finset.mem_insert,
            Finset.mem_singleton
          ]
          tauto
      _ = squareAt n hn j := hj

/-- No four-vertex face survives
    the complete collapse sequence. -/
theorem final_stage_no_four
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n))
    (hs :
      (stageComplex n hn n).IsFace
        (s : Set (Vertex n))) :
    s.card ≠ 4 := by
  have hclass :
      ∀ t : Finset (Vertex n),
        IsDualFace n (t : Set (Vertex n)) →
        t.card = 4 →
        ∃ i : Fin n, t = squareAt n hn i := by
    intro t ht hcard
    exact dual_four_face_eq_some_square
      n hn t ht hcard
  exact final_stage_no_four_of_classification
    n hn hclass s hs

/-- Every face surviving the complete collapse
    has at most three vertices. -/
theorem final_stage_card_le_three
    (n : ℕ) (hn : n ≥ 4)
    (s : Finset (Vertex n))
    (hs :
      (stageComplex n hn n).IsFace
        (s : Set (Vertex n))) :
    s.card ≤ 3 := by
  have hne : s.card ≠ 4 :=
    final_stage_no_four n hn s hs
  change IsFaceAfterStage n hn n
    (s : Set (Vertex n)) at hs
  have hdual :
      IsDualFace n
        (s : Set (Vertex n)) :=
    hs.1
  have hle : s.card ≤ 4 :=
    dual_face_card_le_four n hn s hdual
  omega

end MobiusTopology
