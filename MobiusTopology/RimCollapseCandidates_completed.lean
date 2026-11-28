/-
Copyright (c) 2026 The MobiusTopology project and its contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MobiusTopology contributors
-/

import MobiusTopology.RimFirstCollapse

/-!
# Indexed rim candidates and free-pair transfer

Extracted from `SecondStageCollapses.lean` lines 6818-6920.
Declaration names, statements, and tactics are preserved.
-/

namespace MobiusTopology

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

/-- Every indexed rim edge lies
    inside its candidate triangle. -/
theorem secondStageFourthRimEdge_subset
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRimEdge n hn i ⊆
      secondStageFourthRimTriangle n hn i := by
  classical
  intro x hx
  simp only [
    secondStageFourthRimEdge,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hx
  rcases hx with h | h
  · subst x
    simp [secondStageFourthRimTriangle]
  · subst x
    simp [secondStageFourthRimTriangle]

/-- Every indexed fourth-stage rim center
    is unused by the earlier path collapses. -/
theorem secondStageFourthRimCenter_unused
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRimCenter n hn i ∉
      secondStageUsedCenters n hn := by
  apply
    (secondStageUnusedCenters_mem_iff
      n hn (secondStageFourthRimCenter n hn i)).2
  by_cases hi : i.val = 0
  · left
    simp [
      secondStageFourthRimCenter,
      squareIndexVertex,
      hi
    ]
  · right
    have hipos : 0 < i.val := by omega
    rw [secondStageFourthRimCenter_pos
      n hn i hipos]
    change n <
      (n + i.val) % (2 * n)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- A centered indexed rim triangle
    cannot be a third-cycle selected
    triangle, since its center is unused. -/
theorem secondStageFourthRimTriangle_not_selected_of_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (hcenter :
      secondStageFourthRimTriangle n hn i ∈
        mobiusCenteredTriples n
          (secondStageFourthRimCenter n hn i)) :
    secondStageFourthRimTriangle n hn i ∉
      secondStageThirdTriangles n hn := by
  classical
  intro hselected
  unfold secondStageThirdTriangles at hselected
  obtain ⟨j, _, heq⟩ :=
    Finset.mem_image.mp hselected
  have hjcentered :
      secondStageFourthRimTriangle n hn i ∈
        mobiusCenteredTriples n
          (squareIndexVertex n hn (j.val + 1)) := by
    rw [← heq]
    exact secondStageThirdTriangle_centered n hn j
  have hcenters :
      secondStageFourthRimCenter n hn i =
        squareIndexVertex n hn (j.val + 1) :=
    mobiusCenteredTriple_unique_center
      n hn
      (secondStageFourthRimCenter n hn i)
      (squareIndexVertex n hn (j.val + 1))
      (secondStageFourthRimTriangle n hn i)
      hcenter hjcentered
  have hjused :
      squareIndexVertex n hn (j.val + 1) ∈
        secondStageUsedCenters n hn := by
    unfold secondStageUsedCenters
    exact Finset.mem_image.mpr
      ⟨j, Finset.mem_univ j, rfl⟩
  apply secondStageFourthRimCenter_unused n hn i
  rw [hcenters]
  exact hjused

/-- Centered indexed rim triangles
    survive the complete third cycle. -/
theorem secondStageFourthRimTriangle_isFace_of_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (hcenter :
      secondStageFourthRimTriangle n hn i ∈
        mobiusCenteredTriples n
          (secondStageFourthRimCenter n hn i)) :
    (secondStageThirdCycleFinal n hn).IsFace
      (secondStageFourthRimTriangle n hn i :
        Set (Vertex n)) := by
  classical
  have hunused :=
    secondStageFourthRimCenter_unused n hn i
  have hremaining :
      secondStageFourthRimTriangle n hn i ∈
        secondStageCenteredRemaining n hn
          (secondStageFourthRimCenter n hn i) := by
    rw [secondStageCenteredRemaining_unused_eq
      n hn
      (secondStageFourthRimCenter n hn i)
      hunused]
    exact hcenter
  have hfamily :
      secondStageFourthRimTriangle n hn i ∈
        secondStageFinalTriangles n hn :=
    ((mem_secondStageCenteredRemaining_iff
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimTriangle n hn i)
    ).mp hremaining).1
  have hbase :
      (secondStagePathChain n hn n).IsFace
        (secondStageFourthRimTriangle n hn i :
          Set (Vertex n)) := by
    have hr :
        secondStageFourthRimTriangle n hn i ∈
          secondStageRemainingTriangles n hn := by
      rw [← secondStageFinalTriangles_eq_remaining
        n hn]
      exact hfamily
    exact
      ((mem_secondStageRemainingTriangles_iff
        n hn
        (secondStageFourthRimTriangle n hn i)
      ).mp hr).2
  have hcard :
      (secondStageFourthRimTriangle n hn i).card =
        3 :=
    mobiusCenteredTriple_card_three
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimTriangle n hn i)
      hcenter
  exact
    (secondStageThirdCycleFinal_triangle_isFace_iff
      n hn
      (secondStageFourthRimTriangle n hn i)
      hcard).2
      ⟨hbase,
        secondStageFourthRimTriangle_not_selected_of_centered
          n hn i hcenter⟩

/-- Every indexed rim triangle is centered
    at its designated vertex. -/
theorem secondStageFourthRimTriangle_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRimTriangle n hn i ∈
      mobiusCenteredTriples n
        (secondStageFourthRimCenter n hn i) := by
  classical
  by_cases hzero : i.val = 0
  · have hi :
        i = (⟨0, by omega⟩ : Fin n) := by
      apply Fin.ext
      exact hzero
    rw [hi]
    change
      secondStageFourthCycleCandidateTriangle n hn ∈
        mobiusCenteredTriples n
          (squareIndexVertex n hn 0)
    exact
      secondStageFourthCycleCandidateTriangle_centered
        n hn
  let v := secondStageFourthRimCenter n hn i
  let a := secondStageFourthRimRight n hn i
  let b := secondStageFourthRimLeft n hn i
  have hv : v.val = n + i.val := by
    change
      (if i.val = 0 then 0 else n + i.val) %
        (2 * n) = n + i.val
    rw [ite_eq_right hzero]
    exact Nat.mod_eq_of_lt (by omega)
  have hb : b.val = n + i.val - 1 := by
    change
      (if i.val = 0 then 2 * n - 1
       else n + i.val - 1) % (2 * n) =
        n + i.val - 1
    rw [ite_eq_right hzero]
    exact Nat.mod_eq_of_lt (by omega)
  have ha_cases :
      (i.val + 1 = n ∧ a.val = 0) ∨
      (i.val + 1 < n ∧
        a.val = n + i.val + 1) := by
    by_cases hlast : i.val + 1 = n
    · left
      refine ⟨hlast, ?_⟩
      change
        (if i.val = 0 then 1
         else n + i.val + 1) % (2 * n) = 0
      rw [ite_eq_right hzero]
      have ht : n + i.val + 1 = 2 * n := by
        omega
      rw [ht]
      simp
    · right
      refine ⟨by omega, ?_⟩
      change
        (if i.val = 0 then 1
         else n + i.val + 1) % (2 * n) =
          n + i.val + 1
      rw [ite_eq_right hzero]
      exact Nat.mod_eq_of_lt (by omega)
  have hab : a ≠ b := by
    intro h
    have heq := congrArg Fin.val h
    rcases ha_cases with ⟨_, ha⟩ | ⟨_, ha⟩
    · rw [ha, hb] at heq
      omega
    · rw [ha, hb] at heq
      omega
  have hva : Adjacent n v a := by
    rcases ha_cases with
      ⟨hlast, ha⟩ | ⟨hbefore, ha⟩
    · unfold Adjacent
      rw [hv, ha]
      refine ⟨by omega, ?_⟩
      right
      right
      right
      left
      exact ⟨rfl, by omega⟩
    · unfold Adjacent
      rw [hv, ha]
      exact ⟨by omega, Or.inl (by omega)⟩
  have hvb : Adjacent n v b := by
    unfold Adjacent
    rw [hv, hb]
    exact ⟨by omega, Or.inr (Or.inl (by omega))⟩
  change
    secondStageFourthRimTriangle n hn i ∈
      mobiusCenteredTriples n v
  apply
    (centeredTriple_iff_two_neighbors
      n v
      (secondStageFourthRimTriangle n hn i)).2
  refine ⟨a, b, hab, hva, hvb, ?_⟩
  change
    ({v, a, b} : Finset (Vertex n)) =
      ({a, b, v} : Finset (Vertex n))
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Every indexed rim triangle survives
    the complete third collapse cycle. -/
theorem secondStageFourthRimTriangle_isFace
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageThirdCycleFinal n hn).IsFace
      (secondStageFourthRimTriangle n hn i :
        Set (Vertex n)) := by
  exact
    secondStageFourthRimTriangle_isFace_of_centered
      n hn i
      (secondStageFourthRimTriangle_centered n hn i)

/-- Every indexed rim triangle belongs
    to the complete surviving family. -/
theorem secondStageFourthRimTriangle_mem_final
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRimTriangle n hn i ∈
      secondStageThirdCycleFinalTriangles n hn := by
  apply
    (mem_secondStageThirdCycleFinalTriangles_iff
      n hn
      (secondStageFourthRimTriangle n hn i)).2
  constructor
  · exact
      mobiusCenteredTriple_card_three
        n hn
        (secondStageFourthRimCenter n hn i)
        (secondStageFourthRimTriangle n hn i)
        (secondStageFourthRimTriangle_centered n hn i)
  · exact secondStageFourthRimTriangle_isFace n hn i

/-- Every indexed rim triangle belongs
    to the surviving triangle family. -/
theorem secondStageFourthRimTriangles_subset_final
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthRimTriangles n hn ⊆
      secondStageThirdCycleFinalTriangles n hn := by
  classical
  intro t ht
  unfold secondStageFourthRimTriangles at ht
  obtain ⟨i, hi, heq⟩ :=
    Finset.mem_image.mp ht
  rw [← heq]
  exact secondStageFourthRimTriangle_mem_final
    n hn i

/-- Every indexed rim edge is a face
    after the complete third cycle. -/
theorem secondStageFourthRimEdge_isFace_final
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageThirdCycleFinal n hn).IsFace
      (secondStageFourthRimEdge n hn i :
        Set (Vertex n)) := by
  have ht :=
    secondStageFourthRimTriangle_isFace
      n hn i
  apply
    (secondStageThirdCycleFinal n hn).downward_closed
      (secondStageFourthRimTriangle n hn i :
        Set (Vertex n))
      (secondStageFourthRimEdge n hn i :
        Set (Vertex n))
  · intro x hx
    exact secondStageFourthRimEdge_subset
      n hn i hx
  · exact ht

/-- Every indexed rim triangle was
    already a face before the third cycle. -/
theorem secondStageFourthRimTriangle_isFace_base
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStagePathChain n hn n).IsFace
      (secondStageFourthRimTriangle n hn i :
        Set (Vertex n)) := by
  exact
    ((secondStageThirdCycleFinal_isFace_iff
      n hn
      (secondStageFourthRimTriangle n hn i)).mp
      (secondStageFourthRimTriangle_isFace
        n hn i)).1

/-- Each indexed rim edge contains
    exactly two distinct vertices. -/
theorem secondStageFourthRimEdge_card_two
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimEdge n hn i).card = 2 := by
  classical
  let v := secondStageFourthRimCenter n hn i
  let a := secondStageFourthRimRight n hn i
  let b := secondStageFourthRimLeft n hn i
  have htri :
      ({v, a, b} : Finset (Vertex n)).card = 3 := by
    change
      (secondStageFourthRimTriangle n hn i).card = 3
    exact
      mobiusCenteredTriple_card_three
        n hn v
        (secondStageFourthRimTriangle n hn i)
        (secondStageFourthRimTriangle_centered n hn i)
  have hab : a ≠ b := by
    intro h
    have hc := htri
    rw [h] at hc
    by_cases hvb : v = b
    · simp [hvb] at hc
    · simp [hvb] at hc
  change ({a, b} : Finset (Vertex n)).card = 2
  simp [hab]

/-- The endpoints of any indexed rim
    edge are not adjacent in the ladder. -/
theorem secondStageFourthRimEdge_nonadjacent
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    ¬ Adjacent n
      (secondStageFourthRimRight n hn i)
      (secondStageFourthRimLeft n hn i) := by
  classical
  let v := secondStageFourthRimCenter n hn i
  let a := secondStageFourthRimRight n hn i
  let b := secondStageFourthRimLeft n hn i
  have hcenter :=
    secondStageFourthRimTriangle_centered n hn i
  have htri :
      ({v, a, b} : Finset (Vertex n)).card = 3 := by
    change
      (secondStageFourthRimTriangle n hn i).card = 3
    exact
      mobiusCenteredTriple_card_three
        n hn v
        (secondStageFourthRimTriangle n hn i)
        hcenter
  have hane : a ≠ v := by
    intro h
    have hc := htri
    rw [h] at hc
    by_cases hvb : v = b
    · simp [hvb] at hc
    · simp [hvb] at hc
  have hbne : b ≠ v := by
    intro h
    have hc := htri
    rw [h] at hc
    by_cases hva : v = a
    · simp [hva] at hc
    · simp [hane] at hc
  have ha :
      a ∈ secondStageFourthRimTriangle n hn i := by
    change a ∈ ({v, a, b} : Finset (Vertex n))
    simp
  have hb :
      b ∈ secondStageFourthRimTriangle n hn i := by
    change b ∈ ({v, a, b} : Finset (Vertex n))
    simp
  have hva : Adjacent n v a :=
    mobiusCenteredTriple_neighbor_of_mem
      n v a
      (secondStageFourthRimTriangle n hn i)
      hcenter ha hane
  have hvb : Adjacent n v b :=
    mobiusCenteredTriple_neighbor_of_mem
      n v b
      (secondStageFourthRimTriangle n hn i)
      hcenter hb hbne
  intro hab
  exact
    (mobius_triangle_free n hn v a b)
      ⟨hva, hab, adjacent_symmetric n v b hvb⟩

/-- Every indexed rim edge belongs
    to the surviving edge family. -/
theorem secondStageFourthRimEdge_mem_final
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRimEdge n hn i ∈
      secondStageThirdCycleFinalEdges n hn := by
  apply
    (mem_secondStageThirdCycleFinalEdges_iff
      n hn (secondStageFourthRimEdge n hn i)).2
  exact ⟨
    secondStageFourthRimEdge_card_two n hn i,
    secondStageFourthRimEdge_isFace_final n hn i⟩

/-- All indexed rim edges belong
    to the complete final edge family. -/
theorem secondStageFourthRimEdges_subset_final
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthRimEdges n hn ⊆
      secondStageThirdCycleFinalEdges n hn := by
  classical
  intro e he
  unfold secondStageFourthRimEdges at he
  obtain ⟨i, _, heq⟩ := Finset.mem_image.mp he
  rw [← heq]
  exact secondStageFourthRimEdge_mem_final n hn i

/-- The endpoints of every indexed rim
    edge have exactly one common neighbor:
    their designated center. -/
theorem secondStageFourthRimEdge_common_neighbor
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (v : Vertex n)
    (ha : Adjacent n v
      (secondStageFourthRimRight n hn i))
    (hb : Adjacent n v
      (secondStageFourthRimLeft n hn i)) :
    v = secondStageFourthRimCenter n hn i := by
  classical
  by_cases hzero : i.val = 0
  · have hi :
        i = (⟨0, by omega⟩ : Fin n) := by
      apply Fin.ext
      exact hzero
    rw [hi] at ha hb ⊢
    change Adjacent n v
      (squareIndexVertex n hn 1) at ha
    change Adjacent n v
      (squareIndexVertex n hn (2 * n - 1)) at hb
    change v = squareIndexVertex n hn 0
    exact
      secondStageFourthCycleCandidateEdge_common_neighbor
        n hn v ha hb
  have hcval :
      (secondStageFourthRimCenter n hn i).val =
        n + i.val := by
    change
      (if i.val = 0 then 0 else n + i.val) %
        (2 * n) = n + i.val
    rw [ite_eq_right hzero]
    exact Nat.mod_eq_of_lt (by omega)
  have hlval :
      (secondStageFourthRimLeft n hn i).val =
        n + i.val - 1 := by
    change
      (if i.val = 0 then 2 * n - 1
       else n + i.val - 1) % (2 * n) =
        n + i.val - 1
    rw [ite_eq_right hzero]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hlast : i.val + 1 = n
  · have hrval :
        (secondStageFourthRimRight n hn i).val =
          0 := by
      change
        (if i.val = 0 then 1
         else n + i.val + 1) % (2 * n) = 0
      rw [ite_eq_right hzero]
      have heq : n + i.val + 1 = 2 * n := by
        omega
      rw [heq]
      simp
    have hv : v.val = n + i.val := by
      unfold Adjacent at ha hb
      rw [hrval] at ha
      rw [hlval] at hb
      have hbound := v.isLt
      rcases ha with ⟨_, ha⟩
      rcases hb with ⟨_, hb⟩
      omega
    apply Fin.ext
    rw [hcval]
    exact hv
  · have hrval :
        (secondStageFourthRimRight n hn i).val =
          n + i.val + 1 := by
      change
        (if i.val = 0 then 1
         else n + i.val + 1) % (2 * n) =
          n + i.val + 1
      rw [ite_eq_right hzero]
      exact Nat.mod_eq_of_lt (by omega)
    have hv : v.val = n + i.val := by
      unfold Adjacent at ha hb
      rw [hrval] at ha
      rw [hlval] at hb
      have hbound := v.isLt
      rcases ha with ⟨_, ha⟩
      rcases hb with ⟨_, hb⟩
      omega
    apply Fin.ext
    rw [hcval]
    exact hv

/-- Each indexed rim edge belongs to
    exactly one triangle in the base complex. -/
theorem secondStageFourthRimEdge_unique_triangle_base
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n)
    (u : Finset (Vertex n))
    (hu : u ∈ secondStageFinalTriangles n hn)
    (hsub : secondStageFourthRimEdge n hn i ⊆ u) :
    u = secondStageFourthRimTriangle n hn i := by
  classical
  obtain ⟨v, hcenter⟩ :=
    secondStageFinalTriangles_has_center n hn u hu
  let a := secondStageFourthRimRight n hn i
  let b := secondStageFourthRimLeft n hn i
  let c := secondStageFourthRimCenter n hn i
  have hab : a ≠ b := by
    intro h
    have hc := secondStageFourthRimEdge_card_two n hn i
    change ({a, b} : Finset (Vertex n)).card = 2 at hc
    rw [h] at hc
    simp at hc
  have ha : a ∈ u := hsub (by
    change a ∈ ({a, b} : Finset (Vertex n))
    simp)
  have hb : b ∈ u := hsub (by
    change b ∈ ({a, b} : Finset (Vertex n))
    simp)
  have hnonadj : ¬ Adjacent n a b :=
    secondStageFourthRimEdge_nonadjacent n hn i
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
    exact hnonadj
      (adjacent_symmetric n b a hva)
  have hva : Adjacent n v a :=
    mobiusCenteredTriple_neighbor_of_mem
      n v a u hcenter ha hane
  have hvb : Adjacent n v b :=
    mobiusCenteredTriple_neighbor_of_mem
      n v b u hcenter hb hbne
  have hvc : v = c :=
    secondStageFourthRimEdge_common_neighbor
      n hn i v hva hvb
  have hvmem : v ∈ u := by
    obtain ⟨x, y, hxy, hvx, hvy, heq⟩ :=
      (centeredTriple_iff_two_neighbors n v u).mp
        hcenter
    rw [heq]
    simp
  have ht_sub :
      secondStageFourthRimTriangle n hn i ⊆ u := by
    intro x hx
    change x ∈ ({c, a, b} : Finset (Vertex n)) at hx
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hx
    rcases hx with h | h | h
    · subst x
      rw [← hvc]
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
  have htcard :
      (secondStageFourthRimTriangle n hn i).card = 3 :=
    mobiusCenteredTriple_card_three
      n hn c
      (secondStageFourthRimTriangle n hn i)
      (secondStageFourthRimTriangle_centered n hn i)
  have heq :=
    Finset.eq_of_subset_of_card_le ht_sub
      (by omega)
  exact heq.symm

/-- Every indexed rim edge determines
    an elementary collapse in the
    complex before the third cycle. -/
theorem secondStageFourthRimEdge_base_pair
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    IsElementaryCollapsePair n
      (secondStagePathChain n hn n)
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i) := by
  classical
  exact
    secondStage_free_edge_of_unique_triangle
      n hn
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i)
      (secondStageFourthRimEdge_card_two n hn i)
      (mobiusCenteredTriple_card_three
        n hn
        (secondStageFourthRimCenter n hn i)
        (secondStageFourthRimTriangle n hn i)
        (secondStageFourthRimTriangle_centered n hn i))
      (secondStageFourthRimTriangle_isFace_base
        n hn i)
      (secondStageFourthRimEdge_subset n hn i)
      (secondStageFourthRimEdge_unique_triangle_base
        n hn i)

/-- Every indexed rim pair is still an
    elementary collapse pair after
    the complete third cycle. -/
theorem secondStageFourthRimEdge_final_pair
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    IsElementaryCollapsePair n
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i) := by
  classical
  have hsub :
      ∀ s : Set (Vertex n),
        (secondStageThirdCycleFinal n hn).IsFace s →
        (secondStagePathChain n hn n).IsFace s := by
    intro s hs
    let u : Finset (Vertex n) :=
      Finset.univ.filter (fun x : Vertex n => x ∈ s)
    have hu : (u : Set (Vertex n)) = s := by
      ext x
      simp [u]
    have hf :
        (secondStageThirdCycleFinal n hn).IsFace
          (u : Set (Vertex n)) := by
      rw [hu]
      exact hs
    have hb :=
      ((secondStageThirdCycleFinal_isFace_iff
        n hn u).mp hf).1
    rw [hu] at hb
    exact hb
  exact
    elementaryCollapsePair_of_face_inclusion
      n
      (secondStagePathChain n hn n)
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i)
      (secondStageFourthRimEdge_base_pair n hn i)
      hsub
      (secondStageFourthRimEdge_isFace_final n hn i)
      (secondStageFourthRimTriangle_isFace n hn i)

/-- Exact index of every fourth-stage
    rim center. -/
theorem secondStageFourthRimCenter_val
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimCenter n hn i).val =
      if i.val = 0 then 0 else n + i.val := by
  change
    (if i.val = 0 then 0 else n + i.val) %
      (2 * n) =
    if i.val = 0 then 0 else n + i.val
  by_cases hi : i.val = 0
  · simp [hi]
  · simp only [ite_eq_right hi]
    exact Nat.mod_eq_of_lt (by omega)

/-- Different indices determine
    different rim centers. -/
theorem secondStageFourthRimCenter_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStageFourthRimCenter n hn) := by
  intro i j hij
  have h := congrArg Fin.val hij
  rw [
    secondStageFourthRimCenter_val n hn i,
    secondStageFourthRimCenter_val n hn j
  ] at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- The indexed rim triangles
    all have cardinality three. -/
theorem secondStageFourthRimTriangle_card_three
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimTriangle n hn i).card =
      3 := by
  exact
    mobiusCenteredTriple_card_three
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimTriangle n hn i)
      (secondStageFourthRimTriangle_centered n hn i)

/-- Different indices determine
    different rim triangles. -/
theorem secondStageFourthRimTriangle_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStageFourthRimTriangle n hn) := by
  intro i j hij
  have hi :
      secondStageFourthRimTriangle n hn i ∈
        mobiusCenteredTriples n
          (secondStageFourthRimCenter n hn i) :=
    secondStageFourthRimTriangle_centered n hn i
  have hj :
      secondStageFourthRimTriangle n hn i ∈
        mobiusCenteredTriples n
          (secondStageFourthRimCenter n hn j) := by
    rw [hij]
    exact secondStageFourthRimTriangle_centered
      n hn j
  have hc :
      secondStageFourthRimCenter n hn i =
        secondStageFourthRimCenter n hn j :=
    mobiusCenteredTriple_unique_center
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimCenter n hn j)
      (secondStageFourthRimTriangle n hn i)
      hi hj
  exact
    secondStageFourthRimCenter_injective
      n hn hc

/-- Removing one indexed rim pair
    preserves the elementary-collapse
    property of every other indexed pair. -/
theorem secondStageFourthRimPairs_compatible
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n)
    (hij : i ≠ j) :
    IsElementaryCollapsePair n
      (collapsedComplex n
        (secondStageThirdCycleFinal n hn)
        (secondStageFourthRimEdge n hn j)
        (secondStageFourthRimTriangle n hn j)
        (secondStageFourthRimEdge_final_pair n hn j))
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i) := by
  classical
  have htri :
      secondStageFourthRimTriangle n hn i ≠
        secondStageFourthRimTriangle n hn j := by
    intro heq
    exact hij
      (secondStageFourthRimTriangle_injective
        n hn heq)
  exact
    edge_triangle_pairs_compatible
      n
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i)
      (secondStageFourthRimEdge n hn j)
      (secondStageFourthRimTriangle n hn j)
      (secondStageFourthRimEdge_final_pair n hn i)
      (secondStageFourthRimEdge_final_pair n hn j)
      (secondStageFourthRimEdge_card_two n hn i)
      (secondStageFourthRimTriangle_card_three n hn i)
      (secondStageFourthRimEdge_card_two n hn j)
      (secondStageFourthRimTriangle_card_three n hn j)
      htri

/-- Different indices select different
    free rim edges. -/
theorem secondStageFourthRimEdge_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStageFourthRimEdge n hn) := by
  classical
  intro i j heq
  by_contra hij
  have htne :
      secondStageFourthRimTriangle n hn j ≠
        secondStageFourthRimTriangle n hn i := by
    intro h
    exact hij
      ((secondStageFourthRimTriangle_injective
        n hn h).symm)
  have hsub :
      (secondStageFourthRimEdge n hn i :
        Set (Vertex n)) ⊆
      (secondStageFourthRimTriangle n hn j :
        Set (Vertex n)) := by
    intro x hx
    have hxj :
        x ∈ secondStageFourthRimEdge n hn j := by
      rw [← heq]
      exact hx
    exact secondStageFourthRimEdge_subset
      n hn j hxj
  have hface :=
    secondStageFourthRimTriangle_isFace n hn j
  have hp :=
    secondStageFourthRimEdge_final_pair n hn i
  rcases hp.2.2.2.2.2
    (secondStageFourthRimTriangle n hn j :
      Set (Vertex n)) hface hsub with h | h
  · have hc :=
      congrArg Finset.card
        (Finset.coe_inj.mp h.symm)
    rw [
      secondStageFourthRimEdge_card_two n hn i,
      secondStageFourthRimTriangle_card_three n hn j
    ] at hc
    omega
  · exact htne (Finset.coe_inj.mp h)

/-- There are exactly n distinct
    indexed rim triangles. -/
theorem secondStageFourthRimTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFourthRimTriangles n hn).card =
      n := by
  classical
  unfold secondStageFourthRimTriangles
  rw [Finset.card_image_of_injective _
    (secondStageFourthRimTriangle_injective n hn)]
  simp

/-- There are exactly n distinct
    indexed rim edges. -/
theorem secondStageFourthRimEdges_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFourthRimEdges n hn).card =
      n := by
  classical
  unfold secondStageFourthRimEdges
  rw [Finset.card_image_of_injective _
    (secondStageFourthRimEdge_injective n hn)]
  simp

/-- Faces removed by any finite family
    of indexed fourth-stage rim pairs. -/
noncomputable def secondStageFourthRimRemoved
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    Finset (Finset (Vertex n)) :=
  S.biUnion (fun i =>
    {secondStageFourthRimEdge n hn i,
     secondStageFourthRimTriangle n hn i})

/-- Exact membership in the family
    of removed faces. -/
theorem mem_secondStageFourthRimRemoved_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (u : Finset (Vertex n)) :
    u ∈ secondStageFourthRimRemoved n hn S ↔
      ∃ i ∈ S,
        u = secondStageFourthRimEdge n hn i ∨
        u = secondStageFourthRimTriangle n hn i := by
  classical
  unfold secondStageFourthRimRemoved
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, hu⟩
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hu
    exact ⟨i, hi, hu⟩
  · rintro ⟨i, hi, hu⟩
    refine ⟨i, hi, ?_⟩
    simpa only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] using hu

/-- No faces are removed by
    the empty index family. -/
theorem secondStageFourthRimRemoved_empty
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthRimRemoved n hn ∅ = ∅ := by
  classical
  simp [secondStageFourthRimRemoved]

/-- Adding an index adds exactly
    its edge and triangle to the
    family of removed faces. -/
theorem secondStageFourthRimRemoved_insert
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n) :
    secondStageFourthRimRemoved n hn
      (insert i S) =
    ({secondStageFourthRimEdge n hn i,
      secondStageFourthRimTriangle n hn i} :
        Finset (Finset (Vertex n))) ∪
      secondStageFourthRimRemoved n hn S := by
  classical
  simp [secondStageFourthRimRemoved]

/-- Removed rim faces are upward closed
    relative to the complex before
    the fourth-stage rim collapses. -/
theorem secondStageFourthRimRemoved_upward
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (s t : Finset (Vertex n))
    (hs : s ∈ secondStageFourthRimRemoved n hn S)
    (hst : s ⊆ t)
    (htface :
      (secondStageThirdCycleFinal n hn).IsFace
        (t : Set (Vertex n))) :
    t ∈ secondStageFourthRimRemoved n hn S := by
  classical
  obtain ⟨i, hi, hremoved⟩ :=
    (mem_secondStageFourthRimRemoved_iff
      n hn S s).mp hs
  have he_sub_s :
      secondStageFourthRimEdge n hn i ⊆ s := by
    rcases hremoved with rfl | rfl
    · exact Finset.Subset.rfl
    · exact secondStageFourthRimEdge_subset n hn i
  have he_sub_t :
      (secondStageFourthRimEdge n hn i :
        Set (Vertex n)) ⊆
      (t : Set (Vertex n)) := by
    intro x hx
    exact hst (he_sub_s hx)
  obtain ⟨_, _, _, _, _, hunique⟩ :=
    secondStageFourthRimEdge_final_pair n hn i
  have hcases :=
    hunique (t : Set (Vertex n))
      htface he_sub_t
  apply
    (mem_secondStageFourthRimRemoved_iff
      n hn S t).2
  refine ⟨i, hi, ?_⟩
  rcases hcases with hedge | htriangle
  · left
    exact Finset.coe_inj.mp hedge
  · right
    exact Finset.coe_inj.mp htriangle

/-- A face survives a selected family
    exactly when it was initially a
    face and has not been removed. -/
def secondStageFourthRimSurvives
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (u : Finset (Vertex n)) : Prop :=
  (secondStageThirdCycleFinal n hn).IsFace
    (u : Set (Vertex n)) ∧
  u ∉ secondStageFourthRimRemoved n hn S

/-- Surviving rim faces are
    downward closed. -/
theorem secondStageFourthRimSurvives_downward
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (t u : Finset (Vertex n))
    (hu : secondStageFourthRimSurvives
      n hn S u)
    (htu : t ⊆ u) :
    secondStageFourthRimSurvives
      n hn S t := by
  classical
  change
    (secondStageThirdCycleFinal n hn).IsFace
      (u : Set (Vertex n)) ∧
    u ∉ secondStageFourthRimRemoved n hn S
    at hu
  obtain ⟨huFace, huNotRemoved⟩ := hu
  change
    (secondStageThirdCycleFinal n hn).IsFace
      (t : Set (Vertex n)) ∧
    t ∉ secondStageFourthRimRemoved n hn S
  constructor
  · exact
      (secondStageThirdCycleFinal n hn).downward_closed
        (u : Set (Vertex n))
        (t : Set (Vertex n))
        (by
          intro x hx
          exact htu hx)
        huFace
  · intro htRemoved
    apply huNotRemoved
    exact
      secondStageFourthRimRemoved_upward
        n hn S t u
        htRemoved htu huFace

/-- The empty face is never removed
    by any fourth-stage rim pair. -/
theorem secondStageFourthRimRemoved_empty_not_mem
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    (∅ : Finset (Vertex n)) ∉
      secondStageFourthRimRemoved n hn S := by
  classical
  intro h
  obtain ⟨i, hi, hface⟩ :=
    (mem_secondStageFourthRimRemoved_iff
      n hn S ∅).mp h
  rcases hface with hedge | htriangle
  · have hc :=
      secondStageFourthRimEdge_card_two n hn i
    rw [← hedge] at hc
    simp at hc
  · have hc :=
      secondStageFourthRimTriangle_card_three n hn i
    rw [← htriangle] at hc
    simp at hc

/-- The empty face survives
    every indexed rim removal. -/
theorem secondStageFourthRimSurvives_empty
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    secondStageFourthRimSurvives
      n hn S ∅ := by
  classical
  unfold secondStageFourthRimSurvives
  constructor
  · simpa using
      (secondStageThirdCycleFinal n hn).empty_face
  · exact
      secondStageFourthRimRemoved_empty_not_mem
        n hn S

/-- The complex obtained after removing
    any finite collection of indexed
    fourth-stage rim collapse pairs. -/
noncomputable def secondStageFourthRimAfter
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    CutComplex n := by
  classical
  refine {
    IsFace := fun s =>
      secondStageFourthRimSurvives n hn S
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ s))
    empty_face := ?_
    downward_closed := ?_
  }
  · simpa using
      secondStageFourthRimSurvives_empty
        n hn S
  · intro s t hts hs
    change
      secondStageFourthRimSurvives n hn S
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
      secondStageFourthRimSurvives_downward
        n hn S
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ t))
        (Finset.univ.filter
          (fun x : Vertex n => x ∈ s))
        hs hsubset

/-- Exact face characterization after
    any finite family of rim removals. -/
theorem secondStageFourthRimAfter_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (u : Finset (Vertex n)) :
    (secondStageFourthRimAfter n hn S).IsFace
      (u : Set (Vertex n)) ↔
    (secondStageThirdCycleFinal n hn).IsFace
      (u : Set (Vertex n)) ∧
    u ∉ secondStageFourthRimRemoved n hn S := by
  classical
  simp [
    secondStageFourthRimAfter,
    secondStageFourthRimSurvives
  ]

/-- An unselected rim edge is not removed
    by any other indexed rim pair. -/
theorem secondStageFourthRimEdge_not_removed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    secondStageFourthRimEdge n hn i ∉
      secondStageFourthRimRemoved n hn S := by
  classical
  intro h
  obtain ⟨j, hj, heq⟩ :=
    (mem_secondStageFourthRimRemoved_iff
      n hn S
      (secondStageFourthRimEdge n hn i)).mp h
  rcases heq with hedge | htriangle
  · have hij : i = j :=
      secondStageFourthRimEdge_injective n hn hedge
    apply hi
    rw [hij]
    exact hj
  · have hc := congrArg Finset.card htriangle
    rw [
      secondStageFourthRimEdge_card_two n hn i,
      secondStageFourthRimTriangle_card_three n hn j
    ] at hc
    omega

/-- An unselected rim triangle is not
    removed by any other indexed pair. -/
theorem secondStageFourthRimTriangle_not_removed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    secondStageFourthRimTriangle n hn i ∉
      secondStageFourthRimRemoved n hn S := by
  classical
  intro h
  obtain ⟨j, hj, heq⟩ :=
    (mem_secondStageFourthRimRemoved_iff
      n hn S
      (secondStageFourthRimTriangle n hn i)).mp h
  rcases heq with hedge | htriangle
  · have hc := congrArg Finset.card hedge
    rw [
      secondStageFourthRimTriangle_card_three n hn i,
      secondStageFourthRimEdge_card_two n hn j
    ] at hc
    omega
  · have hij : i = j :=
      secondStageFourthRimTriangle_injective
        n hn htriangle
    apply hi
    rw [hij]
    exact hj

/-- An unselected rim edge remains
    a face of the intermediate complex. -/
theorem secondStageFourthRimEdge_isFace_after
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    (secondStageFourthRimAfter n hn S).IsFace
      (secondStageFourthRimEdge n hn i :
        Set (Vertex n)) := by
  apply
    (secondStageFourthRimAfter_isFace_iff
      n hn S
      (secondStageFourthRimEdge n hn i)).2
  exact ⟨
    secondStageFourthRimEdge_isFace_final n hn i,
    secondStageFourthRimEdge_not_removed n hn S i hi
  ⟩

/-- An unselected rim triangle remains
    a face of the intermediate complex. -/
theorem secondStageFourthRimTriangle_isFace_after
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    (secondStageFourthRimAfter n hn S).IsFace
      (secondStageFourthRimTriangle n hn i :
        Set (Vertex n)) := by
  apply
    (secondStageFourthRimAfter_isFace_iff
      n hn S
      (secondStageFourthRimTriangle n hn i)).2
  exact ⟨
    secondStageFourthRimTriangle_isFace n hn i,
    secondStageFourthRimTriangle_not_removed
      n hn S i hi
  ⟩

/-- Every unselected indexed rim pair
    remains an elementary collapse pair
    after removing any family S. -/
theorem secondStageFourthRimPair_after
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    IsElementaryCollapsePair n
      (secondStageFourthRimAfter n hn S)
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i) := by
  classical
  have hsub :
      ∀ s : Set (Vertex n),
        (secondStageFourthRimAfter n hn S).IsFace s →
        (secondStageThirdCycleFinal n hn).IsFace s := by
    intro s hs
    let u : Finset (Vertex n) :=
      Finset.univ.filter
        (fun x : Vertex n => x ∈ s)
    have hu :
        (u : Set (Vertex n)) = s := by
      ext x
      simp [u]
    have hf :
        (secondStageFourthRimAfter n hn S).IsFace
          (u : Set (Vertex n)) := by
      rw [hu]
      exact hs
    have hb :=
      ((secondStageFourthRimAfter_isFace_iff
        n hn S u).mp hf).1
    rw [hu] at hb
    exact hb
  exact
    elementaryCollapsePair_of_face_inclusion
      n
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthRimAfter n hn S)
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i)
      (secondStageFourthRimEdge_final_pair n hn i)
      hsub
      (secondStageFourthRimEdge_isFace_after
        n hn S i hi)
      (secondStageFourthRimTriangle_isFace_after
        n hn S i hi)

/-- Equality of complexes from equality
    of their face predicates. -/
private theorem fourthRim_complex_ext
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

/-- Before any rim removals,
    the complex is unchanged. -/
theorem secondStageFourthRimAfter_empty_eq
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthRimAfter n hn ∅ =
      secondStageThirdCycleFinal n hn := by
  classical
  apply fourthRim_complex_ext
  intro s
  let u : Finset (Vertex n) :=
    Finset.univ.filter
      (fun x : Vertex n => x ∈ s)
  have hu :
      (u : Set (Vertex n)) = s := by
    ext x
    simp [u]
  simpa [
    secondStageFourthRimRemoved_empty n hn,
    hu
  ] using
    (secondStageFourthRimAfter_isFace_iff
      n hn ∅ u)

/-- Adding one index removes exactly
    its edge and triangle. -/
theorem secondStageFourthRimAfter_insert_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (u : Finset (Vertex n)) :
    (secondStageFourthRimAfter n hn
      (insert i S)).IsFace
        (u : Set (Vertex n)) ↔
    (secondStageFourthRimAfter n hn S).IsFace
        (u : Set (Vertex n)) ∧
    u ≠ secondStageFourthRimEdge n hn i ∧
    u ≠ secondStageFourthRimTriangle n hn i := by
  classical
  rw [
    secondStageFourthRimAfter_isFace_iff
      n hn (insert i S) u
  ]
  rw [
    secondStageFourthRimAfter_isFace_iff
      n hn S u
  ]
  rw [secondStageFourthRimRemoved_insert]
  simp only [
    Finset.mem_union,
    Finset.mem_insert,
    Finset.mem_singleton,
    not_or
  ]
  tauto

/-- Adding an unused index is exactly
    one elementary collapse. -/
theorem secondStageFourthRimAfter_insert_eq_collapsed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    secondStageFourthRimAfter n hn
      (insert i S) =
    collapsedComplex n
      (secondStageFourthRimAfter n hn S)
      (secondStageFourthRimEdge n hn i)
      (secondStageFourthRimTriangle n hn i)
      (secondStageFourthRimPair_after
        n hn S i hi) := by
  classical
  apply fourthRim_complex_ext
  intro s
  let u : Finset (Vertex n) :=
    Finset.univ.filter
      (fun x : Vertex n => x ∈ s)
  have hu :
      (u : Set (Vertex n)) = s := by
    ext x
    simp [u]
  have hstep :=
    secondStageFourthRimAfter_insert_isFace_iff
      n hn S i u
  have hcollapsed :
      (collapsedComplex n
        (secondStageFourthRimAfter n hn S)
        (secondStageFourthRimEdge n hn i)
        (secondStageFourthRimTriangle n hn i)
        (secondStageFourthRimPair_after
          n hn S i hi)).IsFace
            (u : Set (Vertex n)) ↔
      (secondStageFourthRimAfter n hn S).IsFace
        (u : Set (Vertex n)) ∧
      u ≠ secondStageFourthRimEdge n hn i ∧
      u ≠ secondStageFourthRimTriangle n hn i := by
    change
      ((secondStageFourthRimAfter n hn S).IsFace
        (u : Set (Vertex n)) ∧
       (u : Set (Vertex n)) ≠
         (secondStageFourthRimEdge n hn i :
           Set (Vertex n)) ∧
       (u : Set (Vertex n)) ≠
         (secondStageFourthRimTriangle n hn i :
           Set (Vertex n))) ↔ _
    simp only [ne_eq, Finset.coe_inj]
  rw [← hu]
  exact hstep.trans hcollapsed.symm

/-- Adding one unused index gives
    a valid elementary-collapse step. -/
theorem secondStageFourthRim_one_step
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n))
    (i : Fin n)
    (hi : i ∉ S) :
    OneStepCollapse n
      (secondStageFourthRimAfter n hn S)
      (secondStageFourthRimAfter n hn
        (insert i S)) := by
  classical
  refine ⟨
    secondStageFourthRimEdge n hn i,
    secondStageFourthRimTriangle n hn i,
    secondStageFourthRimPair_after
      n hn S i hi,
    ?_
  ⟩
  exact
    (secondStageFourthRimAfter_insert_eq_collapsed
      n hn S i hi).symm

/-- Every finite family of rim pairs
    can be removed by elementary collapses. -/
theorem secondStageFourthRim_chain_to
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Fin n)) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthRimAfter n hn S) := by
  classical
  have hchain :
      ∀ T : Finset (Fin n),
        Relation.ReflTransGen (OneStepCollapse n)
          (secondStageThirdCycleFinal n hn)
          (secondStageFourthRimAfter n hn T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        rw [secondStageFourthRimAfter_empty_eq
          n hn]
    | @insert i T hnot ih =>
        exact
          Relation.ReflTransGen.tail
            ih
            (secondStageFourthRim_one_step
              n hn T i hnot)
  exact hchain S

/-- All n indexed rim collapse pairs
    can be removed by a finite chain. -/
theorem secondStageFourthRim_full_chain
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStageThirdCycleFinal n hn)
      (secondStageFourthRimAfter
        n hn Finset.univ) := by
  exact secondStageFourthRim_chain_to
    n hn Finset.univ

/-- A removed three-vertex face is exactly
    one of the selected rim triangles. -/
theorem secondStageFourthRimRemoved_card_three_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hc : u.card = 3) :
    u ∈ secondStageFourthRimRemoved
      n hn Finset.univ ↔
    u ∈ secondStageFourthRimTriangles n hn := by
  classical
  constructor
  · intro h
    obtain ⟨i, _, heq⟩ :=
      (mem_secondStageFourthRimRemoved_iff
        n hn Finset.univ u).mp h
    rcases heq with hedge | htriangle
    · have htwo :=
        secondStageFourthRimEdge_card_two n hn i
      rw [← hedge] at htwo
      omega
    · unfold secondStageFourthRimTriangles
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_univ i, htriangle.symm⟩
  · intro h
    unfold secondStageFourthRimTriangles at h
    obtain ⟨i, _, heq⟩ :=
      Finset.mem_image.mp h
    apply
      (mem_secondStageFourthRimRemoved_iff
        n hn Finset.univ u).2
    exact ⟨i, Finset.mem_univ i, Or.inr heq.symm⟩

/-- The remaining triangles after
    all indexed rim collapses. -/
noncomputable def secondStageFourthRimRemainingTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  secondStageThirdCycleFinalTriangles n hn \
    secondStageFourthRimTriangles n hn

/-- Exact membership in the remaining
    triangle family after rim collapses. -/
theorem mem_secondStageFourthRimRemainingTriangles_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    u ∈ secondStageFourthRimRemainingTriangles n hn ↔
      u.card = 3 ∧
      (secondStageFourthRimAfter
        n hn Finset.univ).IsFace
          (u : Set (Vertex n)) := by
  classical
  unfold secondStageFourthRimRemainingTriangles
  constructor
  · intro h
    obtain ⟨hbefore, hnot⟩ :=
      Finset.mem_sdiff.mp h
    obtain ⟨hc, hf⟩ :=
      (mem_secondStageThirdCycleFinalTriangles_iff
        n hn u).mp hbefore
    refine ⟨hc, ?_⟩
    apply
      (secondStageFourthRimAfter_isFace_iff
        n hn Finset.univ u).2
    refine ⟨hf, ?_⟩
    intro hr
    exact hnot
      ((secondStageFourthRimRemoved_card_three_iff
        n hn u hc).mp hr)
  · rintro ⟨hc, hf⟩
    obtain ⟨hbefore, hnot⟩ :=
      (secondStageFourthRimAfter_isFace_iff
        n hn Finset.univ u).mp hf
    apply Finset.mem_sdiff.mpr
    constructor
    · exact
        (mem_secondStageThirdCycleFinalTriangles_iff
          n hn u).2 ⟨hc, hbefore⟩
    · intro himage
      exact hnot
        ((secondStageFourthRimRemoved_card_three_iff
          n hn u hc).mpr himage)

/-- Exactly 2n triangles remain after
    the complete indexed rim family. -/
theorem secondStageFourthRimRemainingTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFourthRimRemainingTriangles
      n hn).card = 2 * n := by
  classical
  unfold secondStageFourthRimRemainingTriangles
  have hcount :=
    Finset.card_sdiff_add_card_eq_card
      (secondStageFourthRimTriangles_subset_final
        n hn)
  rw [
    secondStageFourthRimTriangles_card n hn,
    secondStageThirdCycleFinalTriangles_card n hn
  ] at hcount
  omega

/-- The opposite neighbor of an
    indexed fourth-stage rim center. -/
noncomputable def secondStageFourthSpokeVertex
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Vertex n :=
  squareIndexVertex n hn
    (if i.val = 0 then n else i.val)

/-- Triangle through the left rim
    neighbor and the opposite neighbor. -/
noncomputable def secondStageFourthLeftTriangle
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {secondStageFourthRimCenter n hn i,
   secondStageFourthRimLeft n hn i,
   secondStageFourthSpokeVertex n hn i}

/-- Triangle through the right rim
    neighbor and the opposite neighbor. -/
noncomputable def secondStageFourthRightTriangle
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {secondStageFourthRimCenter n hn i,
   secondStageFourthRimRight n hn i,
   secondStageFourthSpokeVertex n hn i}

/-- Candidate free edge of the left triangle. -/
noncomputable def secondStageFourthLeftEdge
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {secondStageFourthRimLeft n hn i,
   secondStageFourthSpokeVertex n hn i}

/-- Candidate free edge of the right triangle. -/
noncomputable def secondStageFourthRightEdge
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  {secondStageFourthRimRight n hn i,
   secondStageFourthSpokeVertex n hn i}

/-- Every left candidate edge belongs
    to its designated triangle. -/
theorem secondStageFourthLeftEdge_subset
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthLeftEdge n hn i ⊆
      secondStageFourthLeftTriangle n hn i := by
  classical
  intro x hx
  simp only [
    secondStageFourthLeftEdge,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hx
  rcases hx with rfl | rfl
  · simp [secondStageFourthLeftTriangle]
  · simp [secondStageFourthLeftTriangle]

/-- Every right candidate edge belongs
    to its designated triangle. -/
theorem secondStageFourthRightEdge_subset
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRightEdge n hn i ⊆
      secondStageFourthRightTriangle n hn i := by
  classical
  intro x hx
  simp only [
    secondStageFourthRightEdge,
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hx
  rcases hx with rfl | rfl
  · simp [secondStageFourthRightTriangle]
  · simp [secondStageFourthRightTriangle]

/-- Exact value of the opposite
    neighbor of an indexed center. -/
theorem secondStageFourthSpokeVertex_val
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthSpokeVertex n hn i).val =
      if i.val = 0 then n else i.val := by
  change
    (if i.val = 0 then n else i.val) %
      (2 * n) =
    if i.val = 0 then n else i.val
  by_cases hzero : i.val = 0
  · simp only [ite_eq_left hzero]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [ite_eq_right hzero]
    exact Nat.mod_eq_of_lt (by omega)

/-- The opposite vertex is adjacent
    to its designated rim center. -/
theorem secondStageFourthSpoke_adjacent
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    Adjacent n
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthSpokeVertex n hn i) := by
  have hc :=
    secondStageFourthRimCenter_val n hn i
  have hs :=
    secondStageFourthSpokeVertex_val n hn i
  have hibound : i.val < n := i.isLt
  unfold Adjacent
  rw [hc, hs]
  constructor
  · omega
  · by_cases hzero : i.val = 0
    · simp only [ite_eq_left hzero]
      omega
    · simp only [ite_eq_right hzero]
      omega

/-- The opposite vertex differs
    from its designated center. -/
theorem secondStageFourthSpoke_ne_center
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthSpokeVertex n hn i ≠
      secondStageFourthRimCenter n hn i := by
  intro h
  have ha :=
    secondStageFourthSpoke_adjacent n hn i
  rw [h] at ha
  exact
    adjacent_irrefl n
      (secondStageFourthRimCenter n hn i) ha

/-- Two proposed collapse edges coincide,
    so the two families cannot be treated
    as an automatically independent set. -/
theorem secondStageFourthLeftRightEdge_collision
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthLeftEdge n hn
      (⟨1, by omega⟩ : Fin n) =
    secondStageFourthRightEdge n hn
      (⟨0, by omega⟩ : Fin n) := by
  classical
  change
    ({squareIndexVertex n hn (n + 1 - 1),
      squareIndexVertex n hn 1} :
        Finset (Vertex n)) =
    ({squareIndexVertex n hn 1,
      squareIndexVertex n hn n} :
        Finset (Vertex n))
  have h : n + 1 - 1 = n := by omega
  rw [h]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Adjusted right-edge candidate.
    At index zero, choose the edge
    from the center to its right neighbor. -/
noncomputable def secondStageFourthRightEdgeAdjusted
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  if i.val = 0 then
    {secondStageFourthRimCenter n hn i,
     secondStageFourthRimRight n hn i}
  else
    secondStageFourthRightEdge n hn i

/-- At index zero, the adjusted edge
    consists of vertices zero and one. -/
theorem secondStageFourthRightEdgeAdjusted_zero
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthRightEdgeAdjusted n hn
      (⟨0, by omega⟩ : Fin n) =
    ({squareIndexVertex n hn 0,
      squareIndexVertex n hn 1} :
        Finset (Vertex n)) := by
  rfl

/-- Every adjusted right edge is contained
    in its designated right triangle. -/
theorem secondStageFourthRightEdgeAdjusted_subset
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRightEdgeAdjusted n hn i ⊆
      secondStageFourthRightTriangle n hn i := by
  classical
  by_cases hzero : i.val = 0
  · have h :
        secondStageFourthRightEdgeAdjusted n hn i =
          {secondStageFourthRimCenter n hn i,
           secondStageFourthRimRight n hn i} := by
      simp [secondStageFourthRightEdgeAdjusted, hzero]
    rw [h]
    intro x hx
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hx
    rcases hx with rfl | rfl
    · simp [secondStageFourthRightTriangle]
    · simp [secondStageFourthRightTriangle]
  · simpa [secondStageFourthRightEdgeAdjusted, hzero]
      using secondStageFourthRightEdge_subset n hn i

/-- The combined family of left and right
    spoke triangles, proposed as the
    remaining fourth-stage triangles. -/
noncomputable def secondStageFourthSpokeTriangles
    (n : ℕ) (hn : n ≥ 4) :
    Finset (Finset (Vertex n)) :=
  (Finset.univ.image
    (secondStageFourthLeftTriangle n hn)) ∪
  (Finset.univ.image
    (secondStageFourthRightTriangle n hn))

/-- Membership in the combined family
    is equivalent to being one of the
    indexed left or right triangles. -/
theorem mem_secondStageFourthSpokeTriangles_iff
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n)) :
    u ∈ secondStageFourthSpokeTriangles n hn ↔
      (∃ i : Fin n,
        u = secondStageFourthLeftTriangle n hn i) ∨
      (∃ i : Fin n,
        u = secondStageFourthRightTriangle n hn i) := by
  classical
  simp only [
    secondStageFourthSpokeTriangles,
    Finset.mem_union,
    Finset.mem_image,
    Finset.mem_univ,
    true_and
  ]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl ⟨i, hi.symm⟩
    · exact Or.inr ⟨i, hi.symm⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl ⟨i, hi.symm⟩
    · exact Or.inr ⟨i, hi.symm⟩

/-- Any centered triple with an unused
    center survives the third collapse cycle. -/
theorem secondStageFourthUnusedCentered_isFace
    (n : ℕ) (hn : n ≥ 4)
    (v : Vertex n)
    (u : Finset (Vertex n))
    (hv : v ∉ secondStageUsedCenters n hn)
    (hu : u ∈ mobiusCenteredTriples n v) :
    (secondStageThirdCycleFinal n hn).IsFace
      (u : Set (Vertex n)) := by
  classical
  have hremaining :
      u ∈ secondStageCenteredRemaining n hn v := by
    rw [secondStageCenteredRemaining_unused_eq
      n hn v hv]
    exact hu
  have hfamily :
      u ∈ secondStageFinalTriangles n hn :=
    ((mem_secondStageCenteredRemaining_iff
      n hn v u).mp hremaining).1
  rw [secondStageFinalTriangles_eq_remaining
    n hn] at hfamily
  have hbase :
      (secondStagePathChain n hn n).IsFace
        (u : Set (Vertex n)) :=
    ((mem_secondStageRemainingTriangles_iff
      n hn u).mp hfamily).2
  have hcard : u.card = 3 :=
    mobiusCenteredTriple_card_three
      n hn v u hu
  have hnot :
      u ∉ secondStageThirdTriangles n hn := by
    intro h
    unfold secondStageThirdTriangles at h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hjcenter :
        u ∈ mobiusCenteredTriples n
          (squareIndexVertex n hn (j.val + 1)) := by
      rw [← hj]
      exact secondStageThirdTriangle_centered n hn j
    have hcenters :
        v = squareIndexVertex n hn (j.val + 1) :=
      mobiusCenteredTriple_unique_center
        n hn v
        (squareIndexVertex n hn (j.val + 1))
        u hu hjcenter
    have hjused :
        squareIndexVertex n hn (j.val + 1) ∈
          secondStageUsedCenters n hn := by
      unfold secondStageUsedCenters
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_univ j, rfl⟩
    apply hv
    rw [hcenters]
    exact hjused
  exact
    (secondStageThirdCycleFinal_triangle_isFace_iff
      n hn u hcard).2
      ⟨hbase, hnot⟩

/-- Exact index of each left rim neighbor. -/
theorem secondStageFourthRimLeft_val
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimLeft n hn i).val =
      if i.val = 0 then 2 * n - 1
      else n + i.val - 1 := by
  change
    (if i.val = 0 then 2 * n - 1
     else n + i.val - 1) % (2 * n) =
    if i.val = 0 then 2 * n - 1
    else n + i.val - 1
  by_cases hz : i.val = 0
  · simp only [ite_eq_left hz]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [ite_eq_right hz]
    exact Nat.mod_eq_of_lt (by omega)

/-- Every left spoke triangle is centered
    at its designated fourth-stage center. -/
theorem secondStageFourthLeftTriangle_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthLeftTriangle n hn i ∈
      mobiusCenteredTriples n
        (secondStageFourthRimCenter n hn i) := by
  classical
  let v := secondStageFourthRimCenter n hn i
  let a := secondStageFourthRimLeft n hn i
  let b := secondStageFourthSpokeVertex n hn i
  have hibound : i.val < n := i.isLt
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change
      (secondStageFourthRimLeft n hn i).val =
      (secondStageFourthSpokeVertex n hn i).val
      at hv
    rw [
      secondStageFourthRimLeft_val n hn i,
      secondStageFourthSpokeVertex_val n hn i
    ] at hv
    split_ifs at hv <;> omega
  have hva : Adjacent n v a := by
    unfold Adjacent
    rw [
      secondStageFourthRimCenter_val n hn i,
      secondStageFourthRimLeft_val n hn i
    ]
    constructor
    · omega
    · by_cases hz : i.val = 0
      · simp only [ite_eq_left hz]
        exact Or.inr (Or.inr
          (Or.inl ⟨trivial, by omega⟩))
      · simp only [ite_eq_right hz]
        exact Or.inr (Or.inl (by omega))
  have hvb : Adjacent n v b :=
    secondStageFourthSpoke_adjacent n hn i
  change
    secondStageFourthLeftTriangle n hn i ∈
      mobiusCenteredTriples n v
  apply
    (centeredTriple_iff_two_neighbors n v
      (secondStageFourthLeftTriangle n hn i)).2
  refine ⟨a, b, hab, hva, hvb, ?_⟩
  ext x
  simp [secondStageFourthLeftTriangle, v, a, b]
  tauto

/-- Every left spoke triangle survives
    the complete third collapse cycle. -/
theorem secondStageFourthLeftTriangle_isFace_final
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageThirdCycleFinal n hn).IsFace
      (secondStageFourthLeftTriangle n hn i :
        Set (Vertex n)) := by
  exact
    secondStageFourthUnusedCentered_isFace
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthLeftTriangle n hn i)
      (secondStageFourthRimCenter_unused n hn i)
      (secondStageFourthLeftTriangle_centered n hn i)

/-- Exact value of each right rim neighbor,
    including the wraparound at 2n. -/
theorem secondStageFourthRimRight_val
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimRight n hn i).val =
      if i.val = 0 then 1
      else if i.val + 1 = n then 0
      else n + i.val + 1 := by
  change
    (if i.val = 0 then 1
     else n + i.val + 1) % (2 * n) =
    if i.val = 0 then 1
    else if i.val + 1 = n then 0
    else n + i.val + 1
  by_cases hz : i.val = 0
  · simp only [ite_eq_left hz]
    exact Nat.mod_eq_of_lt (by omega)
  · by_cases hl : i.val + 1 = n
    · simp only [
        ite_eq_right hz,
        ite_eq_left hl
      ]
      have h : n + i.val + 1 = 2 * n := by
        omega
      rw [h]
      simp
    · simp only [
        ite_eq_right hz,
        ite_eq_right hl
      ]
      exact Nat.mod_eq_of_lt (by omega)

/-- Every right spoke triangle is centered
    at its designated fourth-stage center. -/
theorem secondStageFourthRightTriangle_centered
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRightTriangle n hn i ∈
      mobiusCenteredTriples n
        (secondStageFourthRimCenter n hn i) := by
  classical
  let v := secondStageFourthRimCenter n hn i
  let a := secondStageFourthRimRight n hn i
  let b := secondStageFourthSpokeVertex n hn i
  have hibound : i.val < n := i.isLt
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change
      (secondStageFourthRimRight n hn i).val =
      (secondStageFourthSpokeVertex n hn i).val
      at hv
    rw [
      secondStageFourthRimRight_val n hn i,
      secondStageFourthSpokeVertex_val n hn i
    ] at hv
    split_ifs at hv <;> omega
  have hstep :
      a.val = v.val + 1 ∨
      (a.val = 0 ∧ v.val + 1 = 2 * n) := by
    dsimp only [a, v]
    rw [
      secondStageFourthRimRight_val n hn i,
      secondStageFourthRimCenter_val n hn i
    ]
    by_cases hz : i.val = 0
    · simp only [ite_eq_left hz]
      left
      trivial
    · by_cases hl : i.val + 1 = n
      · simp only [
          ite_eq_right hz,
          ite_eq_left hl
        ]
        right
        exact ⟨trivial, by omega⟩
      · simp only [
          ite_eq_right hz,
          ite_eq_right hl
        ]
        left
        trivial
  have hva : Adjacent n v a := by
    unfold Adjacent
    refine ⟨by omega, ?_⟩
    rcases hstep with hnormal | hwrap
    · exact Or.inl hnormal
    · exact Or.inr
        (Or.inr (Or.inr (Or.inl hwrap)))
  have hvb : Adjacent n v b :=
    secondStageFourthSpoke_adjacent n hn i
  change
    secondStageFourthRightTriangle n hn i ∈
      mobiusCenteredTriples n v
  apply
    (centeredTriple_iff_two_neighbors n v
      (secondStageFourthRightTriangle n hn i)).2
  refine ⟨a, b, hab, hva, hvb, ?_⟩
  ext x
  simp [secondStageFourthRightTriangle, v, a, b]
  tauto

/-- Every right spoke triangle survives
    the complete third collapse cycle. -/
theorem secondStageFourthRightTriangle_isFace_final
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageThirdCycleFinal n hn).IsFace
      (secondStageFourthRightTriangle n hn i :
        Set (Vertex n)) := by
  exact
    secondStageFourthUnusedCentered_isFace
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRightTriangle n hn i)
      (secondStageFourthRimCenter_unused n hn i)
      (secondStageFourthRightTriangle_centered n hn i)

/-- Every left spoke triangle belongs
    to the third-cycle final triangle family. -/
theorem secondStageFourthLeftTriangle_mem_thirdFinal
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthLeftTriangle n hn i ∈
      secondStageThirdCycleFinalTriangles n hn := by
  apply
    (mem_secondStageThirdCycleFinalTriangles_iff
      n hn
      (secondStageFourthLeftTriangle n hn i)).2
  constructor
  · exact
      mobiusCenteredTriple_card_three
        n hn
        (secondStageFourthRimCenter n hn i)
        (secondStageFourthLeftTriangle n hn i)
        (secondStageFourthLeftTriangle_centered n hn i)
  · exact
      secondStageFourthLeftTriangle_isFace_final
        n hn i

/-- Every right spoke triangle belongs
    to the third-cycle final triangle family. -/
theorem secondStageFourthRightTriangle_mem_thirdFinal
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthRightTriangle n hn i ∈
      secondStageThirdCycleFinalTriangles n hn := by
  apply
    (mem_secondStageThirdCycleFinalTriangles_iff
      n hn
      (secondStageFourthRightTriangle n hn i)).2
  constructor
  · exact
      mobiusCenteredTriple_card_three
        n hn
        (secondStageFourthRimCenter n hn i)
        (secondStageFourthRightTriangle n hn i)
        (secondStageFourthRightTriangle_centered n hn i)
  · exact
      secondStageFourthRightTriangle_isFace_final
        n hn i

/-- The complete spoke candidate family
    belongs to the third-cycle final
    triangle family. -/
theorem secondStageFourthSpokeTriangles_subset_thirdFinal
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthSpokeTriangles n hn ⊆
      secondStageThirdCycleFinalTriangles n hn := by
  classical
  intro u hu
  rcases
    (mem_secondStageFourthSpokeTriangles_iff
      n hn u).mp hu with
    ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [hi]
    exact
      secondStageFourthLeftTriangle_mem_thirdFinal
        n hn i
  · rw [hi]
    exact
      secondStageFourthRightTriangle_mem_thirdFinal
        n hn i

/-- The opposite vertex is never a vertex
    of its designated rim triangle. -/
theorem secondStageFourthSpoke_not_mem_rim
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthSpokeVertex n hn i ∉
      secondStageFourthRimTriangle n hn i := by
  classical
  have hsc :
      secondStageFourthSpokeVertex n hn i ≠
        secondStageFourthRimCenter n hn i :=
    secondStageFourthSpoke_ne_center n hn i
  have hsl :
      secondStageFourthSpokeVertex n hn i ≠
        secondStageFourthRimLeft n hn i := by
    intro h
    have hv := congrArg Fin.val h
    rw [
      secondStageFourthSpokeVertex_val n hn i,
      secondStageFourthRimLeft_val n hn i
    ] at hv
    split_ifs at hv <;> omega
  have hsr :
      secondStageFourthSpokeVertex n hn i ≠
        secondStageFourthRimRight n hn i := by
    intro h
    have hv := congrArg Fin.val h
    rw [
      secondStageFourthSpokeVertex_val n hn i,
      secondStageFourthRimRight_val n hn i
    ] at hv
    split_ifs at hv <;> omega
  change
    secondStageFourthSpokeVertex n hn i ∉
      ({secondStageFourthRimCenter n hn i,
        secondStageFourthRimRight n hn i,
        secondStageFourthRimLeft n hn i} :
          Finset (Vertex n))
  simp only [
    Finset.mem_insert,
    Finset.mem_singleton,
    not_or
  ]
  exact ⟨hsc, hsr, hsl⟩

/-- A centered triangle containing the
    opposite vertex cannot equal any
    indexed rim triangle. -/
private theorem fourthSpoke_centered_ne_rim
    (n : ℕ) (hn : n ≥ 4)
    (i j : Fin n)
    (t : Finset (Vertex n))
    (hc :
      t ∈ mobiusCenteredTriples n
        (secondStageFourthRimCenter n hn i))
    (hs :
      secondStageFourthSpokeVertex n hn i ∈ t) :
    t ≠ secondStageFourthRimTriangle n hn j := by
  intro heq
  have hj :
      t ∈ mobiusCenteredTriples n
        (secondStageFourthRimCenter n hn j) := by
    rw [heq]
    exact secondStageFourthRimTriangle_centered
      n hn j
  have hcenters :
      secondStageFourthRimCenter n hn i =
        secondStageFourthRimCenter n hn j :=
    mobiusCenteredTriple_unique_center
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimCenter n hn j)
      t hc hj
  have hij : i = j :=
    secondStageFourthRimCenter_injective
      n hn hcenters
  subst j
  have hrim :
      secondStageFourthSpokeVertex n hn i ∈
        secondStageFourthRimTriangle n hn i := by
    rw [← heq]
    exact hs
  exact secondStageFourthSpoke_not_mem_rim
    n hn i hrim

/-- The left and right spoke families
    are disjoint from the previously
    removed rim triangle family. -/
theorem secondStageFourthSpokeTriangles_disjoint_rim
    (n : ℕ) (hn : n ≥ 4) :
    Disjoint
      (secondStageFourthSpokeTriangles n hn)
      (secondStageFourthRimTriangles n hn) := by
  classical
  apply Finset.disjoint_left.mpr
  intro t htsp htrim
  have hrim :
      ∃ j : Fin n,
        t = secondStageFourthRimTriangle n hn j := by
    unfold secondStageFourthRimTriangles at htrim
    obtain ⟨j, _, hj⟩ :=
      Finset.mem_image.mp htrim
    exact ⟨j, hj.symm⟩
  obtain ⟨j, hj⟩ := hrim
  rcases
    (mem_secondStageFourthSpokeTriangles_iff
      n hn t).mp htsp with
    ⟨i, hi⟩ | ⟨i, hi⟩
  · have hnot :=
      fourthSpoke_centered_ne_rim
        n hn i j
        (secondStageFourthLeftTriangle n hn i)
        (secondStageFourthLeftTriangle_centered
          n hn i)
        (by simp [secondStageFourthLeftTriangle])
    exact hnot (hi.symm.trans hj)
  · have hnot :=
      fourthSpoke_centered_ne_rim
        n hn i j
        (secondStageFourthRightTriangle n hn i)
        (secondStageFourthRightTriangle_centered
          n hn i)
        (by simp [secondStageFourthRightTriangle])
    exact hnot (hi.symm.trans hj)

/-- Every spoke triangle survives
    the first n fourth-stage collapses. -/
theorem secondStageFourthSpokeTriangles_subset_remaining
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthSpokeTriangles n hn ⊆
      secondStageFourthRimRemainingTriangles n hn := by
  classical
  intro u hu
  unfold secondStageFourthRimRemainingTriangles
  apply Finset.mem_sdiff.mpr
  constructor
  · exact
      secondStageFourthSpokeTriangles_subset_thirdFinal
        n hn hu
  · exact
      (Finset.disjoint_left.mp
        (secondStageFourthSpokeTriangles_disjoint_rim
          n hn)) hu

/-- Every left spoke triangle survives
    the first fourth-stage collapse family. -/
theorem secondStageFourthLeftTriangle_isFace_afterRim
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimAfter n hn Finset.univ).IsFace
      (secondStageFourthLeftTriangle n hn i :
        Set (Vertex n)) := by
  have hm :
      secondStageFourthLeftTriangle n hn i ∈
        secondStageFourthRimRemainingTriangles n hn := by
    apply secondStageFourthSpokeTriangles_subset_remaining
      n hn
    apply
      (mem_secondStageFourthSpokeTriangles_iff
        n hn
        (secondStageFourthLeftTriangle n hn i)).2
    exact Or.inl ⟨i, rfl⟩
  exact
    ((mem_secondStageFourthRimRemainingTriangles_iff
      n hn
      (secondStageFourthLeftTriangle n hn i)).mp hm).2

/-- Every right spoke triangle survives
    the first fourth-stage collapse family. -/
theorem secondStageFourthRightTriangle_isFace_afterRim
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimAfter n hn Finset.univ).IsFace
      (secondStageFourthRightTriangle n hn i :
        Set (Vertex n)) := by
  have hm :
      secondStageFourthRightTriangle n hn i ∈
        secondStageFourthRimRemainingTriangles n hn := by
    apply secondStageFourthSpokeTriangles_subset_remaining
      n hn
    apply
      (mem_secondStageFourthSpokeTriangles_iff
        n hn
        (secondStageFourthRightTriangle n hn i)).2
    exact Or.inr ⟨i, rfl⟩
  exact
    ((mem_secondStageFourthRimRemainingTriangles_iff
      n hn
      (secondStageFourthRightTriangle n hn i)).mp hm).2

/-- Different indices give different
    left spoke triangles. -/
theorem secondStageFourthLeftTriangle_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStageFourthLeftTriangle n hn) := by
  intro i j hij
  have hi :=
    secondStageFourthLeftTriangle_centered n hn i
  have hj :
      secondStageFourthLeftTriangle n hn i ∈
        mobiusCenteredTriples n
          (secondStageFourthRimCenter n hn j) := by
    rw [hij]
    exact secondStageFourthLeftTriangle_centered n hn j
  have hc :
      secondStageFourthRimCenter n hn i =
        secondStageFourthRimCenter n hn j :=
    mobiusCenteredTriple_unique_center
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimCenter n hn j)
      (secondStageFourthLeftTriangle n hn i)
      hi hj
  exact secondStageFourthRimCenter_injective n hn hc

/-- Different indices give different
    right spoke triangles. -/
theorem secondStageFourthRightTriangle_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective
      (secondStageFourthRightTriangle n hn) := by
  intro i j hij
  have hi :=
    secondStageFourthRightTriangle_centered n hn i
  have hj :
      secondStageFourthRightTriangle n hn i ∈
        mobiusCenteredTriples n
          (secondStageFourthRimCenter n hn j) := by
    rw [hij]
    exact secondStageFourthRightTriangle_centered n hn j
  have hc :
      secondStageFourthRimCenter n hn i =
        secondStageFourthRimCenter n hn j :=
    mobiusCenteredTriple_unique_center
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimCenter n hn j)
      (secondStageFourthRightTriangle n hn i)
      hi hj
  exact secondStageFourthRimCenter_injective n hn hc

/-- The left family consists of
    exactly n distinct triangles. -/
theorem secondStageFourthLeftTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (Finset.univ.image
      (secondStageFourthLeftTriangle n hn)).card = n := by
  classical
  rw [Finset.card_image_of_injective _
    (secondStageFourthLeftTriangle_injective n hn)]
  simp

/-- The right family consists of
    exactly n distinct triangles. -/
theorem secondStageFourthRightTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (Finset.univ.image
      (secondStageFourthRightTriangle n hn)).card = n := by
  classical
  rw [Finset.card_image_of_injective _
    (secondStageFourthRightTriangle_injective n hn)]
  simp

/-- At each index, the left and right
    spoke triangles are distinct. -/
theorem secondStageFourthLeftRightTriangle_ne
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthLeftTriangle n hn i ≠
      secondStageFourthRightTriangle n hn i := by
  classical
  let c := secondStageFourthRimCenter n hn i
  let l := secondStageFourthRimLeft n hn i
  let r := secondStageFourthRimRight n hn i
  let s := secondStageFourthSpokeVertex n hn i
  have hlc : l ≠ c := by
    intro h
    have hv := congrArg Fin.val h
    rw [
      secondStageFourthRimLeft_val n hn i,
      secondStageFourthRimCenter_val n hn i
    ] at hv
    split_ifs at hv <;> omega
  have hlr : l ≠ r := by
    intro h
    have hv := congrArg Fin.val h
    rw [
      secondStageFourthRimLeft_val n hn i,
      secondStageFourthRimRight_val n hn i
    ] at hv
    split_ifs at hv <;> omega
  have hls : l ≠ s := by
    intro h
    have hm :
        l ∈ secondStageFourthRimTriangle n hn i := by
      simp [secondStageFourthRimTriangle, l]
    rw [h] at hm
    exact secondStageFourthSpoke_not_mem_rim
      n hn i hm
  intro heq
  have hm :
      l ∈ secondStageFourthRightTriangle n hn i := by
    rw [← heq]
    simp [secondStageFourthLeftTriangle, l]
  change l ∈ ({c, r, s} : Finset (Vertex n)) at hm
  simp only [
    Finset.mem_insert,
    Finset.mem_singleton
  ] at hm
  rcases hm with h | h | h
  · exact hlc h
  · exact hlr h
  · exact hls h

/-- The complete left and right
    spoke families are disjoint. -/
theorem secondStageFourthLeftRightTriangles_disjoint
    (n : ℕ) (hn : n ≥ 4) :
    Disjoint
      (Finset.univ.image
        (secondStageFourthLeftTriangle n hn))
      (Finset.univ.image
        (secondStageFourthRightTriangle n hn)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro t htleft htright
  obtain ⟨i, _, hi⟩ :=
    Finset.mem_image.mp htleft
  obtain ⟨j, _, hj⟩ :=
    Finset.mem_image.mp htright
  have ht :
      secondStageFourthLeftTriangle n hn i =
        secondStageFourthRightTriangle n hn j :=
    hi.trans hj.symm
  have hc :
      secondStageFourthRimCenter n hn i =
        secondStageFourthRimCenter n hn j := by
    apply mobiusCenteredTriple_unique_center
      n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRimCenter n hn j)
      (secondStageFourthLeftTriangle n hn i)
    · exact secondStageFourthLeftTriangle_centered
        n hn i
    · rw [ht]
      exact secondStageFourthRightTriangle_centered
        n hn j
  have hij : i = j :=
    secondStageFourthRimCenter_injective
      n hn hc
  subst j
  exact
    (secondStageFourthLeftRightTriangle_ne
      n hn i) ht

/-- The complete spoke family contains
    exactly 2n distinct triangles. -/
theorem secondStageFourthSpokeTriangles_card
    (n : ℕ) (hn : n ≥ 4) :
    (secondStageFourthSpokeTriangles n hn).card =
      2 * n := by
  classical
  unfold secondStageFourthSpokeTriangles
  rw [
    Finset.card_union_of_disjoint
      (secondStageFourthLeftRightTriangles_disjoint
        n hn)
  ]
  rw [
    secondStageFourthLeftTriangles_card n hn,
    secondStageFourthRightTriangles_card n hn
  ]
  omega

/-- The left and right spoke families
    are exactly all triangles remaining
    after the first n rim collapses. -/
theorem secondStageFourthSpokeTriangles_eq_remaining
    (n : ℕ) (hn : n ≥ 4) :
    secondStageFourthSpokeTriangles n hn =
      secondStageFourthRimRemainingTriangles n hn := by
  classical
  apply Finset.eq_of_subset_of_card_le
    (secondStageFourthSpokeTriangles_subset_remaining
      n hn)
  rw [
    secondStageFourthSpokeTriangles_card n hn,
    secondStageFourthRimRemainingTriangles_card n hn
  ]

/-- Adjusted left edge: at index one,
    select the edge joining the center
    to the left rim neighbor. -/
noncomputable def secondStageFourthLeftEdgeAdjusted
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) : Finset (Vertex n) :=
  if i.val = 1 then
    {secondStageFourthRimCenter n hn i,
     secondStageFourthRimLeft n hn i}
  else
    secondStageFourthLeftEdge n hn i

/-- The adjusted left edge is contained
    in its designated triangle. -/
theorem secondStageFourthLeftEdgeAdjusted_subset
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    secondStageFourthLeftEdgeAdjusted n hn i ⊆
      secondStageFourthLeftTriangle n hn i := by
  classical
  by_cases hi : i.val = 1
  · have h :
        secondStageFourthLeftEdgeAdjusted n hn i =
          {secondStageFourthRimCenter n hn i,
           secondStageFourthRimLeft n hn i} := by
      simp [secondStageFourthLeftEdgeAdjusted, hi]
    rw [h]
    intro x hx
    simp only [
      Finset.mem_insert,
      Finset.mem_singleton
    ] at hx
    rcases hx with rfl | rfl
    · simp [secondStageFourthLeftTriangle]
    · simp [secondStageFourthLeftTriangle]
  · simpa [secondStageFourthLeftEdgeAdjusted, hi]
      using secondStageFourthLeftEdge_subset n hn i

/-- Every adjusted left edge survives
    the first n fourth-stage collapses. -/
theorem secondStageFourthLeftEdgeAdjusted_isFace
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimAfter n hn Finset.univ).IsFace
      (secondStageFourthLeftEdgeAdjusted n hn i :
        Set (Vertex n)) := by
  exact
    (secondStageFourthRimAfter n hn Finset.univ).downward_closed
      (secondStageFourthLeftTriangle n hn i :
        Set (Vertex n))
      (secondStageFourthLeftEdgeAdjusted n hn i :
        Set (Vertex n))
      (by
        intro x hx
        exact
          secondStageFourthLeftEdgeAdjusted_subset
            n hn i hx)
      (secondStageFourthLeftTriangle_isFace_afterRim
        n hn i)

/-- Every adjusted right edge survives
    the first n fourth-stage collapses. -/
theorem secondStageFourthRightEdgeAdjusted_isFace
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRimAfter n hn Finset.univ).IsFace
      (secondStageFourthRightEdgeAdjusted n hn i :
        Set (Vertex n)) := by
  exact
    (secondStageFourthRimAfter n hn Finset.univ).downward_closed
      (secondStageFourthRightTriangle n hn i :
        Set (Vertex n))
      (secondStageFourthRightEdgeAdjusted n hn i :
        Set (Vertex n))
      (by
        intro x hx
        exact
          secondStageFourthRightEdgeAdjusted_subset
            n hn i hx)
      (secondStageFourthRightTriangle_isFace_afterRim
        n hn i)

/-- Every adjusted left candidate edge
    contains exactly two vertices. -/
theorem secondStageFourthLeftEdgeAdjusted_card_two
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthLeftEdgeAdjusted n hn i).card = 2 := by
  classical
  by_cases hi : i.val = 1
  · have hne :
        secondStageFourthRimCenter n hn i ≠
          secondStageFourthRimLeft n hn i := by
      intro h
      have hv := congrArg Fin.val h
      rw [
        secondStageFourthRimCenter_val n hn i,
        secondStageFourthRimLeft_val n hn i
      ] at hv
      split_ifs at hv <;> omega
    simp only [
      secondStageFourthLeftEdgeAdjusted,
      ite_eq_left hi
    ]
    simp [hne]
  · have hne :
        secondStageFourthRimLeft n hn i ≠
          secondStageFourthSpokeVertex n hn i := by
      intro h
      have hm :
          secondStageFourthSpokeVertex n hn i ∈
            secondStageFourthRimTriangle n hn i := by
        rw [← h]
        simp [secondStageFourthRimTriangle]
      exact
        secondStageFourthSpoke_not_mem_rim
          n hn i hm
    simp only [
      secondStageFourthLeftEdgeAdjusted,
      ite_eq_right hi
    ]
    simp [secondStageFourthLeftEdge, hne]

/-- Every adjusted right candidate edge
    contains exactly two vertices. -/
theorem secondStageFourthRightEdgeAdjusted_card_two
    (n : ℕ) (hn : n ≥ 4)
    (i : Fin n) :
    (secondStageFourthRightEdgeAdjusted n hn i).card = 2 := by
  classical
  by_cases hi : i.val = 0
  · have hne :
        secondStageFourthRimCenter n hn i ≠
          secondStageFourthRimRight n hn i := by
      intro h
      have hv := congrArg Fin.val h
      rw [
        secondStageFourthRimCenter_val n hn i,
        secondStageFourthRimRight_val n hn i
      ] at hv
      split_ifs at hv
    simp only [
      secondStageFourthRightEdgeAdjusted,
      ite_eq_left hi
    ]
    simp [hne]
  · have hne :
        secondStageFourthRimRight n hn i ≠
          secondStageFourthSpokeVertex n hn i := by
      intro h
      have hm :
          secondStageFourthSpokeVertex n hn i ∈
            secondStageFourthRimTriangle n hn i := by
        rw [← h]
        simp [secondStageFourthRimTriangle]
      exact
        secondStageFourthSpoke_not_mem_rim
          n hn i hm
    simp only [
      secondStageFourthRightEdgeAdjusted,
      ite_eq_right hi
    ]
    simp [secondStageFourthRightEdge, hne]

/-- A two-vertex edge contained in exactly
    one surviving spoke triangle determines
    an elementary collapse pair. -/
theorem secondStageFourth_free_of_unique_spoke
    (n : ℕ) (hn : n ≥ 4)
    (e t : Finset (Vertex n))
    (he : e.card = 2)
    (ht : t.card = 3)
    (htface :
      (secondStageFourthRimAfter n hn Finset.univ).IsFace
        (t : Set (Vertex n)))
    (hesub : e ⊆ t)
    (hunique :
      ∀ u ∈ secondStageFourthSpokeTriangles n hn,
        e ⊆ u → u = t) :
    IsElementaryCollapsePair n
      (secondStageFourthRimAfter n hn Finset.univ)
      e t := by
  classical
  let K := secondStageFourthRimAfter n hn Finset.univ
  have hne : e ≠ t := by
    intro h
    have hc := congrArg Finset.card h
    omega
  have hproper : e ⊂ t :=
    ssubset_of_subset_of_ne hesub hne
  have heface : K.IsFace (e : Set (Vertex n)) :=
    K.downward_closed
      (t : Set (Vertex n))
      (e : Set (Vertex n))
      (by
        intro x hx
        exact hesub hx)
      htface
  refine ⟨
    heface,
    htface,
    Finset.card_pos.mp (by omega),
    hproper,
    (by omega),
    ?_
  ⟩
  intro ρ hρ hρe
  by_cases hρeq :
      ρ = (e : Set (Vertex n))
  · exact Or.inl hρeq
  · right
    let u : Finset (Vertex n) :=
      Finset.univ.filter
        (fun x : Vertex n => x ∈ ρ)
    have hu_set :
        (u : Set (Vertex n)) = ρ := by
      ext x
      simp [u]
    have hρu : K.IsFace (u : Set (Vertex n)) := by
      rw [hu_set]
      exact hρ
    have heu : e ⊆ u := by
      intro x hx
      have hxρ : x ∈ ρ := hρe hx
      simp [u, hxρ]
    have hbase :
        (secondStagePathChain n hn n).IsFace
          (u : Set (Vertex n)) := by
      have hfourth :=
        ((secondStageFourthRimAfter_isFace_iff
          n hn Finset.univ u).mp hρu).1
      exact
        ((secondStageThirdCycleFinal_isFace_iff
          n hn u).mp hfourth).1
    have hle : u.card ≤ 3 :=
      secondStagePathChain_card_le_three
        n hn u hbase
    have hge : 2 ≤ u.card := by
      have hc := Finset.card_le_card heu
      omega
    have hu3 : u.card = 3 := by
      by_contra hnot
      have htwo : u.card = 2 := by omega
      have heq : e = u :=
        Finset.eq_of_subset_of_card_le
          heu (by omega)
      apply hρeq
      calc
        ρ = (u : Set (Vertex n)) := hu_set.symm
        _ = (e : Set (Vertex n)) := by
          rw [← heq]
    have humem :
        u ∈ secondStageFourthSpokeTriangles n hn := by
      rw [secondStageFourthSpokeTriangles_eq_remaining
        n hn]
      exact
        (mem_secondStageFourthRimRemainingTriangles_iff
          n hn u).2
          ⟨hu3, hρu⟩
    have hut : u = t :=
      hunique u humem heu
    calc
      ρ = (u : Set (Vertex n)) := hu_set.symm
      _ = (t : Set (Vertex n)) :=
        congrArg
          (fun s : Finset (Vertex n) =>
            (s : Set (Vertex n))) hut

/-- It suffices to check uniqueness
    separately against all left and
    all right spoke triangles. -/
theorem secondStageFourth_spoke_unique_of_cases
    (n : ℕ) (hn : n ≥ 4)
    (e t : Finset (Vertex n))
    (hleft :
      ∀ j : Fin n,
        e ⊆ secondStageFourthLeftTriangle n hn j →
        secondStageFourthLeftTriangle n hn j = t)
    (hright :
      ∀ j : Fin n,
        e ⊆ secondStageFourthRightTriangle n hn j →
        secondStageFourthRightTriangle n hn j = t) :
    ∀ u ∈ secondStageFourthSpokeTriangles n hn,
      e ⊆ u → u = t := by
  classical
  intro u hu heu
  rcases
    (mem_secondStageFourthSpokeTriangles_iff
      n hn u).mp hu with
    ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hj] at heu ⊢
    exact hleft j heu
  · rw [hj] at heu ⊢
    exact hright j heu

private theorem fourthSpoke_left_membership_values
    (n : ℕ) (hn : n ≥ 4)
    (j : Fin n) (x : Vertex n)
    (hx : x ∈ secondStageFourthLeftTriangle n hn j) :
    x.val = (if j.val = 0 then 0 else n + j.val) ∨
    x.val = (if j.val = 0 then 2 * n - 1 else n + j.val - 1) ∨
    x.val = (if j.val = 0 then n else j.val) := by
  change x ∈ ({secondStageFourthRimCenter n hn j,
    secondStageFourthRimLeft n hn j,
    secondStageFourthSpokeVertex n hn j} : Finset (Vertex n)) at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h
  · left
    exact (congrArg Fin.val h).trans
      (secondStageFourthRimCenter_val n hn j)
  · right
    left
    exact (congrArg Fin.val h).trans
      (secondStageFourthRimLeft_val n hn j)
  · right
    right
    exact (congrArg Fin.val h).trans
      (secondStageFourthSpokeVertex_val n hn j)

private theorem fourthSpoke_right_membership_values
    (n : ℕ) (hn : n ≥ 4)
    (j : Fin n) (x : Vertex n)
    (hx : x ∈ secondStageFourthRightTriangle n hn j) :
    x.val = (if j.val = 0 then 0 else n + j.val) ∨
    x.val = (if j.val = 0 then 1 else
      if j.val + 1 = n then 0 else n + j.val + 1) ∨
    x.val = (if j.val = 0 then n else j.val) := by
  change x ∈ ({secondStageFourthRimCenter n hn j,
    secondStageFourthRimRight n hn j,
    secondStageFourthSpokeVertex n hn j} : Finset (Vertex n)) at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h
  · left
    exact (congrArg Fin.val h).trans
      (secondStageFourthRimCenter_val n hn j)
  · right
    left
    exact (congrArg Fin.val h).trans
      (secondStageFourthRimRight_val n hn j)
  · right
    right
    exact (congrArg Fin.val h).trans
      (secondStageFourthSpokeVertex_val n hn j)

private theorem fourthSpoke_adjusted_left_has_left
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    secondStageFourthRimLeft n hn i ∈
      secondStageFourthLeftEdgeAdjusted n hn i := by
  classical
  by_cases hi : i.val = 1
  · simp [secondStageFourthLeftEdgeAdjusted, hi]
  · simp [secondStageFourthLeftEdgeAdjusted,
      secondStageFourthLeftEdge, hi]

private theorem fourthSpoke_adjusted_right_has_right
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    secondStageFourthRimRight n hn i ∈
      secondStageFourthRightEdgeAdjusted n hn i := by
  classical
  by_cases hi : i.val = 0
  · simp [secondStageFourthRightEdgeAdjusted, hi]
  · simp [secondStageFourthRightEdgeAdjusted,
      secondStageFourthRightEdge, hi]

/-- An adjusted left edge cannot be contained in a left triangle
    of a different index. -/
theorem fourthSpoke_leftEdge_left_forces_index
    (n : ℕ) (hn : n ≥ 4) (i j : Fin n)
    (hsub : secondStageFourthLeftEdgeAdjusted n hn i ⊆
      secondStageFourthLeftTriangle n hn j) :
    i = j := by
  have hleft := fourthSpoke_left_membership_values n hn j
    (secondStageFourthRimLeft n hn i)
    (hsub (fourthSpoke_adjusted_left_has_left n hn i))
  rw [secondStageFourthRimLeft_val n hn i] at hleft
  have hiBound : i.val < n := i.isLt
  have hjBound : j.val < n := j.isLt
  by_cases hi : i.val = 1
  · have hcenter := fourthSpoke_left_membership_values n hn j
      (secondStageFourthRimCenter n hn i)
      (hsub (by
        simp [secondStageFourthLeftEdgeAdjusted, hi]))
    rw [secondStageFourthRimCenter_val n hn i] at hcenter
    have hval : i.val = j.val := by
      rcases hleft with hleft | hleft | hleft <;>
      rcases hcenter with hcenter | hcenter | hcenter <;>
      split_ifs at hleft hcenter <;> omega
    exact Fin.ext hval
  · have hspoke := fourthSpoke_left_membership_values n hn j
      (secondStageFourthSpokeVertex n hn i)
      (hsub (by
        simp [secondStageFourthLeftEdgeAdjusted,
          secondStageFourthLeftEdge, hi]))
    rw [secondStageFourthSpokeVertex_val n hn i] at hspoke
    have hval : i.val = j.val := by
      rcases hleft with hleft | hleft | hleft <;>
      rcases hspoke with hspoke | hspoke | hspoke <;>
      split_ifs at hleft hspoke <;> omega
    exact Fin.ext hval

/-- An adjusted left edge is not contained in any right triangle. -/
theorem fourthSpoke_leftEdge_not_subset_right
    (n : ℕ) (hn : n ≥ 4) (i j : Fin n) :
    ¬ secondStageFourthLeftEdgeAdjusted n hn i ⊆
      secondStageFourthRightTriangle n hn j := by
  intro hsub
  have hleft := fourthSpoke_right_membership_values n hn j
    (secondStageFourthRimLeft n hn i)
    (hsub (fourthSpoke_adjusted_left_has_left n hn i))
  rw [secondStageFourthRimLeft_val n hn i] at hleft
  have hiBound : i.val < n := i.isLt
  have hjBound : j.val < n := j.isLt
  by_cases hi : i.val = 1
  · have hcenter := fourthSpoke_right_membership_values n hn j
      (secondStageFourthRimCenter n hn i)
      (hsub (by
        simp [secondStageFourthLeftEdgeAdjusted, hi]))
    rw [secondStageFourthRimCenter_val n hn i] at hcenter
    rcases hleft with hleft | hleft | hleft <;>
    rcases hcenter with hcenter | hcenter | hcenter <;>
    split_ifs at hleft hcenter <;> omega
  · have hspoke := fourthSpoke_right_membership_values n hn j
      (secondStageFourthSpokeVertex n hn i)
      (hsub (by
        simp [secondStageFourthLeftEdgeAdjusted,
          secondStageFourthLeftEdge, hi]))
    rw [secondStageFourthSpokeVertex_val n hn i] at hspoke
    rcases hleft with hleft | hleft | hleft <;>
    rcases hspoke with hspoke | hspoke | hspoke <;>
    split_ifs at hleft hspoke <;> omega

/-- An adjusted right edge cannot be contained in a right triangle
    of a different index. -/
theorem fourthSpoke_rightEdge_right_forces_index
    (n : ℕ) (hn : n ≥ 4) (i j : Fin n)
    (hsub : secondStageFourthRightEdgeAdjusted n hn i ⊆
      secondStageFourthRightTriangle n hn j) :
    i = j := by
  have hright := fourthSpoke_right_membership_values n hn j
    (secondStageFourthRimRight n hn i)
    (hsub (fourthSpoke_adjusted_right_has_right n hn i))
  rw [secondStageFourthRimRight_val n hn i] at hright
  have hiBound : i.val < n := i.isLt
  have hjBound : j.val < n := j.isLt
  by_cases hi : i.val = 0
  · have hcenter := fourthSpoke_right_membership_values n hn j
      (secondStageFourthRimCenter n hn i)
      (hsub (by
        simp [secondStageFourthRightEdgeAdjusted, hi]))
    rw [secondStageFourthRimCenter_val n hn i] at hcenter
    have hval : i.val = j.val := by
      rcases hright with hright | hright | hright <;>
      rcases hcenter with hcenter | hcenter | hcenter <;>
      split_ifs at hright hcenter <;> omega
    exact Fin.ext hval
  · have hspoke := fourthSpoke_right_membership_values n hn j
      (secondStageFourthSpokeVertex n hn i)
      (hsub (by
        simp [secondStageFourthRightEdgeAdjusted,
          secondStageFourthRightEdge, hi]))
    rw [secondStageFourthSpokeVertex_val n hn i] at hspoke
    have hval : i.val = j.val := by
      rcases hright with hright | hright | hright <;>
      rcases hspoke with hspoke | hspoke | hspoke <;>
      split_ifs at hright hspoke <;> omega
    exact Fin.ext hval

/-- An adjusted right edge is not contained in any left triangle. -/
theorem fourthSpoke_rightEdge_not_subset_left
    (n : ℕ) (hn : n ≥ 4) (i j : Fin n) :
    ¬ secondStageFourthRightEdgeAdjusted n hn i ⊆
      secondStageFourthLeftTriangle n hn j := by
  intro hsub
  have hright := fourthSpoke_left_membership_values n hn j
    (secondStageFourthRimRight n hn i)
    (hsub (fourthSpoke_adjusted_right_has_right n hn i))
  rw [secondStageFourthRimRight_val n hn i] at hright
  have hiBound : i.val < n := i.isLt
  have hjBound : j.val < n := j.isLt
  by_cases hi : i.val = 0
  · have hcenter := fourthSpoke_left_membership_values n hn j
      (secondStageFourthRimCenter n hn i)
      (hsub (by
        simp [secondStageFourthRightEdgeAdjusted, hi]))
    rw [secondStageFourthRimCenter_val n hn i] at hcenter
    rcases hright with hright | hright | hright <;>
    rcases hcenter with hcenter | hcenter | hcenter <;>
    split_ifs at hright hcenter <;> omega
  · have hspoke := fourthSpoke_left_membership_values n hn j
      (secondStageFourthSpokeVertex n hn i)
      (hsub (by
        simp [secondStageFourthRightEdgeAdjusted,
          secondStageFourthRightEdge, hi]))
    rw [secondStageFourthSpokeVertex_val n hn i] at hspoke
    rcases hright with hright | hright | hright <;>
    rcases hspoke with hspoke | hspoke | hspoke <;>
    split_ifs at hright hspoke <;> omega

/-- The adjusted left edge belongs to only its designated triangle
    among all remaining fourth-stage triangles. -/
theorem fourthSpoke_leftEdge_unique
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    ∀ u ∈ secondStageFourthSpokeTriangles n hn,
      secondStageFourthLeftEdgeAdjusted n hn i ⊆ u →
      u = secondStageFourthLeftTriangle n hn i := by
  apply secondStageFourth_spoke_unique_of_cases
    n hn
    (secondStageFourthLeftEdgeAdjusted n hn i)
    (secondStageFourthLeftTriangle n hn i)
  · intro j hsub
    have hij := fourthSpoke_leftEdge_left_forces_index
      n hn i j hsub
    subst j
    rfl
  · intro j hsub
    exact False.elim
      (fourthSpoke_leftEdge_not_subset_right n hn i j hsub)

/-- The adjusted right edge belongs to only its designated triangle
    among all remaining fourth-stage triangles. -/
theorem fourthSpoke_rightEdge_unique
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    ∀ u ∈ secondStageFourthSpokeTriangles n hn,
      secondStageFourthRightEdgeAdjusted n hn i ⊆ u →
      u = secondStageFourthRightTriangle n hn i := by
  apply secondStageFourth_spoke_unique_of_cases
    n hn
    (secondStageFourthRightEdgeAdjusted n hn i)
    (secondStageFourthRightTriangle n hn i)
  · intro j hsub
    exact False.elim
      (fourthSpoke_rightEdge_not_subset_left n hn i j hsub)
  · intro j hsub
    have hij := fourthSpoke_rightEdge_right_forces_index
      n hn i j hsub
    subst j
    rfl

/-- Left adjusted pairs are free in the intermediate complex. -/
theorem fourthSpoke_left_final_pair
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    IsElementaryCollapsePair n
      (secondStageFourthRimAfter n hn Finset.univ)
      (secondStageFourthLeftEdgeAdjusted n hn i)
      (secondStageFourthLeftTriangle n hn i) := by
  exact secondStageFourth_free_of_unique_spoke n hn
    (secondStageFourthLeftEdgeAdjusted n hn i)
    (secondStageFourthLeftTriangle n hn i)
    (secondStageFourthLeftEdgeAdjusted_card_two n hn i)
    (mobiusCenteredTriple_card_three n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthLeftTriangle n hn i)
      (secondStageFourthLeftTriangle_centered n hn i))
    (secondStageFourthLeftTriangle_isFace_afterRim n hn i)
    (secondStageFourthLeftEdgeAdjusted_subset n hn i)
    (fourthSpoke_leftEdge_unique n hn i)

/-- Right adjusted pairs are free in the intermediate complex. -/
theorem fourthSpoke_right_final_pair
    (n : ℕ) (hn : n ≥ 4) (i : Fin n) :
    IsElementaryCollapsePair n
      (secondStageFourthRimAfter n hn Finset.univ)
      (secondStageFourthRightEdgeAdjusted n hn i)
      (secondStageFourthRightTriangle n hn i) := by
  exact secondStageFourth_free_of_unique_spoke n hn
    (secondStageFourthRightEdgeAdjusted n hn i)
    (secondStageFourthRightTriangle n hn i)
    (secondStageFourthRightEdgeAdjusted_card_two n hn i)
    (mobiusCenteredTriple_card_three n hn
      (secondStageFourthRimCenter n hn i)
      (secondStageFourthRightTriangle n hn i)
      (secondStageFourthRightTriangle_centered n hn i))
    (secondStageFourthRightTriangle_isFace_afterRim n hn i)
    (secondStageFourthRightEdgeAdjusted_subset n hn i)
    (fourthSpoke_rightEdge_unique n hn i)
/-- A tag selects either a left or a right spoke collapse. -/
abbrev fourthSpokeIndex (n : ℕ) := Sum (Fin n) (Fin n)

/-- Selected free edge for a tagged spoke collapse. -/
noncomputable def fourthSpokeEdge
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) : Finset (Vertex n) :=
  match k with
  | .inl i => secondStageFourthLeftEdgeAdjusted n hn i
  | .inr i => secondStageFourthRightEdgeAdjusted n hn i

/-- Selected coface for a tagged spoke collapse. -/
noncomputable def fourthSpokeTriangle
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) : Finset (Vertex n) :=
  match k with
  | .inl i => secondStageFourthLeftTriangle n hn i
  | .inr i => secondStageFourthRightTriangle n hn i

/-- Every tagged free edge has exactly two vertices. -/
theorem fourthSpokeEdge_card_two
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) :
    (fourthSpokeEdge n hn k).card = 2 := by
  cases k with
  | inl i => exact secondStageFourthLeftEdgeAdjusted_card_two n hn i
  | inr i => exact secondStageFourthRightEdgeAdjusted_card_two n hn i

/-- Every tagged triangle has exactly three vertices. -/
theorem fourthSpokeTriangle_card_three
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) :
    (fourthSpokeTriangle n hn k).card = 3 := by
  cases k with
  | inl i =>
      exact mobiusCenteredTriple_card_three n hn
        (secondStageFourthRimCenter n hn i)
        (secondStageFourthLeftTriangle n hn i)
        (secondStageFourthLeftTriangle_centered n hn i)
  | inr i =>
      exact mobiusCenteredTriple_card_three n hn
        (secondStageFourthRimCenter n hn i)
        (secondStageFourthRightTriangle n hn i)
        (secondStageFourthRightTriangle_centered n hn i)

/-- The tagged free edge is contained in its triangle. -/
theorem fourthSpokeEdge_subset
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) :
    fourthSpokeEdge n hn k ⊆ fourthSpokeTriangle n hn k := by
  cases k with
  | inl i => exact secondStageFourthLeftEdgeAdjusted_subset n hn i
  | inr i => exact secondStageFourthRightEdgeAdjusted_subset n hn i

/-- Every tagged triangle belongs to the two-family classification. -/
theorem fourthSpokeTriangle_mem
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) :
    fourthSpokeTriangle n hn k ∈
      secondStageFourthSpokeTriangles n hn := by
  classical
  cases k with
  | inl i =>
      apply (mem_secondStageFourthSpokeTriangles_iff n hn _).2
      exact Or.inl ⟨i, rfl⟩
  | inr i =>
      apply (mem_secondStageFourthSpokeTriangles_iff n hn _).2
      exact Or.inr ⟨i, rfl⟩

/-- Every tagged pair is free in the post-rim complex. -/
theorem fourthSpokePair_base
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) :
    IsElementaryCollapsePair n
      (secondStageFourthRimAfter n hn Finset.univ)
      (fourthSpokeEdge n hn k)
      (fourthSpokeTriangle n hn k) := by
  cases k with
  | inl i => exact fourthSpoke_left_final_pair n hn i
  | inr i => exact fourthSpoke_right_final_pair n hn i

/-- A tagged edge occurs only in its tagged triangle
    among the complete remaining triangle family. -/
theorem fourthSpokeEdge_unique
    (n : ℕ) (hn : n ≥ 4)
    (k : fourthSpokeIndex n) :
    ∀ u ∈ secondStageFourthSpokeTriangles n hn,
      fourthSpokeEdge n hn k ⊆ u →
      u = fourthSpokeTriangle n hn k := by
  cases k with
  | inl i => exact fourthSpoke_leftEdge_unique n hn i
  | inr i => exact fourthSpoke_rightEdge_unique n hn i

/-- Different tags select different triangles. -/
theorem fourthSpokeTriangle_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective (fourthSpokeTriangle n hn) := by
  classical
  intro k l hkl
  cases k with
  | inl i =>
      cases l with
      | inl j =>
          change secondStageFourthLeftTriangle n hn i =
            secondStageFourthLeftTriangle n hn j at hkl
          have hij : i = j :=
            secondStageFourthLeftTriangle_injective n hn hkl
          cases hij
          rfl
      | inr j =>
          change secondStageFourthLeftTriangle n hn i =
            secondStageFourthRightTriangle n hn j at hkl
          exfalso
          have hL : secondStageFourthLeftTriangle n hn i ∈
              Finset.univ.image (secondStageFourthLeftTriangle n hn) :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          have hR : secondStageFourthLeftTriangle n hn i ∈
              Finset.univ.image (secondStageFourthRightTriangle n hn) := by
            rw [hkl]
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          exact (Finset.disjoint_left.mp
            (secondStageFourthLeftRightTriangles_disjoint n hn)) hL hR
  | inr i =>
      cases l with
      | inl j =>
          change secondStageFourthRightTriangle n hn i =
            secondStageFourthLeftTriangle n hn j at hkl
          exfalso
          have hR : secondStageFourthRightTriangle n hn i ∈
              Finset.univ.image (secondStageFourthRightTriangle n hn) :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          have hL : secondStageFourthRightTriangle n hn i ∈
              Finset.univ.image (secondStageFourthLeftTriangle n hn) := by
            rw [hkl]
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          exact (Finset.disjoint_left.mp
            (secondStageFourthLeftRightTriangles_disjoint n hn)) hL hR
      | inr j =>
          change secondStageFourthRightTriangle n hn i =
            secondStageFourthRightTriangle n hn j at hkl
          have hij : i = j :=
            secondStageFourthRightTriangle_injective n hn hkl
          cases hij
          rfl

/-- Different tags also select different free edges.
    This follows from uniqueness of the containing triangle. -/
theorem fourthSpokeEdge_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective (fourthSpokeEdge n hn) := by
  intro k l hkl
  have hsub : fourthSpokeEdge n hn k ⊆
      fourthSpokeTriangle n hn l := by
    rw [hkl]
    exact fourthSpokeEdge_subset n hn l
  have htri : fourthSpokeTriangle n hn l =
      fourthSpokeTriangle n hn k :=
    fourthSpokeEdge_unique n hn k
      (fourthSpokeTriangle n hn l)
      (fourthSpokeTriangle_mem n hn l) hsub
  exact fourthSpokeTriangle_injective n hn htri.symm

/-- The two faces deleted by each selected tagged pair. -/
noncomputable def fourthSpokeRemoved
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n)) :
    Finset (Finset (Vertex n)) :=
  S.biUnion (fun k =>
    {fourthSpokeEdge n hn k, fourthSpokeTriangle n hn k})

/-- Membership in the deleted-face family. -/
theorem mem_fourthSpokeRemoved_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (u : Finset (Vertex n)) :
    u ∈ fourthSpokeRemoved n hn S ↔
      ∃ k ∈ S,
        u = fourthSpokeEdge n hn k ∨
        u = fourthSpokeTriangle n hn k := by
  classical
  unfold fourthSpokeRemoved
  rw [Finset.mem_biUnion]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Nothing is deleted for the empty set of tags. -/
theorem fourthSpokeRemoved_empty
    (n : ℕ) (hn : n ≥ 4) :
    fourthSpokeRemoved n hn ∅ = ∅ := by
  classical
  simp [fourthSpokeRemoved]

/-- Adding a tag adds exactly its two faces. -/
theorem fourthSpokeRemoved_insert
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n) :
    fourthSpokeRemoved n hn (insert k S) =
      ({fourthSpokeEdge n hn k, fourthSpokeTriangle n hn k} :
          Finset (Finset (Vertex n))) ∪
      fourthSpokeRemoved n hn S := by
  classical
  simp [fourthSpokeRemoved]

/-- Deleted faces are upward closed within the post-rim complex. -/
theorem fourthSpokeRemoved_upward
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (s t : Finset (Vertex n))
    (hs : s ∈ fourthSpokeRemoved n hn S)
    (hst : s ⊆ t)
    (ht : (secondStageFourthRimAfter n hn Finset.univ).IsFace
      (t : Set (Vertex n))) :
    t ∈ fourthSpokeRemoved n hn S := by
  classical
  obtain ⟨k, hk, hcase⟩ :=
    (mem_fourthSpokeRemoved_iff n hn S s).mp hs
  have hsub : fourthSpokeEdge n hn k ⊆ s := by
    rcases hcase with he | htri
    · rw [he]
    · rw [htri]
      exact fourthSpokeEdge_subset n hn k
  have hset : (fourthSpokeEdge n hn k : Set (Vertex n)) ⊆
      (t : Set (Vertex n)) := by
    intro x hx
    exact hst (hsub hx)
  obtain ⟨_, _, _, _, _, hunique⟩ := fourthSpokePair_base n hn k
  rcases hunique (t : Set (Vertex n)) ht hset with he | htri
  · exact (mem_fourthSpokeRemoved_iff n hn S t).2
      ⟨k, hk, Or.inl (Finset.coe_inj.mp he)⟩
  · exact (mem_fourthSpokeRemoved_iff n hn S t).2
      ⟨k, hk, Or.inr (Finset.coe_inj.mp htri)⟩

/-- No chosen pair deletes the empty face. -/
theorem fourthSpokeRemoved_empty_not_mem
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n)) :
    (∅ : Finset (Vertex n)) ∉ fourthSpokeRemoved n hn S := by
  intro h
  obtain ⟨k, _, hcase⟩ :=
    (mem_fourthSpokeRemoved_iff n hn S ∅).mp h
  rcases hcase with he | htri
  · have hc := fourthSpokeEdge_card_two n hn k
    rw [← he] at hc
    simp at hc
  · have hc := fourthSpokeTriangle_card_three n hn k
    rw [← htri] at hc
    simp at hc

/-- Face predicate after deleting arbitrary tagged spoke pairs. -/
def fourthSpokeSurvives
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (u : Finset (Vertex n)) : Prop :=
  (secondStageFourthRimAfter n hn Finset.univ).IsFace
    (u : Set (Vertex n)) ∧
  u ∉ fourthSpokeRemoved n hn S

/-- The surviving face family is downward closed. -/
theorem fourthSpokeSurvives_downward
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (t u : Finset (Vertex n))
    (hu : fourthSpokeSurvives n hn S u)
    (htu : t ⊆ u) :
    fourthSpokeSurvives n hn S t := by
  change
    (secondStageFourthRimAfter n hn Finset.univ).IsFace
        (u : Set (Vertex n)) ∧
    u ∉ fourthSpokeRemoved n hn S at hu
  obtain ⟨huFace, huNotRemoved⟩ := hu
  change
    (secondStageFourthRimAfter n hn Finset.univ).IsFace
        (t : Set (Vertex n)) ∧
    t ∉ fourthSpokeRemoved n hn S
  constructor
  · exact (secondStageFourthRimAfter n hn Finset.univ).downward_closed
      (u : Set (Vertex n)) (t : Set (Vertex n))
      (by intro x hx; exact htu hx) huFace
  · intro htRemoved
    exact huNotRemoved (fourthSpokeRemoved_upward
      n hn S t u htRemoved htu huFace)

/-- The empty face always survives. -/
theorem fourthSpokeSurvives_empty
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n)) :
    fourthSpokeSurvives n hn S ∅ := by
  classical
  unfold fourthSpokeSurvives
  constructor
  · simpa using (secondStageFourthRimAfter n hn Finset.univ).empty_face
  · exact fourthSpokeRemoved_empty_not_mem n hn S

/-- The actual intermediate complex after any tagged removals. -/
noncomputable def fourthSpokeAfter
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n)) : CutComplex n := by
  classical
  refine {
    IsFace := fun s => fourthSpokeSurvives n hn S
      (Finset.univ.filter (fun x : Vertex n => x ∈ s))
    empty_face := ?_
    downward_closed := ?_
  }
  · simpa using fourthSpokeSurvives_empty n hn S
  · intro s t hts hs
    have hsubset :
        (Finset.univ.filter (fun x : Vertex n => x ∈ t)) ⊆
        (Finset.univ.filter (fun x : Vertex n => x ∈ s)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        at hx ⊢
      exact hts hx
    exact fourthSpokeSurvives_downward n hn S
      (Finset.univ.filter (fun x : Vertex n => x ∈ t))
      (Finset.univ.filter (fun x : Vertex n => x ∈ s))
      hs hsubset

/-- Exact face test for the intermediate complex. -/
theorem fourthSpokeAfter_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (u : Finset (Vertex n)) :
    (fourthSpokeAfter n hn S).IsFace (u : Set (Vertex n)) ↔
      (secondStageFourthRimAfter n hn Finset.univ).IsFace
        (u : Set (Vertex n)) ∧
      u ∉ fourthSpokeRemoved n hn S := by
  classical
  simp [fourthSpokeAfter, fourthSpokeSurvives]
/-- An unselected edge is never removed by another tagged pair. -/
theorem fourthSpokeEdge_not_removed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (hk : k ∉ S) :
    fourthSpokeEdge n hn k ∉ fourthSpokeRemoved n hn S := by
  intro h
  obtain ⟨l, hl, heq⟩ :=
    (mem_fourthSpokeRemoved_iff n hn S
      (fourthSpokeEdge n hn k)).mp h
  rcases heq with hedge | htriangle
  · have hkl : k = l := fourthSpokeEdge_injective n hn hedge
    exact hk (hkl ▸ hl)
  · have hc := congrArg Finset.card htriangle
    rw [fourthSpokeEdge_card_two n hn k,
      fourthSpokeTriangle_card_three n hn l] at hc
    omega

/-- An unselected triangle is never removed by another tagged pair. -/
theorem fourthSpokeTriangle_not_removed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (hk : k ∉ S) :
    fourthSpokeTriangle n hn k ∉ fourthSpokeRemoved n hn S := by
  intro h
  obtain ⟨l, hl, heq⟩ :=
    (mem_fourthSpokeRemoved_iff n hn S
      (fourthSpokeTriangle n hn k)).mp h
  rcases heq with hedge | htriangle
  · have hc := congrArg Finset.card hedge
    rw [fourthSpokeTriangle_card_three n hn k,
      fourthSpokeEdge_card_two n hn l] at hc
    omega
  · have hkl : k = l := fourthSpokeTriangle_injective n hn htriangle
    exact hk (hkl ▸ hl)

/-- An unselected edge survives in the intermediate complex. -/
theorem fourthSpokeEdge_isFace_after
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (hk : k ∉ S) :
    (fourthSpokeAfter n hn S).IsFace
      (fourthSpokeEdge n hn k : Set (Vertex n)) := by
  apply (fourthSpokeAfter_isFace_iff
    n hn S (fourthSpokeEdge n hn k)).2
  exact ⟨
    (fourthSpokePair_base n hn k).1,
    fourthSpokeEdge_not_removed n hn S k hk⟩

/-- An unselected triangle survives in the intermediate complex. -/
theorem fourthSpokeTriangle_isFace_after
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (hk : k ∉ S) :
    (fourthSpokeAfter n hn S).IsFace
      (fourthSpokeTriangle n hn k : Set (Vertex n)) := by
  apply (fourthSpokeAfter_isFace_iff
    n hn S (fourthSpokeTriangle n hn k)).2
  exact ⟨
    (fourthSpokePair_base n hn k).2.1,
    fourthSpokeTriangle_not_removed n hn S k hk⟩

/-- Every unselected pair remains free after an arbitrary set
    of preceding tagged spoke collapses. -/
theorem fourthSpokePair_after
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (hk : k ∉ S) :
    IsElementaryCollapsePair n
      (fourthSpokeAfter n hn S)
      (fourthSpokeEdge n hn k)
      (fourthSpokeTriangle n hn k) := by
  classical
  have hsub :
      ∀ s : Set (Vertex n),
        (fourthSpokeAfter n hn S).IsFace s →
        (secondStageFourthRimAfter n hn Finset.univ).IsFace s := by
    intro s hs
    let u : Finset (Vertex n) :=
      Finset.univ.filter (fun x : Vertex n => x ∈ s)
    have hu : (u : Set (Vertex n)) = s := by
      ext x
      simp [u]
    have hf : (fourthSpokeAfter n hn S).IsFace
        (u : Set (Vertex n)) := by
      rw [hu]
      exact hs
    have hb := ((fourthSpokeAfter_isFace_iff n hn S u).mp hf).1
    rw [hu] at hb
    exact hb
  exact elementaryCollapsePair_of_face_inclusion
    n
    (secondStageFourthRimAfter n hn Finset.univ)
    (fourthSpokeAfter n hn S)
    (fourthSpokeEdge n hn k)
    (fourthSpokeTriangle n hn k)
    (fourthSpokePair_base n hn k)
    hsub
    (fourthSpokeEdge_isFace_after n hn S k hk)
    (fourthSpokeTriangle_isFace_after n hn S k hk)

/-- Extensionality for the finite-face representation of a complex. -/
private theorem fourthSpoke_complex_ext
    {n : ℕ} (K L : CutComplex n)
    (h : ∀ s : Set (Vertex n), K.IsFace s ↔ L.IsFace s) :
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

/-- Before any spoke removals we have the post-rim complex. -/
theorem fourthSpokeAfter_empty_eq
    (n : ℕ) (hn : n ≥ 4) :
    fourthSpokeAfter n hn ∅ =
      secondStageFourthRimAfter n hn Finset.univ := by
  classical
  apply fourthSpoke_complex_ext
  intro s
  let u : Finset (Vertex n) :=
    Finset.univ.filter (fun x : Vertex n => x ∈ s)
  have hu : (u : Set (Vertex n)) = s := by
    ext x
    simp [u]
  rw [← hu]
  simpa [fourthSpokeRemoved_empty n hn] using
    (fourthSpokeAfter_isFace_iff n hn ∅ u)

/-- Adding a tag removes exactly the edge and triangle of that tag. -/
theorem fourthSpokeAfter_insert_isFace_iff
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (u : Finset (Vertex n)) :
    (fourthSpokeAfter n hn (insert k S)).IsFace
      (u : Set (Vertex n)) ↔
    (fourthSpokeAfter n hn S).IsFace
      (u : Set (Vertex n)) ∧
    u ≠ fourthSpokeEdge n hn k ∧
    u ≠ fourthSpokeTriangle n hn k := by
  classical
  rw [fourthSpokeAfter_isFace_iff n hn (insert k S) u]
  rw [fourthSpokeAfter_isFace_iff n hn S u]
  rw [fourthSpokeRemoved_insert]
  simp only [Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, not_or]
  tauto

/-- Adding an unused tag is definitionally the next elementary collapse. -/
theorem fourthSpokeAfter_insert_eq_collapsed
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (hk : k ∉ S) :
    fourthSpokeAfter n hn (insert k S) =
      collapsedComplex n
        (fourthSpokeAfter n hn S)
        (fourthSpokeEdge n hn k)
        (fourthSpokeTriangle n hn k)
        (fourthSpokePair_after n hn S k hk) := by
  classical
  apply fourthSpoke_complex_ext
  intro s
  let u : Finset (Vertex n) :=
    Finset.univ.filter (fun x : Vertex n => x ∈ s)
  have hu : (u : Set (Vertex n)) = s := by
    ext x
    simp [u]
  have hstep := fourthSpokeAfter_insert_isFace_iff n hn S k u
  have hcollapsed :
      (collapsedComplex n
        (fourthSpokeAfter n hn S)
        (fourthSpokeEdge n hn k)
        (fourthSpokeTriangle n hn k)
        (fourthSpokePair_after n hn S k hk)).IsFace
          (u : Set (Vertex n)) ↔
      (fourthSpokeAfter n hn S).IsFace
          (u : Set (Vertex n)) ∧
      u ≠ fourthSpokeEdge n hn k ∧
      u ≠ fourthSpokeTriangle n hn k := by
    change
      ((fourthSpokeAfter n hn S).IsFace
        (u : Set (Vertex n)) ∧
        (u : Set (Vertex n)) ≠
          (fourthSpokeEdge n hn k : Set (Vertex n)) ∧
        (u : Set (Vertex n)) ≠
          (fourthSpokeTriangle n hn k : Set (Vertex n))) ↔ _
    simp only [ne_eq, Finset.coe_inj]
  rw [← hu]
  exact hstep.trans hcollapsed.symm

/-- Each new unused index gives one elementary collapse. -/
theorem fourthSpoke_one_step
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n))
    (k : fourthSpokeIndex n)
    (hk : k ∉ S) :
    OneStepCollapse n
      (fourthSpokeAfter n hn S)
      (fourthSpokeAfter n hn (insert k S)) := by
  classical
  refine ⟨fourthSpokeEdge n hn k,
    fourthSpokeTriangle n hn k,
    fourthSpokePair_after n hn S k hk, ?_⟩
  exact (fourthSpokeAfter_insert_eq_collapsed n hn S k hk).symm

/-- Every subset of the 2n spoke pairs can be removed in a chain. -/
theorem fourthSpoke_chain_to
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (fourthSpokeIndex n)) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStageFourthRimAfter n hn Finset.univ)
      (fourthSpokeAfter n hn S) := by
  classical
  have hchain :
      ∀ T : Finset (fourthSpokeIndex n),
        Relation.ReflTransGen (OneStepCollapse n)
          (secondStageFourthRimAfter n hn Finset.univ)
          (fourthSpokeAfter n hn T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        rw [fourthSpokeAfter_empty_eq n hn]
    | @insert k T hnot ih =>
        exact Relation.ReflTransGen.tail ih
          (fourthSpoke_one_step n hn T k hnot)
  exact hchain S

/-- The entire left and right spoke family can be collapsed. -/
theorem fourthSpoke_full_chain
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStageFourthRimAfter n hn Finset.univ)
      (fourthSpokeAfter n hn Finset.univ) := by
  exact fourthSpoke_chain_to n hn Finset.univ

/-- There are exactly 2n tagged spoke collapse pairs. -/
theorem fourthSpokeIndex_univ_card
    (n : ℕ) :
    (Finset.univ : Finset (fourthSpokeIndex n)).card = 2 * n := by
  simp [fourthSpokeIndex]
  omega

/-- The third-cycle complex collapses through both fourth-stage families. -/
theorem fourthSpoke_chain_from_third
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStageThirdCycleFinal n hn)
      (fourthSpokeAfter n hn Finset.univ) := by
  exact Relation.ReflTransGen.trans
    (secondStageFourthRim_full_chain n hn)
    (fourthSpoke_full_chain n hn)

/-- No triangle remains after the complete spoke collapse chain. -/
theorem fourthSpokeAfter_full_no_triangles
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hc : u.card = 3) :
    ¬ (fourthSpokeAfter n hn Finset.univ).IsFace
      (u : Set (Vertex n)) := by
  intro hf
  obtain ⟨hbase, hnot⟩ :=
    (fourthSpokeAfter_isFace_iff n hn Finset.univ u).mp hf
  have hrem : u ∈ secondStageFourthRimRemainingTriangles n hn :=
    (mem_secondStageFourthRimRemainingTriangles_iff n hn u).2
      ⟨hc, hbase⟩
  have hspoke : u ∈ secondStageFourthSpokeTriangles n hn := by
    rw [secondStageFourthSpokeTriangles_eq_remaining n hn]
    exact hrem
  rcases (mem_secondStageFourthSpokeTriangles_iff n hn u).mp hspoke with
    ⟨i, hi⟩ | ⟨i, hi⟩
  · have hremoved : u ∈ fourthSpokeRemoved n hn Finset.univ :=
      (mem_fourthSpokeRemoved_iff n hn Finset.univ u).2
        ⟨Sum.inl i, Finset.mem_univ _, Or.inr hi⟩
    exact hnot hremoved
  · have hremoved : u ∈ fourthSpokeRemoved n hn Finset.univ :=
      (mem_fourthSpokeRemoved_iff n hn Finset.univ u).2
        ⟨Sum.inr i, Finset.mem_univ _, Or.inr hi⟩
    exact hnot hremoved

/-- Every face of the final complex has at most two vertices. -/
theorem fourthSpokeAfter_full_card_le_two
    (n : ℕ) (hn : n ≥ 4)
    (u : Finset (Vertex n))
    (hu : (fourthSpokeAfter n hn Finset.univ).IsFace
      (u : Set (Vertex n))) :
    u.card ≤ 2 := by
  have hbase :
      (secondStageFourthRimAfter n hn Finset.univ).IsFace
        (u : Set (Vertex n)) :=
    ((fourthSpokeAfter_isFace_iff n hn Finset.univ u).mp hu).1
  have hthird :
      (secondStageThirdCycleFinal n hn).IsFace
        (u : Set (Vertex n)) :=
    ((secondStageFourthRimAfter_isFace_iff n hn Finset.univ u).mp hbase).1
  have hpath :
      (secondStagePathChain n hn n).IsFace
        (u : Set (Vertex n)) :=
    ((secondStageThirdCycleFinal_isFace_iff n hn u).mp hthird).1
  have hbound : u.card ≤ 3 :=
    secondStagePathChain_card_le_three n hn u hpath
  by_contra hle
  have hc : u.card = 3 := by omega
  exact fourthSpokeAfter_full_no_triangles n hn u hc hu

/-- The complete fourth-stage reduction: a finite collapse chain
    to a complex whose faces have at most two vertices. -/
theorem fourthStage_complete
    (n : ℕ) (hn : n ≥ 4) :
    Relation.ReflTransGen (OneStepCollapse n)
      (secondStageThirdCycleFinal n hn)
      (fourthSpokeAfter n hn Finset.univ) ∧
    (∀ u : Finset (Vertex n),
      (fourthSpokeAfter n hn Finset.univ).IsFace
        (u : Set (Vertex n)) →
      u.card ≤ 2) := by
  constructor
  · exact fourthSpoke_chain_from_third n hn
  · intro u hu
    exact fourthSpokeAfter_full_card_le_two n hn u hu

#check fourthStage_complete
#print axioms fourthStage_complete

#check fourthSpokePair_after
#check fourthSpokeAfter_empty_eq
#check fourthSpoke_one_step
#check fourthSpoke_chain_to
#check fourthSpoke_full_chain
#check fourthSpokeIndex_univ_card
#check fourthSpoke_chain_from_third
#check fourthSpokeAfter_full_no_triangles
#check fourthSpokeAfter_full_card_le_two
#print axioms fourthSpoke_full_chain
#print axioms fourthSpokeAfter_full_card_le_two
#check fourthSpokePair_after
#check fourthSpokeAfter_empty_eq
#check fourthSpoke_one_step
#check fourthSpoke_chain_to
#check fourthSpoke_full_chain
#check fourthSpokeIndex_univ_card
#check fourthSpoke_chain_from_third
#check fourthSpokeAfter_full_no_triangles
#check fourthSpokeAfter_full_card_le_two
#print axioms fourthSpoke_full_chain
#print axioms fourthSpokeAfter_full_card_le_two

#check fourthSpokeIndex
#check fourthSpokePair_base
#check fourthSpokeEdge_unique
#check fourthSpokeTriangle_injective
#check fourthSpokeEdge_injective
#check mem_fourthSpokeRemoved_iff
#check fourthSpokeRemoved_upward
#check fourthSpokeAfter
#check fourthSpokeAfter_isFace_iff
#print axioms fourthSpokePair_base
#print axioms fourthSpokeEdge_injective
#print axioms fourthSpokeAfter_isFace_iff

#check fourthSpoke_leftEdge_left_forces_index
#check fourthSpoke_leftEdge_not_subset_right
#check fourthSpoke_rightEdge_right_forces_index
#check fourthSpoke_rightEdge_not_subset_left
#check fourthSpoke_leftEdge_unique
#check fourthSpoke_rightEdge_unique
#check fourthSpoke_left_final_pair
#check fourthSpoke_right_final_pair

#print axioms fourthSpoke_left_final_pair
#print axioms fourthSpoke_right_final_pair

#check secondStageFourth_spoke_unique_of_cases
#print axioms secondStageFourth_spoke_unique_of_cases

#check secondStageFourthLeftEdgeAdjusted_card_two
#check secondStageFourthRightEdgeAdjusted_card_two
#check secondStageFourth_free_of_unique_spoke

#print axioms secondStageFourthLeftEdgeAdjusted_card_two
#print axioms secondStageFourthRightEdgeAdjusted_card_two
#print axioms secondStageFourth_free_of_unique_spoke

#check secondStageFourthLeftEdgeAdjusted
#check secondStageFourthLeftEdgeAdjusted_subset
#check secondStageFourthLeftEdgeAdjusted_isFace
#check secondStageFourthRightEdgeAdjusted_isFace

#print axioms secondStageFourthLeftEdgeAdjusted_isFace
#print axioms secondStageFourthRightEdgeAdjusted_isFace

#check secondStageFourthLeftRightTriangle_ne
#check secondStageFourthLeftRightTriangles_disjoint
#check secondStageFourthSpokeTriangles_card
#check secondStageFourthSpokeTriangles_eq_remaining

#print axioms secondStageFourthLeftRightTriangles_disjoint
#print axioms secondStageFourthSpokeTriangles_eq_remaining

#check secondStageFourthSpokeTriangles_subset_remaining
#check secondStageFourthLeftTriangle_isFace_afterRim
#check secondStageFourthRightTriangle_isFace_afterRim
#check secondStageFourthLeftTriangle_injective
#check secondStageFourthRightTriangle_injective
#check secondStageFourthLeftTriangles_card
#check secondStageFourthRightTriangles_card

#print axioms secondStageFourthSpokeTriangles_subset_remaining
#print axioms secondStageFourthLeftTriangle_injective
#print axioms secondStageFourthRightTriangle_injective

#check secondStageFourthSpoke_not_mem_rim
#check secondStageFourthSpokeTriangles_disjoint_rim

#print axioms secondStageFourthSpoke_not_mem_rim
#print axioms secondStageFourthSpokeTriangles_disjoint_rim

#check secondStageFourthLeftTriangle_mem_thirdFinal
#check secondStageFourthRightTriangle_mem_thirdFinal
#check secondStageFourthSpokeTriangles_subset_thirdFinal

#print axioms secondStageFourthSpokeTriangles_subset_thirdFinal

#check secondStageFourthRimRight_val
#check secondStageFourthRightTriangle_centered
#check secondStageFourthRightTriangle_isFace_final
#print axioms secondStageFourthRightTriangle_centered
#print axioms secondStageFourthRightTriangle_isFace_final
#check secondStageFourthUnusedCentered_isFace
#check secondStageFourthRimLeft_val
#check secondStageFourthLeftTriangle_centered
#check secondStageFourthLeftTriangle_isFace_final
#print axioms secondStageFourthUnusedCentered_isFace
#print axioms secondStageFourthLeftTriangle_isFace_final
#check secondStageFourthSpokeTriangles
#check mem_secondStageFourthSpokeTriangles_iff
#print axioms mem_secondStageFourthSpokeTriangles_iff
#check secondStageFourthRightEdgeAdjusted
#check secondStageFourthRightEdgeAdjusted_zero
#check secondStageFourthRightEdgeAdjusted_subset
#print axioms secondStageFourthRightEdgeAdjusted_subset
#check secondStageFourthSpokeVertex_val
#check secondStageFourthSpoke_adjacent
#check secondStageFourthSpoke_ne_center
#check secondStageFourthLeftRightEdge_collision
#print axioms secondStageFourthSpoke_adjacent
#print axioms secondStageFourthLeftRightEdge_collision
#check secondStageFourthSpokeVertex
#check secondStageFourthLeftTriangle
#check secondStageFourthRightTriangle
#check secondStageFourthLeftEdge
#check secondStageFourthRightEdge
#check secondStageFourthLeftEdge_subset
#check secondStageFourthRightEdge_subset
#check secondStageFourthRimRemoved_card_three_iff
#check secondStageFourthRimRemainingTriangles
#check mem_secondStageFourthRimRemainingTriangles_iff
#check secondStageFourthRimRemainingTriangles_card
#print axioms mem_secondStageFourthRimRemainingTriangles_iff
#print axioms secondStageFourthRimRemainingTriangles_card
#check secondStageFourthRimAfter_empty_eq
#check secondStageFourthRimAfter_insert_isFace_iff
#check secondStageFourthRimAfter_insert_eq_collapsed
#check secondStageFourthRim_one_step
#check secondStageFourthRim_chain_to
#check secondStageFourthRim_full_chain
#print axioms secondStageFourthRim_chain_to
#print axioms secondStageFourthRim_full_chain
#check secondStageFourthRimEdge_not_removed
#check secondStageFourthRimTriangle_not_removed
#check secondStageFourthRimEdge_isFace_after
#check secondStageFourthRimTriangle_isFace_after
#check secondStageFourthRimPair_after
#print axioms secondStageFourthRimPair_after
#check secondStageFourthRimRemoved_upward
#check secondStageFourthRimSurvives
#check secondStageFourthRimSurvives_downward
#check secondStageFourthRimRemoved_empty_not_mem
#check secondStageFourthRimSurvives_empty
#check secondStageFourthRimAfter
#check secondStageFourthRimAfter_isFace_iff
#print axioms secondStageFourthRimRemoved_upward
#print axioms secondStageFourthRimAfter_isFace_iff
#check secondStageFourthRimEdge_injective
#check secondStageFourthRimTriangles_card
#check secondStageFourthRimEdges_card
#check secondStageFourthRimRemoved
#check mem_secondStageFourthRimRemoved_iff
#check secondStageFourthRimRemoved_empty
#check secondStageFourthRimRemoved_insert
#print axioms secondStageFourthRimEdge_injective
#print axioms secondStageFourthRimEdges_card
#print axioms secondStageFourthRimRemoved_insert
#check secondStageFourthRimCenter_val
#check secondStageFourthRimCenter_injective
#check secondStageFourthRimTriangle_card_three
#check secondStageFourthRimTriangle_injective
#check secondStageFourthRimPairs_compatible
#print axioms secondStageFourthRimTriangle_injective
#print axioms secondStageFourthRimPairs_compatible
#check secondStageFourthRimEdge_unique_triangle_base
#check secondStageFourthRimEdge_base_pair
#check secondStageFourthRimEdge_final_pair
#print axioms secondStageFourthRimEdge_base_pair
#print axioms secondStageFourthRimEdge_final_pair
#check secondStageFourthRimEdge_common_neighbor
#print axioms secondStageFourthRimEdge_common_neighbor
#check secondStageFourthRimEdge_card_two
#check secondStageFourthRimEdge_nonadjacent
#check secondStageFourthRimEdge_mem_final
#check secondStageFourthRimEdges_subset_final
#print axioms secondStageFourthRimEdge_nonadjacent
#print axioms secondStageFourthRimEdges_subset_final
#check secondStageFourthRimTriangles_subset_final
#check secondStageFourthRimEdge_isFace_final
#check secondStageFourthRimTriangle_isFace_base
#print axioms secondStageFourthRimTriangles_subset_final
#print axioms secondStageFourthRimEdge_isFace_final
#check secondStageFourthRimTriangle_centered
#check secondStageFourthRimTriangle_isFace
#check secondStageFourthRimTriangle_mem_final
#print axioms secondStageFourthRimTriangle_centered
#print axioms secondStageFourthRimTriangle_mem_final
#check secondStageFourthRimEdge_subset
#check secondStageFourthRimCenter_unused
#check secondStageFourthRimTriangle_not_selected_of_centered
#check secondStageFourthRimTriangle_isFace_of_centered
#print axioms secondStageFourthRimCenter_unused
#print axioms secondStageFourthRimTriangle_isFace_of_centered

end MobiusTopology
