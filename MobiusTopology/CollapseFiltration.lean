import MobiusTopology.CanonicalSquarePairs
/-!
# Stage Filtration of the Mobius Dual Complex

Definitions of surviving faces and stage complexes.
Proof bodies extracted verbatim from SequentialCollapses.lean.
-/

namespace MobiusTopology

/-- A face survives the first k removals. -/
def IsFaceAfterStage
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ)
    (s : Set (Vertex n)) : Prop :=
  IsDualFace n s ∧
  ∀ i : Fin n, i.val < k →
    s ≠ ((triangleAt n hn i) : Set (Vertex n)) ∧
    s ≠ ((squareAt n hn i) : Set (Vertex n))

/-- Before any removals, the remaining faces
    are exactly those of the original D_n. -/
theorem stage_zero_iff
    (n : ℕ) (hn : n ≥ 4)
    (s : Set (Vertex n)) :
    IsFaceAfterStage n hn 0 s ↔
    IsDualFace n s := by
  simp [IsFaceAfterStage]

/-- Later stages contain no new faces:
    if k ≤ l, every face surviving stage l
    also survives stage k. -/
theorem stage_antitone
    (n : ℕ) (hn : n ≥ 4)
    (k l : ℕ) (hkl : k ≤ l)
    (s : Set (Vertex n)) :
    IsFaceAfterStage n hn l s →
    IsFaceAfterStage n hn k s := by
  intro hs
  rcases hs with ⟨hdual, havoid⟩
  constructor
  · exact hdual
  · intro i hik
    exact havoid i (lt_of_lt_of_le hik hkl)

/-- Stage k+1 consists exactly of the faces
    surviving stage k, except for the next
    triangle-square pair. -/
theorem stage_succ_iff
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) (hk : k < n)
    (s : Set (Vertex n)) :
    IsFaceAfterStage n hn (k + 1) s ↔
      IsFaceAfterStage n hn k s ∧
      s ≠
        ((triangleAt n hn ⟨k, hk⟩) :
          Set (Vertex n)) ∧
      s ≠
        ((squareAt n hn ⟨k, hk⟩) :
          Set (Vertex n)) := by
  constructor
  · intro hs
    have hprev :
        IsFaceAfterStage n hn k s :=
      stage_antitone n hn k (k + 1)
        (Nat.le_succ k) s hs
    have hnext :=
      hs.2 (⟨k, hk⟩ : Fin n) (Nat.lt_succ_self k)
    exact ⟨hprev, hnext.1, hnext.2⟩
  · rintro ⟨hprev, htri, hsq⟩
    constructor
    · exact hprev.1
    · intro i hik
      by_cases hlt : i.val < k
      · exact hprev.2 i hlt
      · have hval : i.val = k := by
          omega
        have hi :
            i = (⟨k, hk⟩ : Fin n) := by
          apply Fin.ext
          exact hval
        rw [hi]
        exact ⟨htri, hsq⟩

/-- Every stage is downward closed under
    taking subsets of its surviving faces. -/
theorem stage_downward_closed
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ)
    (s t : Set (Vertex n))
    (hs : IsFaceAfterStage n hn k s)
    (hts : t ⊆ s) :
    IsFaceAfterStage n hn k t := by
  rcases hs with ⟨hdual, havoid⟩
  constructor
  · apply (dualFace_iff_no_disconnected_triple n t).mpr
    intro a b c hdisc hmem
    exact
      ((dualFace_iff_no_disconnected_triple n s).mp
        hdual a b c hdisc)
        ⟨hts hmem.1,
         hts hmem.2.1,
         hts hmem.2.2⟩
  · intro i hik
    have htri_sq :
        ((triangleAt n hn i) : Set (Vertex n)) ⊆
        ((squareAt n hn i) : Set (Vertex n)) := by
      intro v hv
      exact (triangleAt_subset_squareAt n hn i) hv
    constructor
    · intro htri
      have hsub :
          ((triangleAt n hn i) : Set (Vertex n)) ⊆ s := by
        intro v hv
        apply hts
        rw [htri]
        exact hv
      rcases triangleAt_unique_coface
          n hn i s hdual hsub with h₁ | h₂
      · exact (havoid i hik).1 h₁
      · exact (havoid i hik).2 h₂
    · intro hsq
      have hsqsub :
          ((squareAt n hn i) : Set (Vertex n)) ⊆ s := by
        intro v hv
        apply hts
        rw [hsq]
        exact hv
      have hsub :
          ((triangleAt n hn i) : Set (Vertex n)) ⊆ s :=
        htri_sq.trans hsqsub
      rcases triangleAt_unique_coface
          n hn i s hdual hsub with h₁ | h₂
      · exact (havoid i hik).1 h₁
      · exact (havoid i hik).2 h₂

/-- The empty face survives every stage. -/
theorem stage_empty_face
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) :
    IsFaceAfterStage n hn k
      (∅ : Set (Vertex n)) := by
  constructor
  · exact (mobiusDualComplex n).empty_face
  · intro i hik
    constructor
    · intro heq
      have hv :
          squareIndexVertex n hn i.val ∈
            (∅ : Set (Vertex n)) := by
        rw [heq]
        simp [triangleAt]
      simp at hv
    · intro heq
      have hv :
          squareIndexVertex n hn i.val ∈
            (∅ : Set (Vertex n)) := by
        rw [heq]
        simp [squareAt]
      simp at hv

/-- The simplicial complex remaining after
    the first k canonical collapse pairs. -/
def stageComplex
    (n : ℕ) (hn : n ≥ 4)
    (k : ℕ) : CutComplex n where

  IsFace := IsFaceAfterStage n hn k

  empty_face := stage_empty_face n hn k

  downward_closed := by
    intro s t hsub hface
    exact stage_downward_closed
      n hn k s t hface hsub

end MobiusTopology
