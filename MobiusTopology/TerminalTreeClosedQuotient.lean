import MobiusTopology.TerminalBouquetCompactHomeomorph
import Mathlib.Topology.Maps.Basic

/-!
# Stage 6: closed spanning-tree carrier and closed collapse projection

This module gives nontrivial, unconditional results about the actual
barycentric geometry.  It proves that the support-face locus of ANY
finite-vertex simplicial complex is closed, and applies this result
specifically to the chosen spanning tree inside the terminal graph.

The tree-collapse quotient map is then shown to be a closed map by
computing exactly the saturation of a closed set under the quotient.

No assertion of Hausdorffness or homotopy equivalence is made here.
Those are subsequent obligations, not hidden assumptions.
-/

namespace MobiusTopology

/-- A vector's barycentric support is a face iff it is contained in
some face of the finite complex, expressed as zero coordinates outside
that face.  The latter presentation is topologically closed. -/
theorem supportFace_iff_exists_zeroOutside
    (n : ℕ) (K : CutComplex n) (w : Vertex n → ℝ) :
    K.IsFace ((barycentricSupport n w) : Set (Vertex n)) ↔
      ∃ s : Finset (Vertex n),
        K.IsFace (s : Set (Vertex n)) ∧
        ∀ v : Vertex n, v ∉ s → w v = 0 := by
  constructor
  · intro hface
    refine ⟨barycentricSupport n w, hface, ?_⟩
    intro v hv
    by_contra hw
    exact hv ((mem_barycentricSupport_iff n w v).2 hw)
  · rintro ⟨s, hface, hzero⟩
    apply K.downward_closed (s : Set (Vertex n))
      ((barycentricSupport n w) : Set (Vertex n))
    · intro v hv
      by_contra hvs
      have hvnot : v ∉ s := hvs
      exact (mem_barycentricSupport_iff n w v).1 hv
        (hzero v hvnot)
    · exact hface

/-- The set of vectors vanishing off a fixed finite support is closed
in the product topology of coordinate functions. -/
theorem zeroOutside_isClosed
    (n : ℕ) (s : Finset (Vertex n)) :
    IsClosed {w : Vertex n → ℝ |
      ∀ v : Vertex n, v ∉ s → w v = 0} := by
  have hset :
      {w : Vertex n → ℝ | ∀ v : Vertex n, v ∉ s → w v = 0} =
        ⋂ v : Vertex n,
          {w : Vertex n → ℝ | v ∉ s → w v = 0} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hset]
  apply isClosed_iInter
  intro v
  by_cases hv : v ∈ s
  · have hfull :
        {w : Vertex n → ℝ | v ∉ s → w v = 0} = Set.univ := by
      ext w
      simp [hv]
    rw [hfull]
    exact isClosed_univ
  · have hzero :
        {w : Vertex n → ℝ | v ∉ s → w v = 0} =
          {w : Vertex n → ℝ | w v = 0} := by
      ext w
      simp [hv]
    rw [hzero]
    have heval : Continuous (fun w : Vertex n → ℝ => w v) := by
      fun_prop
    exact isClosed_eq heval continuous_const

/-- An actual fixed face contributes a closed geometric support locus;
non-faces contribute the empty closed set. -/
theorem faceZeroRegion_isClosed
    (n : ℕ) (K : CutComplex n)
    (s : Finset (Vertex n)) :
    IsClosed {w : Vertex n → ℝ |
      K.IsFace (s : Set (Vertex n)) ∧
      ∀ v : Vertex n, v ∉ s → w v = 0} := by
  by_cases hs : K.IsFace (s : Set (Vertex n))
  · have hEq :
        {w : Vertex n → ℝ | K.IsFace (s : Set (Vertex n)) ∧
          ∀ v : Vertex n, v ∉ s → w v = 0} =
        {w : Vertex n → ℝ | ∀ v : Vertex n, v ∉ s → w v = 0} := by
      ext w
      simp [hs]
    rw [hEq]
    exact zeroOutside_isClosed n s
  · have hEq :
        {w : Vertex n → ℝ | K.IsFace (s : Set (Vertex n)) ∧
          ∀ v : Vertex n, v ∉ s → w v = 0} = ∅ := by
      ext w
      simp [hs]
    rw [hEq]
    exact isClosed_empty

/-- In a finite-vertex complex, the space of vectors whose support is
a face is a FINITE UNION of closed coordinate subspaces, hence closed.
No compactness or contractibility hypothesis is needed. -/
theorem supportFaceLocus_isClosed
    (n : ℕ) (K : CutComplex n) :
    IsClosed {w : Vertex n → ℝ |
      K.IsFace ((barycentricSupport n w) : Set (Vertex n))} := by
  have hclosed :
      IsClosed (⋃ s : Finset (Vertex n),
        {w : Vertex n → ℝ |
          K.IsFace (s : Set (Vertex n)) ∧
          ∀ v : Vertex n, v ∉ s → w v = 0}) := by
    apply isClosed_iUnion_of_finite
    intro s
    exact faceZeroRegion_isClosed n K s
  have hEq :
      {w : Vertex n → ℝ |
        K.IsFace ((barycentricSupport n w) : Set (Vertex n))} =
      ⋃ s : Finset (Vertex n),
        {w : Vertex n → ℝ |
          K.IsFace (s : Set (Vertex n)) ∧
          ∀ v : Vertex n, v ∉ s → w v = 0} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact supportFace_iff_exists_zeroOutside n K w
  rw [hEq]
  exact hclosed

/-- The ACTUAL spanning-tree carrier is closed in the final-graph
realization, as a subspace of finite-dimensional real coordinates. -/
theorem terminalTreeCarrier_isClosed
    (n : ℕ) (hn : n ≥ 4) :
    IsClosed (terminalTreeCarrier n hn) := by
  have hclosed := supportFaceLocus_isClosed n (terminalTreeComplex n hn)
  change IsClosed (Subtype.val ⁻¹'
    {w : Vertex n → ℝ |
      (terminalTreeComplex n hn).IsFace
        ((barycentricSupport n w) : Set (Vertex n))})
  exact hclosed.preimage continuous_subtype_val

/-- Saturation of a subset under the quotient collapsing a set `A`.
It adds all of `A` precisely when the subset intersects `A`. -/
theorem terminalCollapse_saturation
    (n : ℕ) (hn : n ≥ 4)
    (s : Set (terminalRealization n hn)) :
    (terminalTreeCollapseProjection n hn) ⁻¹'
        ((terminalTreeCollapseProjection n hn) '' s) =
      s ∪ {x | x ∈ terminalTreeCarrier n hn ∧
        (s ∩ terminalTreeCarrier n hn).Nonempty} := by
  ext x
  constructor
  · rintro ⟨y, hy, heq⟩
    rcases (terminalCollapseProjection_eq_iff n hn x y).mp heq.symm with
      hxy | ⟨hx, hyTree⟩
    · left
      simpa [hxy] using hy
    · right
      exact ⟨hx, ⟨y, hy, hyTree⟩⟩
  · rintro (hx | ⟨hxTree, ⟨y, hy, hyTree⟩⟩)
    · exact ⟨x, hx, rfl⟩
    · exact ⟨y, hy,
        (terminalTreeCollapseProjection_eq_of_mem n hn x y hxTree hyTree).symm⟩

/-- Collapsing a CLOSED subset to a point is a closed quotient map.
Here the closedness of the concrete tree carrier was proved above;
it is not an extra assumption. -/
theorem terminalTreeCollapseProjection_isClosedMap
    (n : ℕ) (hn : n ≥ 4) :
    IsClosedMap (terminalTreeCollapseProjection n hn) := by
  intro s hs
  let q := terminalTreeCollapseProjection n hn
  have hclosedA : IsClosed (terminalTreeCarrier n hn) :=
    terminalTreeCarrier_isClosed n hn
  have hclosedExtra :
      IsClosed {x : terminalRealization n hn |
        x ∈ terminalTreeCarrier n hn ∧
        (s ∩ terminalTreeCarrier n hn).Nonempty} := by
    by_cases h : (s ∩ terminalTreeCarrier n hn).Nonempty
    · simpa [h] using hclosedA
    · simp [h]
  have hpre : IsClosed (q ⁻¹' (q '' s)) := by
    rw [terminalCollapse_saturation n hn s]
    exact hs.union hclosedExtra
  have hiff : IsClosed (q '' s) ↔ IsClosed (q ⁻¹' (q '' s)) :=
    ((Topology.isQuotientMap_iff_isClosed).mp
      (terminalTreeCollapseProjection_isQuotientMap n hn)).2 (q '' s)
  exact hiff.mpr hpre

#check terminalTreeCarrier_isClosed
#check terminalCollapse_saturation
#check terminalTreeCollapseProjection_isClosedMap
#print axioms terminalTreeCarrier_isClosed
#print axioms terminalTreeCollapseProjection_isClosedMap

end MobiusTopology
