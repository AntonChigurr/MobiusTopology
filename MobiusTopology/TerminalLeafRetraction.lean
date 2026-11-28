import MobiusTopology.TerminalTreeSubcomplex

/-!
# Stage 6: a geometric collapse of a pendant tree edge

This is an actual strong deformation retraction in the user's
`terminalTreeRealization`, not merely a statement about graph reachability.

Fix distinct vertices `v,u`, an edge `v--u`, and assume `u` is the ONLY
neighbor of `v` in the chosen spanning tree. Then the continuous deformation
moves the whole barycentric weight of `v` into `u` and fixes the subspace
where the weight of `v` already vanishes.

The theorem at the end is conditional on an explicit *pendant edge*
certificate. The existence of such an edge and iteration on successively
pruned vertex types are SEPARATE obligations. In particular, this file
DOES NOT claim the whole tree is already contractible.

No `sorry`, new axioms, `opaque` or `native_decide`.
-/

namespace MobiusTopology

/-- Weight transfer along a specified oriented tree edge. -/
def terminalLeafFlow (n : ℕ) (v u : Vertex n) (t : ℝ)
    (w : Vertex n → ℝ) : Vertex n → ℝ :=
  fun x => w x +
    (if x = v then -(t * w v) else 0) +
    (if x = u then t * w v else 0)

/-- At time zero no barycentric coordinate is modified. -/
theorem terminalLeafFlow_zero (n : ℕ) (v u : Vertex n)
    (w : Vertex n → ℝ) :
    terminalLeafFlow n v u 0 w = w := by
  funext x
  simp [terminalLeafFlow]

/-- If the deleted vertex already has zero weight, the point is fixed. -/
theorem terminalLeafFlow_fixed (n : ℕ) (v u : Vertex n)
    (t : ℝ) (w : Vertex n → ℝ) (hv : w v = 0) :
    terminalLeafFlow n v u t w = w := by
  funext x
  simp [terminalLeafFlow, hv]

/-- The deformation preserves the total barycentric mass. -/
theorem terminalLeafFlow_sum (n : ℕ) (v u : Vertex n)
    (t : ℝ) (w : Vertex n → ℝ) :
    (∑ x, terminalLeafFlow n v u t w x) = ∑ x, w x := by
  classical
  unfold terminalLeafFlow
  simp only [Finset.sum_add_distrib]
  simp

/-- No negative coordinate is created on the unit time interval. -/
theorem terminalLeafFlow_nonneg
    (n : ℕ) (v u : Vertex n) (hvu : v ≠ u)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (w : Vertex n → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∀ x, 0 ≤ terminalLeafFlow n v u t w x := by
  intro x
  by_cases hxv : x = v
  · subst x
    have h : 0 ≤ (1 - t) * w v :=
      mul_nonneg (sub_nonneg.mpr ht1) (hw v)
    simpa [terminalLeafFlow, hvu, sub_mul] using h
  · by_cases hxu : x = u
    · subst x
      have h : 0 ≤ w u + t * w v :=
        add_nonneg (hw u) (mul_nonneg ht0 (hw v))
      simpa [terminalLeafFlow, hvu.symm] using h
    · simpa [terminalLeafFlow, hxv, hxu] using hw x

/-- The flow preserves nonnegativity and total mass one. -/
theorem terminalLeafFlow_isBarycentric
    (n : ℕ) (v u : Vertex n) (hvu : v ≠ u)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (w : Vertex n → ℝ) (hw : IsBarycentric n w) :
    IsBarycentric n (terminalLeafFlow n v u t w) := by
  constructor
  · exact terminalLeafFlow_nonneg n v u hvu t ht0 ht1 w hw.1
  · rw [terminalLeafFlow_sum]
    exact hw.2

/-- Joint continuity in time and the barycentric point. -/
theorem terminalLeafFlow_continuous
    (n : ℕ) (v u : Vertex n) :
    Continuous (fun z : ℝ × (Vertex n → ℝ) =>
      terminalLeafFlow n v u z.1 z.2) := by
  apply continuous_pi
  intro x
  change Continuous (fun z : ℝ × (Vertex n → ℝ) =>
    z.2 x + (if x = v then -(z.1 * z.2 v) else 0) +
      (if x = u then z.1 * z.2 v else 0))
  split_ifs <;> fun_prop

/-- At time one the leaf coordinate vanishes identically. -/
theorem terminalLeafFlow_one_leaf_zero
    (n : ℕ) (v u : Vertex n) (hvu : v ≠ u)
    (w : Vertex n → ℝ) :
    terminalLeafFlow n v u 1 w v = 0 := by
  simp [terminalLeafFlow, hvu]

/-- Coordinates outside the endpoints of the edge do not move. -/
theorem terminalLeafFlow_apply_outside
    (n : ℕ) (v u x : Vertex n)
    (hxv : x ≠ v) (hxu : x ≠ u)
    (t : ℝ) (w : Vertex n → ℝ) :
    terminalLeafFlow n v u t w x = w x := by
  simp [terminalLeafFlow, hxv, hxu]

/-- A weight vector supported on the edge remains supported on the edge. -/
theorem terminalLeafFlow_support_subset_pair
    (n : ℕ) (v u : Vertex n) (t : ℝ)
    (w : Vertex n → ℝ)
    (hw : ((barycentricSupport n w) : Set (Vertex n)) ⊆ ({v,u} : Set (Vertex n))) :
    ((barycentricSupport n (terminalLeafFlow n v u t w)) : Set (Vertex n)) ⊆
      ({v,u} : Set (Vertex n)) := by
  intro x hx
  by_contra hnot
  have hxv : x ≠ v := by
    intro h
    exact hnot (by simp [h])
  have hxu : x ≠ u := by
    intro h
    exact hnot (by simp [h])
  have hw0 : w x = 0 := by
    by_contra hne
    have hmem : x ∈ barycentricSupport n w :=
      (mem_barycentricSupport_iff n w x).2 hne
    exact hnot (hw hmem)
  have hflow : terminalLeafFlow n v u t w x = 0 := by
    rw [terminalLeafFlow_apply_outside n v u x hxv hxu]
    exact hw0
  exact (mem_barycentricSupport_iff n _ x).1 hx hflow

/-- A "leaf certificate" for two distinct vertices in the ACTUAL
chosen spanning tree. This definition does not assume any contractibility. -/
def TerminalPendantEdge (n : ℕ) (hn : n ≥ 4)
    (v u : Vertex n) : Prop :=
  (fifthStageSpanningTree n hn).Adj v u ∧
    ∀ x : Vertex n, (fifthStageSpanningTree n hn).Adj v x → x = u

/-- In a one-dimensional tree complex, the only simplex containing
an actual leaf `v` is contained in the closed edge `{v,u}`. -/
theorem terminalLeaf_support_subset_pair
    (n : ℕ) (hn : n ≥ 4) (v u : Vertex n)
    (hpend : TerminalPendantEdge n hn v u)
    (w : Vertex n → ℝ)
    (hw : w ∈ barycentricRealization n (terminalTreeComplex n hn))
    (hv : w v ≠ 0) :
    ((barycentricSupport n w) : Set (Vertex n)) ⊆ ({v,u} : Set (Vertex n)) := by
  have hvmem : v ∈ barycentricSupport n w :=
    (mem_barycentricSupport_iff n w v).2 hv
  rcases hw.2 with ⟨a, ha⟩ | ⟨a, b, hab, habs⟩
  · have hva : v = a := by
      simpa using ha hvmem
    subst a
    intro x hx
    have hxx : x = v := by simpa using ha hx
    simp [hxx]
  · have hvab : v = a ∨ v = b := by
      simpa using habs hvmem
    rcases hvab with hva | hvb
    · subst a
      have hbu : b = u := hpend.2 b hab
      subst b
      exact habs
    · subst b
      have hau : a = u := hpend.2 a hab.symm
      subst a
      simpa only [Set.pair_comm] using habs

/-- The pendant-edge flow stays inside the *actual geometric tree*.
This is where uniqueness of the leaf's neighbor is essential. -/
theorem terminalLeafFlow_mem_tree
    (n : ℕ) (hn : n ≥ 4) (v u : Vertex n)
    (hpend : TerminalPendantEdge n hn v u)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (w : Vertex n → ℝ)
    (hw : w ∈ barycentricRealization n (terminalTreeComplex n hn)) :
    terminalLeafFlow n v u t w ∈
      barycentricRealization n (terminalTreeComplex n hn) := by
  have hvu : v ≠ u := (hpend.1).ne
  have hbar : IsBarycentric n (terminalLeafFlow n v u t w) :=
    terminalLeafFlow_isBarycentric n v u hvu t ht0 ht1 w hw.1
  refine ⟨hbar, ?_⟩
  by_cases hv : w v = 0
  · rw [terminalLeafFlow_fixed n v u t w hv]
    exact hw.2
  have hsub := terminalLeaf_support_subset_pair n hn v u hpend w hw hv
  have hnew := terminalLeafFlow_support_subset_pair n v u t w hsub
  apply (terminalTreeComplex n hn).downward_closed
    ({v,u} : Set (Vertex n))
    ((barycentricSupport n (terminalLeafFlow n v u t w)) : Set (Vertex n))
  · exact hnew
  · exact terminalTreeComplex_edge n hn v u hpend.1

/-- The pruned tree is represented as the actual closed coordinate
subspace of the chosen tree realization, not a new abstract tree. -/
abbrev terminalLeafPrunedSpace
    (n : ℕ) (hn : n ≥ 4) (v : Vertex n) : Type :=
  {w : terminalTreeRealization n hn // w.1 v = 0}

/-- The pruned realization is not empty: it still contains the neighbor
of the leaf, which is distinct from the deleted vertex. -/
theorem terminalLeafPrunedSpace_nonempty
    (n : ℕ) (hn : n ≥ 4) (v u : Vertex n)
    (hpend : TerminalPendantEdge n hn v u) :
    Nonempty (terminalLeafPrunedSpace n hn v) := by
  refine ⟨⟨terminalTreeVertex n hn u, ?_⟩⟩
  exact barycentricVertex_apply_other n u v (hpend.1.ne)

/-- Continuous inclusion of the pruned space in the full tree. -/
def terminalLeafPrunedInclusion
    (n : ℕ) (hn : n ≥ 4) (v : Vertex n) :
    terminalLeafPrunedSpace n hn v → terminalTreeRealization n hn :=
  Subtype.val

theorem terminalLeafPrunedInclusion_continuous
    (n : ℕ) (hn : n ≥ 4) (v : Vertex n) :
    Continuous (terminalLeafPrunedInclusion n hn v) := by
  exact continuous_subtype_val

/-- A homotopy of the whole tree into itself. -/
def terminalLeafDeformation
    (n : ℕ) (hn : n ≥ 4) (v u : Vertex n)
    (hpend : TerminalPendantEdge n hn v u) :
    Set.Icc (0 : ℝ) 1 × terminalTreeRealization n hn →
      terminalTreeRealization n hn :=
  fun z => ⟨terminalLeafFlow n v u (z.1 : ℝ) z.2.1,
    terminalLeafFlow_mem_tree n hn v u hpend
      (z.1 : ℝ) z.1.property.1 z.1.property.2 z.2.1 z.2.2⟩

theorem terminalLeafDeformation_continuous
    (n : ℕ) (hn : n ≥ 4) (v u : Vertex n)
    (hpend : TerminalPendantEdge n hn v u) :
    Continuous (terminalLeafDeformation n hn v u hpend) := by
  unfold terminalLeafDeformation
  apply Continuous.subtype_mk
  have hargs : Continuous (fun z : Set.Icc (0 : ℝ) 1 ×
      terminalTreeRealization n hn =>
      ((z.1 : ℝ), (z.2.1 : Vertex n → ℝ))) := by
    fun_prop
  exact (terminalLeafFlow_continuous n v u).comp hargs

/-- The endpoint is genuinely valued in the pruned tree subspace. -/
def terminalLeafRetraction
    (n : ℕ) (hn : n ≥ 4) (v u : Vertex n)
    (hpend : TerminalPendantEdge n hn v u) :
    terminalTreeRealization n hn → terminalLeafPrunedSpace n hn v :=
  fun w => ⟨⟨terminalLeafFlow n v u 1 w.1,
    terminalLeafFlow_mem_tree n hn v u hpend 1 (by norm_num) (by norm_num)
      w.1 w.2⟩,
    terminalLeafFlow_one_leaf_zero n v u hpend.1.ne w.1⟩

theorem terminalLeafRetraction_continuous
    (n : ℕ) (hn : n ≥ 4) (v u : Vertex n)
    (hpend : TerminalPendantEdge n hn v u) :
    Continuous (terminalLeafRetraction n hn v u hpend) := by
  unfold terminalLeafRetraction
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have hargs : Continuous (fun w : terminalTreeRealization n hn =>
      ((1 : ℝ), (w.1 : Vertex n → ℝ))) := by
    fun_prop
  exact (terminalLeafFlow_continuous n v u).comp hargs

/-- Actual strong deformation retract along a chosen leaf edge.
Every field is proved: both continuous maps, continuous homotopy,
endpoint identities, and pointwise fixation of the surviving subspace. -/
noncomputable def terminalLeafStrongDeformation
    (n : ℕ) (hn : n ≥ 4) (v u : Vertex n)
    (hpend : TerminalPendantEdge n hn v u) :
    StrongDeformationCertificate
      (terminalTreeRealization n hn)
      (terminalLeafPrunedSpace n hn v) where
  inclusion := terminalLeafPrunedInclusion n hn v
  retraction := terminalLeafRetraction n hn v u hpend
  homotopy := terminalLeafDeformation n hn v u hpend
  inclusion_continuous := terminalLeafPrunedInclusion_continuous n hn v
  retraction_continuous := terminalLeafRetraction_continuous n hn v u hpend
  homotopy_continuous := terminalLeafDeformation_continuous n hn v u hpend
  retract_left_inverse := by
    intro y
    apply Subtype.ext
    apply Subtype.ext
    change terminalLeafFlow n v u 1 y.1.1 = y.1.1
    exact terminalLeafFlow_fixed n v u 1 y.1.1 y.2
  homotopy_at_zero := by
    intro x
    apply Subtype.ext
    change terminalLeafFlow n v u 0 x.1 = x.1
    exact terminalLeafFlow_zero n v u x.1
  homotopy_at_one := by
    intro x
    apply Subtype.ext
    rfl
  homotopy_fixed := by
    intro t y
    apply Subtype.ext
    change terminalLeafFlow n v u (t : ℝ) y.1.1 = y.1.1
    exact terminalLeafFlow_fixed n v u (t : ℝ) y.1.1 y.2

/-- Every certified pendant-edge removal gives an honest Mathlib
homotopy equivalence of the associated topological spaces. -/
noncomputable def terminalLeafHomotopyEquiv
    (n : ℕ) (hn : n ≥ 4) (v u : Vertex n)
    (hpend : TerminalPendantEdge n hn v u) :
    ContinuousMap.HomotopyEquiv
      (terminalTreeRealization n hn)
      (terminalLeafPrunedSpace n hn v) :=
  (terminalLeafStrongDeformation n hn v u hpend).toHomotopyEquiv

#check terminalLeafFlow_continuous
#check terminalLeafFlow_mem_tree
#check terminalLeafPrunedSpace_nonempty
#check terminalLeafRetraction_continuous
#check terminalLeafStrongDeformation
#check terminalLeafHomotopyEquiv

#print axioms terminalLeafPrunedSpace_nonempty
#print axioms terminalLeafStrongDeformation
#print axioms terminalLeafHomotopyEquiv

end MobiusTopology
