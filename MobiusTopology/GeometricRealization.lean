import MobiusTopology.FifthStage

/-!
# Barycentric realization of the Möbius-ladder face complexes

A concrete topological model for every `CutComplex`: a point is a family
of real barycentric coordinates, with nonnegative entries, total weight one,
and support belonging to the original face complex.

This file deliberately *does not* identify a numerical cycle count with a
homotopy type. Its job is to construct the real spaces and continuous
geometric ingredients needed for a proof of elementary-collapse invariance.
-/

namespace MobiusTopology

/-- The finite support of a real-valued coordinate vector. -/
noncomputable def barycentricSupport (n : ℕ)
    (w : Vertex n → ℝ) : Finset (Vertex n) := by
  classical
  exact Finset.univ.filter (fun v => w v ≠ 0)

@[simp] theorem mem_barycentricSupport_iff
    (n : ℕ) (w : Vertex n → ℝ) (v : Vertex n) :
    v ∈ barycentricSupport n w ↔ w v ≠ 0 := by
  classical
  simp [barycentricSupport]

/-- Nonnegative coordinates whose total mass is one. -/
def IsBarycentric (n : ℕ) (w : Vertex n → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1

/-- The concrete realization as a subset of finite-dimensional real space. -/
def barycentricRealization (n : ℕ) (K : CutComplex n) :
    Set (Vertex n → ℝ) :=
  {w | IsBarycentric n w ∧
    K.IsFace ((barycentricSupport n w) : Set (Vertex n))}

/-- The realization equipped with its actual subspace topology. -/
abbrev RealizedComplex (n : ℕ) (K : CutComplex n) : Type :=
  {w : Vertex n → ℝ // w ∈ barycentricRealization n K}

/-- Every point has a nonempty support: the empty vector has sum zero. -/
theorem barycentricSupport_nonempty (n : ℕ)
    (w : Vertex n → ℝ)
    (hw : IsBarycentric n w) :
    (barycentricSupport n w).Nonempty := by
  classical
  by_contra hne
  have hz : ∀ v : Vertex n, w v = 0 := by
    intro v
    by_contra hv
    exact hne ⟨v, (mem_barycentricSupport_iff n w v).2 hv⟩
  have hsum : (∑ v, w v) = 0 := by simp [hz]
  linarith [hw.2]

/-- Supports are contained in any finite set outside which weights vanish. -/
theorem barycentricSupport_subset_of_zero_outside
    (n : ℕ) (w : Vertex n → ℝ)
    (s : Finset (Vertex n))
    (hzero : ∀ v, v ∉ s → w v = 0) :
    barycentricSupport n w ⊆ s := by
  intro v hv
  by_contra hnot
  exact (mem_barycentricSupport_iff n w v).1 hv (hzero v hnot)

/-- Containment of simplicial complexes gives containment of realizations. -/
theorem barycentricRealization_mono (n : ℕ)
    (K L : CutComplex n)
    (hKL : ∀ s : Set (Vertex n), K.IsFace s → L.IsFace s) :
    barycentricRealization n K ⊆ barycentricRealization n L := by
  intro w hw
  exact ⟨hw.1, hKL _ hw.2⟩

/-- The coordinate vector of a vertex. -/
def barycentricVertex (n : ℕ) (a : Vertex n) :
    Vertex n → ℝ :=
  fun v => if v = a then 1 else 0

@[simp] theorem barycentricVertex_apply_self
    (n : ℕ) (a : Vertex n) :
    barycentricVertex n a a = 1 := by
  simp [barycentricVertex]

@[simp] theorem barycentricVertex_apply_other
    (n : ℕ) (a v : Vertex n) (h : v ≠ a) :
    barycentricVertex n a v = 0 := by
  simp [barycentricVertex, h]

/-- A vertex really is a barycentric probability vector. -/
theorem barycentricVertex_isBarycentric
    (n : ℕ) (a : Vertex n) :
    IsBarycentric n (barycentricVertex n a) := by
  classical
  constructor
  · intro v
    by_cases h : v = a
    · simp [barycentricVertex, h]
    · simp [barycentricVertex, h]
  · simp [barycentricVertex]

/-- The barycentric support of a vertex is exactly one point. -/
theorem barycentricSupport_vertex
    (n : ℕ) (a : Vertex n) :
    barycentricSupport n (barycentricVertex n a) = {a} := by
  classical
  ext v
  by_cases h : v = a
  · simp [barycentricVertex, h]
  · simp [barycentricVertex, h]

/-- Vertex membership in the original complex produces an actual
point of the topological realization. -/
theorem barycentricVertex_mem_realization
    (n : ℕ) (K : CutComplex n) (a : Vertex n)
    (ha : K.IsFace ({a} : Set (Vertex n))) :
    barycentricVertex n a ∈ barycentricRealization n K := by
  refine ⟨barycentricVertex_isBarycentric n a, ?_⟩
  simpa [barycentricSupport_vertex n a] using ha

/-- Different original vertices give different points in the realization. -/
theorem barycentricVertex_injective (n : ℕ) :
    Function.Injective (barycentricVertex n) := by
  intro a b hab
  by_contra hne
  have hvalue := congrArg (fun w : Vertex n → ℝ => w a) hab
  simp [barycentricVertex, hne] at hvalue

/-- The terminal simplicial complex has an honest nonempty geometric
realization, and all ambient vertices occur as points. -/
theorem final_vertex_in_realization
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    barycentricVertex n a ∈
      barycentricRealization n (fourthSpokeAfter n hn Finset.univ) := by
  exact barycentricVertex_mem_realization n _ a
    (fifthStage_all_singletons_survive n hn a)

/-- Every realized point of the final complex is supported on at most
two original vertices. This is a genuine statement about the coordinates
of points in the topological space, not merely an edge-count formula. -/
theorem final_realization_support_card_le_two
    (n : ℕ) (hn : n ≥ 4)
    (w : Vertex n → ℝ)
    (hw : w ∈ barycentricRealization n
      (fourthSpokeAfter n hn Finset.univ)) :
    (barycentricSupport n w).card ≤ 2 := by
  exact fourthSpokeAfter_full_card_le_two n hn _ hw.2

/-- The realization of a collapsed complex is contained in the
realization of the complex before collapsing. -/
theorem collapsed_realization_subset
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ) :
    barycentricRealization n (collapsedComplex n K σ τ hp) ⊆
      barycentricRealization n K := by
  apply barycentricRealization_mono
  intro s hs
  exact hs.1

/-- Exact characterization of what a simplicial collapse deletes at
the level of its barycentric realization: precisely the points whose
support equals one of the two removed faces. -/
theorem mem_collapsed_realization_iff
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (w : Vertex n → ℝ) :
    w ∈ barycentricRealization n (collapsedComplex n K σ τ hp) ↔
      w ∈ barycentricRealization n K ∧
      barycentricSupport n w ≠ σ ∧
      barycentricSupport n w ≠ τ := by
  constructor
  · rintro ⟨hw, hface, hσ, hτ⟩
    exact ⟨⟨hw, hface⟩,
      (fun heq => hσ (congrArg (fun s : Finset (Vertex n) =>
        (s : Set (Vertex n))) heq)),
      (fun heq => hτ (congrArg (fun s : Finset (Vertex n) =>
        (s : Set (Vertex n))) heq))⟩
  · rintro ⟨⟨hw, hface⟩, hσ, hτ⟩
    refine ⟨hw, hface, ?_, ?_⟩
    · intro heq
      exact hσ (Finset.coe_inj.mp heq)
    · intro heq
      exact hτ (Finset.coe_inj.mp heq)

/-- In a genuine elementary collapse every face containing the free
face is one of the two members of the collapse pair.  At the geometric
level this identifies the only region needing a deformation. -/
theorem free_pair_support_cases
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (w : Vertex n → ℝ)
    (hw : w ∈ barycentricRealization n K)
    (hσ : σ ⊆ barycentricSupport n w) :
    barycentricSupport n w = σ ∨
      barycentricSupport n w = τ := by
  have hsubset : (σ : Set (Vertex n)) ⊆
      ((barycentricSupport n w) : Set (Vertex n)) := by
    exact hσ
  rcases hp.2.2.2.2.2 _ hw.2 hsubset with h | h
  · left
    exact Finset.coe_inj.mp h
  · right
    exact Finset.coe_inj.mp h

/-- The barycentric straight-line segment between two vertices. -/
def barycentricEdge (n : ℕ) (a b : Vertex n) (t : ℝ) :
    Vertex n → ℝ :=
  fun v => if v = a then 1 - t else if v = b then t else 0

/-- The segment starts at its first vertex. -/
theorem barycentricEdge_zero
    (n : ℕ) (a b : Vertex n) :
    barycentricEdge n a b 0 = barycentricVertex n a := by
  funext v
  by_cases h : v = a
  · simp [barycentricEdge, barycentricVertex, h]
  · simp [barycentricEdge, barycentricVertex, h]

/-- The segment ends at its second vertex when the vertices differ. -/
theorem barycentricEdge_one
    (n : ℕ) (a b : Vertex n) (hab : a ≠ b) :
    barycentricEdge n a b 1 = barycentricVertex n b := by
  funext v
  by_cases ha : v = a
  · subst v
    simp [barycentricEdge, barycentricVertex, hab]
  · by_cases hb : v = b
    · subst v
      simp [barycentricEdge, barycentricVertex, hab.symm]
    · simp [barycentricEdge, barycentricVertex, ha, hb]

/-- An affine segment has nonnegative coordinates on the unit interval. -/
theorem barycentricEdge_nonneg
    (n : ℕ) (a b : Vertex n)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ v, 0 ≤ barycentricEdge n a b t v := by
  intro v
  by_cases h : v = a
  · simp [barycentricEdge, h]
    linarith
  · by_cases hb : v = b
    · simpa only [barycentricEdge, ite_eq_right h, ite_eq_left hb] using ht0
    · simp [barycentricEdge, h, hb]

/-- The affine segment has total barycentric mass one. -/
theorem barycentricEdge_sum
    (n : ℕ) (a b : Vertex n) (hab : a ≠ b)
    (t : ℝ) :
    (∑ v, barycentricEdge n a b t v) = 1 := by
  classical
  have hsplit (v : Vertex n) :
      barycentricEdge n a b t v =
      (if v = a then 1 - t else 0) +
      (if v = b then t else 0) := by
    by_cases hv : v = a
    · subst v
      simp [barycentricEdge, hab]
    · simp [barycentricEdge, hv]
  calc
    (∑ v, barycentricEdge n a b t v) =
        ∑ v, ((if v = a then 1 - t else 0) +
          (if v = b then t else 0)) := by
            apply Finset.sum_congr rfl
            intro v hv
            exact hsplit v
    _ = 1 := by
      simp only [Finset.sum_add_distrib]
      simp

/-- No coordinate outside the two endpoints can be nonzero. -/
theorem barycentricEdge_support_subset
    (n : ℕ) (a b : Vertex n) (t : ℝ) :
    barycentricSupport n (barycentricEdge n a b t) ⊆ {a, b} := by
  apply barycentricSupport_subset_of_zero_outside
  intro v hv
  have hva : v ≠ a := by
    intro h
    exact hv (by simp [h])
  have hvb : v ≠ b := by
    intro h
    exact hv (by simp [h])
  simp [barycentricEdge, hva, hvb]

/-- Every actual edge of the terminal graph traces a segment in the
geometric realization. -/
theorem final_edge_segment_mem_realization
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageGraph n hn).Adj a b)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    barycentricEdge n a b t ∈
      barycentricRealization n (fourthSpokeAfter n hn Finset.univ) := by
  have hface : (fourthSpokeAfter n hn Finset.univ).IsFace
      ({a, b} : Set (Vertex n)) :=
    ((fifthStageGraph_adj_iff n hn a b).mp hab).2
  refine ⟨⟨barycentricEdge_nonneg n a b t ht0 ht1,
    barycentricEdge_sum n a b hab.1 t⟩, ?_⟩
  apply (fourthSpokeAfter n hn Finset.univ).downward_closed
      ({a, b} : Set (Vertex n))
      ((barycentricSupport n (barycentricEdge n a b t)) : Set (Vertex n))
  · intro v hv
    have hv' : v ∈ barycentricSupport n (barycentricEdge n a b t) := hv
    simpa using (barycentricEdge_support_subset n a b t hv')
  · exact hface

/-- The actual topological space associated to the final one-dimensional
simplicial complex (the topology is inherited from the finite real product). -/
abbrev terminalRealization (n : ℕ) (hn : n ≥ 4) : Type :=
  RealizedComplex n (fourthSpokeAfter n hn Finset.univ)

/-- A parametrized geometric edge in the actual terminal space. -/
noncomputable def terminalEdgePath
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageGraph n hn).Adj a b) :
    Set.Icc (0 : ℝ) 1 → terminalRealization n hn :=
  fun t => ⟨barycentricEdge n a b (t : ℝ),
    final_edge_segment_mem_realization n hn a b hab
      (t : ℝ) t.property.1 t.property.2⟩

/-- Every actual terminal edge is a *continuous* parametrized arc,
not just an abstract pair of vertices. -/
theorem terminalEdgePath_continuous
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageGraph n hn).Adj a b) :
    Continuous (terminalEdgePath n hn a b hab) := by
  unfold terminalEdgePath
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  change Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
    if v = a then 1 - (t : ℝ)
    else if v = b then (t : ℝ) else 0)
  split_ifs <;> fun_prop


/-- The geometric path begins at its first barycentric vertex. -/
theorem terminalEdgePath_start
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageGraph n hn).Adj a b) :
    (terminalEdgePath n hn a b hab
      (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)).val =
      barycentricVertex n a := by
  exact barycentricEdge_zero n a b

/-- The geometric path ends at its second barycentric vertex. -/
theorem terminalEdgePath_finish
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageGraph n hn).Adj a b) :
    (terminalEdgePath n hn a b hab
      (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)).val =
      barycentricVertex n b := by
  exact barycentricEdge_one n a b hab.1

/-!
### Explicit candidate for an edge–triangle deformation

If `{a,b}` is the free edge and `c` is the third vertex of its coface,
subtract `t * min(w a, w b)` from the first two coordinates and add twice
that amount to the third. The sum is preserved and at time `t = 1` one
of the first two coordinates becomes zero. Continuity and the fact that
the map stays inside the relevant geometric realization are separate
mathematical obligations; they are not declared as completed here.
-/

/-- Concrete ambient-coordinate formula of the proposed deformation. -/
def edgeTriangleFlow
    (n : ℕ) (a b c : Vertex n) (t : ℝ)
    (w : Vertex n → ℝ) : Vertex n → ℝ :=
  fun v =>
    w v +
    (if v = a then -(t * min (w a) (w b)) else 0) +
    (if v = b then -(t * min (w a) (w b)) else 0) +
    (if v = c then 2 * t * min (w a) (w b) else 0)

/-- At the beginning of the deformation nothing moves. -/
theorem edgeTriangleFlow_zero
    (n : ℕ) (a b c : Vertex n)
    (w : Vertex n → ℝ) :
    edgeTriangleFlow n a b c 0 w = w := by
  funext v
  simp [edgeTriangleFlow]

/-- Points with no mass simultaneously on both free-edge vertices
stay fixed throughout the candidate deformation. -/
theorem edgeTriangleFlow_fixed
    (n : ℕ) (a b c : Vertex n)
    (t : ℝ) (w : Vertex n → ℝ)
    (hm : min (w a) (w b) = 0) :
    edgeTriangleFlow n a b c t w = w := by
  funext v
  simp [edgeTriangleFlow, hm]

/-- The ambient-coordinate deformation conserves the barycentric sum.
This algebraic calculation does not yet establish a homotopy equivalence. -/
theorem edgeTriangleFlow_sum
    (n : ℕ) (a b c : Vertex n)
    (t : ℝ) (w : Vertex n → ℝ) :
    (∑ v, edgeTriangleFlow n a b c t w v) =
      ∑ v, w v := by
  classical
  unfold edgeTriangleFlow
  simp only [Finset.sum_add_distrib]
  simp
  ring

/-- The explicit ambient deformation depends continuously on
both the time parameter and all barycentric coordinates. -/
theorem edgeTriangleFlow_continuous
    (n : ℕ) (a b c : Vertex n) :
    Continuous (fun z : ℝ × (Vertex n → ℝ) =>
      edgeTriangleFlow n a b c z.1 z.2) := by
  apply continuous_pi
  intro v
  change Continuous (fun z : ℝ × (Vertex n → ℝ) =>
    z.2 v +
      (if v = a then -(z.1 * min (z.2 a) (z.2 b)) else 0) +
      (if v = b then -(z.1 * min (z.2 a) (z.2 b)) else 0) +
      (if v = c then 2 * z.1 * min (z.2 a) (z.2 b) else 0))
  split_ifs <;> fun_prop


/-- Nonnegative barycentric coordinates remain nonnegative during the
candidate deformation for times in the unit interval. -/
theorem edgeTriangleFlow_nonneg
    (n : ℕ) (a b c : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (w : Vertex n → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∀ v, 0 ≤ edgeTriangleFlow n a b c t w v := by
  let m : ℝ := min (w a) (w b)
  have hm0 : 0 ≤ m := le_min (hw a) (hw b)
  have hma : m ≤ w a := min_le_left _ _
  have hmb : m ≤ w b := min_le_right _ _
  have htm : t * m ≤ m := by
    have hh : 0 ≤ (1 - t) * m :=
      mul_nonneg (sub_nonneg.mpr ht1) hm0
    nlinarith
  intro v
  by_cases hva : v = a
  · subst v
    have hpos : 0 ≤ w a - t * m := by linarith
    simpa [edgeTriangleFlow, m, hab, hac, sub_eq_add_neg] using hpos
  · by_cases hvb : v = b
    · subst v
      have hpos : 0 ≤ w b - t * m := by linarith
      simpa [edgeTriangleFlow, m, hab.symm, hbc, sub_eq_add_neg] using hpos
    · by_cases hvc : v = c
      · subst v
        have hpos : 0 ≤ w c + 2 * t * m := by
          nlinarith [hw c, mul_nonneg ht0 hm0]
        simpa [edgeTriangleFlow, m, hac.symm, hbc.symm] using hpos
      · simpa [edgeTriangleFlow, hva, hvb, hvc] using hw v

/-- The proposed straight-line deformation preserves the two numerical
conditions defining a barycentric probability vector. -/
theorem edgeTriangleFlow_isBarycentric
    (n : ℕ) (a b c : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (w : Vertex n → ℝ) (hw : IsBarycentric n w) :
    IsBarycentric n (edgeTriangleFlow n a b c t w) := by
  refine ⟨?_, ?_⟩
  · exact edgeTriangleFlow_nonneg n a b c hab hac hbc t ht0 ht1 w hw.1
  · calc
      (∑ v, edgeTriangleFlow n a b c t w v) =
          ∑ v, w v := edgeTriangleFlow_sum n a b c t w
      _ = 1 := hw.2

/-- Vanishing at the first endpoint fixes the point provided the
second endpoint's weight is nonnegative. -/
theorem edgeTriangleFlow_fixed_of_left_zero
    (n : ℕ) (a b c : Vertex n)
    (t : ℝ) (w : Vertex n → ℝ)
    (ha : w a = 0) (hb : 0 ≤ w b) :
    edgeTriangleFlow n a b c t w = w := by
  apply edgeTriangleFlow_fixed
  simp [ha, min_eq_left hb]

/-- The analogous fixed-point statement at the other endpoint. -/
theorem edgeTriangleFlow_fixed_of_right_zero
    (n : ℕ) (a b c : Vertex n)
    (t : ℝ) (w : Vertex n → ℝ)
    (ha : 0 ≤ w a) (hb : w b = 0) :
    edgeTriangleFlow n a b c t w = w := by
  apply edgeTriangleFlow_fixed
  simp [hb, min_eq_right ha]

/-!
The next mathematical milestone is a theorem that a free edge-triangle
pair induces a *continuous strong deformation retract* on these spaces.
Once that theorem is established, it can be iterated along
`fifthStage_dual_to_graph_chain`. A separate spanning-tree contraction
will then be needed to identify the final graph with a bouquet.
No homotopy equivalence has been asserted merely from edge counts.
-/

#check barycentricRealization
#check RealizedComplex
#check barycentricVertex_mem_realization
#check barycentricSupport_nonempty
#check mem_collapsed_realization_iff
#check free_pair_support_cases
#check final_realization_support_card_le_two
#check final_edge_segment_mem_realization
#check terminalRealization
#check terminalEdgePath_continuous
#check terminalEdgePath_start
#check terminalEdgePath_finish
#check edgeTriangleFlow_zero
#check edgeTriangleFlow_fixed
#check edgeTriangleFlow_sum
#check edgeTriangleFlow_continuous
#check edgeTriangleFlow_nonneg
#check edgeTriangleFlow_isBarycentric
#check edgeTriangleFlow_fixed_of_left_zero
#check edgeTriangleFlow_fixed_of_right_zero

#print axioms final_realization_support_card_le_two
#print axioms free_pair_support_cases
#print axioms final_edge_segment_mem_realization

end MobiusTopology
