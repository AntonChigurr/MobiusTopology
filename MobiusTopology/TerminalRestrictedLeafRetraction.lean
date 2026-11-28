import MobiusTopology.TerminalLeafRetraction

/-!
# Stage 6: leaf removal after previous vertices have been pruned

The previous `TerminalLeafRetraction` only removes a pendant vertex of the
ORIGINAL spanning tree.  That cannot be iterated: a vertex that becomes a
leaf after earlier deletions need not have been a leaf originally.

We solve this by working in the closed subspace supported on an arbitrary
active set `S` and requiring leafhood *relative to that set*.  We prove
an actual strong deformation retract from the realization supported on `S`
to the realization supported on `S.erase v`.

This is a non-vacuous, reusable STEP of a genuine leaf-removal sequence.
A separate finite-tree combinatorial argument must construct a sequence
of relative leaves ending at a singleton, before contractibility of the
whole tree can be asserted.

No `sorry`, `admit`, user axioms or opaque declarations are used here.
-/

namespace MobiusTopology

/-- The geometric realization of the original tree restricted to vertices
in `S`.  It is a real topological subspace, not just an abstract graph. -/
abbrev terminalRestrictedTreeSpace
    (n : ℕ) (hn : n ≥ 4) (S : Finset (Vertex n)) : Type :=
  {w : terminalTreeRealization n hn //
    ∀ x : Vertex n, x ∉ S → w.1 x = 0}

/-- A leaf relative to the CURRENT active vertices.  It may have additional
neighbors in the original tree, but all such neighbors have already been
removed from the active set. -/
def TerminalRestrictedLeaf
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) (v u : Vertex n) : Prop :=
  v ∈ S ∧ u ∈ S ∧
  (fifthStageSpanningTree n hn).Adj v u ∧
  ∀ x : Vertex n, x ∈ S →
    (fifthStageSpanningTree n hn).Adj v x → x = u

/-- Coordinates of points in a restricted realization cannot be nonzero
outside the active vertex set. -/
theorem terminalRestricted_support_mem
    (n : ℕ) (hn : n ≥ 4) (S : Finset (Vertex n))
    (w : terminalRestrictedTreeSpace n hn S)
    (x : Vertex n)
    (hx : x ∈ barycentricSupport n w.1.1) : x ∈ S := by
  by_contra hxS
  exact (mem_barycentricSupport_iff n w.1.1 x).mp hx
    (w.2 x hxS)

/-- Two distinct positive coordinates of a point on a geometric tree
must correspond to adjacent vertices. This is a geometric-to-combinatorial
lemma, not an assumption about arbitrary coordinate pairs. -/
theorem terminalTree_support_adj
    (n : ℕ) (hn : n ≥ 4)
    (w : terminalTreeRealization n hn)
    (a b : Vertex n)
    (ha : a ∈ barycentricSupport n w.1)
    (hb : b ∈ barycentricSupport n w.1)
    (hab : a ≠ b) :
    (fifthStageSpanningTree n hn).Adj a b := by
  rcases w.2.2 with ⟨v, hv⟩ | ⟨v, u, hvu, hsubset⟩
  · have hav : a = v := by simpa using hv ha
    have hbv : b = v := by simpa using hv hb
    exact False.elim (hab (hav.trans hbv.symm))
  · have hav : a = v ∨ a = u := by simpa using hsubset ha
    have hbv : b = v ∨ b = u := by simpa using hsubset hb
    rcases hav with rfl | rfl
    · rcases hbv with rfl | rfl
      · exact False.elim (hab rfl)
      · exact hvu
    · rcases hbv with rfl | rfl
      · exact hvu.symm
      · exact False.elim (hab rfl)

/-- If the active leaf has nonzero weight, all nonzero barycentric
coordinates lie on its active pendant edge.  This is valid even if the
leaf has OTHER neighbors in the original (unpruned) spanning tree. -/
theorem terminalRestrictedLeaf_support_subset_pair
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) (v u : Vertex n)
    (hleaf : TerminalRestrictedLeaf n hn S v u)
    (w : terminalRestrictedTreeSpace n hn S)
    (hv : w.1.1 v ≠ 0) :
    ((barycentricSupport n w.1.1) : Set (Vertex n)) ⊆
      ({v, u} : Set (Vertex n)) := by
  intro x hx
  by_cases hxv : x = v
  · simp [hxv]
  have hxS : x ∈ S :=
    terminalRestricted_support_mem n hn S w x hx
  have hvmem : v ∈ barycentricSupport n w.1.1 :=
    (mem_barycentricSupport_iff n w.1.1 v).2 hv
  have hav : (fifthStageSpanningTree n hn).Adj v x :=
    terminalTree_support_adj n hn w.1 v x hvmem hx (Ne.symm hxv)
  have hxu : x = u := hleaf.2.2.2 x hxS hav
  simp [hxu]

/-- The affine leaf flow stays inside the actual tree and inside the
CURRENT active vertex set.  We do not demand that the leaf was pendant
in the original tree. -/
theorem terminalRestrictedLeaf_flow_mem_tree
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) (v u : Vertex n)
    (hleaf : TerminalRestrictedLeaf n hn S v u)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (w : terminalRestrictedTreeSpace n hn S) :
    terminalLeafFlow n v u t w.1.1 ∈
      barycentricRealization n (terminalTreeComplex n hn) := by
  have hvu : v ≠ u := hleaf.2.2.1.ne
  have hbar : IsBarycentric n (terminalLeafFlow n v u t w.1.1) :=
    terminalLeafFlow_isBarycentric n v u hvu t ht0 ht1 w.1.1 w.1.2.1
  refine ⟨hbar, ?_⟩
  by_cases hv : w.1.1 v = 0
  · rw [terminalLeafFlow_fixed n v u t w.1.1 hv]
    exact w.1.2.2
  have hs : ((barycentricSupport n w.1.1) : Set (Vertex n)) ⊆
      ({v, u} : Set (Vertex n)) :=
    terminalRestrictedLeaf_support_subset_pair n hn S v u hleaf w hv
  have hs' := terminalLeafFlow_support_subset_pair n v u t w.1.1 hs
  apply (terminalTreeComplex n hn).downward_closed
    ({v, u} : Set (Vertex n))
    ((barycentricSupport n (terminalLeafFlow n v u t w.1.1)) : Set (Vertex n))
  · exact hs'
  · exact terminalTreeComplex_edge n hn v u hleaf.2.2.1

/-- Zero coordinates stay zero outside the active vertex set during
an admissible leaf flow. -/
theorem terminalRestrictedLeaf_flow_mem_active
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) (v u : Vertex n)
    (hleaf : TerminalRestrictedLeaf n hn S v u)
    (t : ℝ) (w : terminalRestrictedTreeSpace n hn S) :
    ∀ x : Vertex n, x ∉ S →
      terminalLeafFlow n v u t w.1.1 x = 0 := by
  intro x hxS
  have hxv : x ≠ v := by
    intro h
    subst x
    exact hxS hleaf.1
  have hxu : x ≠ u := by
    intro h
    subst x
    exact hxS hleaf.2.1
  rw [terminalLeafFlow_apply_outside n v u x hxv hxu]
  exact w.2 x hxS

/-- At the end of the flow, the weight of the deleted leaf vanishes,
and all other coordinates outside `S.erase v` were already zero. -/
theorem terminalRestrictedLeaf_flow_mem_erased
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) (v u : Vertex n)
    (hleaf : TerminalRestrictedLeaf n hn S v u)
    (w : terminalRestrictedTreeSpace n hn S) :
    ∀ x : Vertex n, x ∉ S.erase v →
      terminalLeafFlow n v u 1 w.1.1 x = 0 := by
  intro x hx
  by_cases hxv : x = v
  · subst x
    exact terminalLeafFlow_one_leaf_zero n v u hleaf.2.2.1.ne w.1.1
  have hxS : x ∉ S := by
    intro hxS
    exact hx (Finset.mem_erase.mpr ⟨hxv, hxS⟩)
  exact terminalRestrictedLeaf_flow_mem_active n hn S v u hleaf 1 w x hxS

/-- Continuous inclusion from the tree supported on `S.erase v` into
that supported on `S`. -/
def terminalRestrictedLeafInclusion
    (n : ℕ) (hn : n ≥ 4) (S : Finset (Vertex n)) (v : Vertex n) :
    terminalRestrictedTreeSpace n hn (S.erase v) →
      terminalRestrictedTreeSpace n hn S :=
  fun y => ⟨y.1, by
    intro x hxS
    apply y.2 x
    intro hxErase
    exact hxS ((Finset.mem_erase.mp hxErase).2)⟩

theorem terminalRestrictedLeafInclusion_continuous
    (n : ℕ) (hn : n ≥ 4) (S : Finset (Vertex n)) (v : Vertex n) :
    Continuous (terminalRestrictedLeafInclusion n hn S v) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val

/-- The endpoint is an actual point of the newly restricted tree. -/
def terminalRestrictedLeafRetraction
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) (v u : Vertex n)
    (hleaf : TerminalRestrictedLeaf n hn S v u) :
    terminalRestrictedTreeSpace n hn S →
      terminalRestrictedTreeSpace n hn (S.erase v) :=
  fun w =>
    ⟨⟨terminalLeafFlow n v u 1 w.1.1,
       terminalRestrictedLeaf_flow_mem_tree n hn S v u hleaf
         1 (by norm_num) (by norm_num) w⟩,
     terminalRestrictedLeaf_flow_mem_erased n hn S v u hleaf w⟩

theorem terminalRestrictedLeafRetraction_continuous
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) (v u : Vertex n)
    (hleaf : TerminalRestrictedLeaf n hn S v u) :
    Continuous (terminalRestrictedLeafRetraction n hn S v u hleaf) := by
  unfold terminalRestrictedLeafRetraction
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have hargs : Continuous
      (fun w : terminalRestrictedTreeSpace n hn S =>
        ((1 : ℝ), (w.1.1 : Vertex n → ℝ))) := by
    fun_prop
  exact (terminalLeafFlow_continuous n v u).comp hargs

/-- The entire homotopy is valued in the currently active tree,
not just in the old unpruned tree. -/
def terminalRestrictedLeafDeformation
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) (v u : Vertex n)
    (hleaf : TerminalRestrictedLeaf n hn S v u) :
    Set.Icc (0 : ℝ) 1 × terminalRestrictedTreeSpace n hn S →
      terminalRestrictedTreeSpace n hn S :=
  fun z =>
    ⟨⟨terminalLeafFlow n v u (z.1 : ℝ) z.2.1.1,
       terminalRestrictedLeaf_flow_mem_tree n hn S v u hleaf
         (z.1 : ℝ) z.1.property.1 z.1.property.2 z.2⟩,
     terminalRestrictedLeaf_flow_mem_active n hn S v u hleaf
       (z.1 : ℝ) z.2⟩

theorem terminalRestrictedLeafDeformation_continuous
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) (v u : Vertex n)
    (hleaf : TerminalRestrictedLeaf n hn S v u) :
    Continuous (terminalRestrictedLeafDeformation n hn S v u hleaf) := by
  unfold terminalRestrictedLeafDeformation
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have hargs : Continuous
      (fun z : Set.Icc (0 : ℝ) 1 × terminalRestrictedTreeSpace n hn S =>
        ((z.1 : ℝ), (z.2.1.1 : Vertex n → ℝ))) := by
    fun_prop
  exact (terminalLeafFlow_continuous n v u).comp hargs

/-- **Genuine strong deformation retraction of the CURRENT pruned tree**.
This is the generalization required to iterate leaf removals. -/
noncomputable def terminalRestrictedLeafStrongDeformation
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) (v u : Vertex n)
    (hleaf : TerminalRestrictedLeaf n hn S v u) :
    StrongDeformationCertificate
      (terminalRestrictedTreeSpace n hn S)
      (terminalRestrictedTreeSpace n hn (S.erase v)) where
  inclusion := terminalRestrictedLeafInclusion n hn S v
  retraction := terminalRestrictedLeafRetraction n hn S v u hleaf
  homotopy := terminalRestrictedLeafDeformation n hn S v u hleaf
  inclusion_continuous := terminalRestrictedLeafInclusion_continuous n hn S v
  retraction_continuous :=
    terminalRestrictedLeafRetraction_continuous n hn S v u hleaf
  homotopy_continuous :=
    terminalRestrictedLeafDeformation_continuous n hn S v u hleaf
  retract_left_inverse := by
    intro y
    apply Subtype.ext
    apply Subtype.ext
    change terminalLeafFlow n v u 1 y.1.1 = y.1.1
    apply terminalLeafFlow_fixed
    exact y.2 v (by simp)
  homotopy_at_zero := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    change terminalLeafFlow n v u 0 x.1.1 = x.1.1
    exact terminalLeafFlow_zero n v u x.1.1
  homotopy_at_one := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    rfl
  homotopy_fixed := by
    intro t y
    apply Subtype.ext
    apply Subtype.ext
    change terminalLeafFlow n v u (t : ℝ) y.1.1 = y.1.1
    apply terminalLeafFlow_fixed
    exact y.2 v (by simp)

/-- The relative-leaf step gives a Mathlib homotopy equivalence. -/
noncomputable def terminalRestrictedLeafHomotopyEquiv
    (n : ℕ) (hn : n ≥ 4)
    (S : Finset (Vertex n)) (v u : Vertex n)
    (hleaf : TerminalRestrictedLeaf n hn S v u) :
    ContinuousMap.HomotopyEquiv
      (terminalRestrictedTreeSpace n hn S)
      (terminalRestrictedTreeSpace n hn (S.erase v)) :=
  (terminalRestrictedLeafStrongDeformation n hn S v u hleaf).toHomotopyEquiv

/-! ## Finite composition of correctly certified pruning steps -/

/-- One valid deletion from the CURRENT active vertex set. -/
def TerminalPruningStep
    (n : ℕ) (hn : n ≥ 4)
    (S T : Finset (Vertex n)) : Prop :=
  ∃ v u : Vertex n,
    TerminalRestrictedLeaf n hn S v u ∧ T = S.erase v

/-- A single admissible deletion already gives a full Mathlib homotopy
equivalence between the corresponding *actual* subspaces. -/
theorem terminalPruningStep_hasHomotopyEquiv
    (n : ℕ) (hn : n ≥ 4)
    (S T : Finset (Vertex n))
    (h : TerminalPruningStep n hn S T) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (terminalRestrictedTreeSpace n hn S)
      (terminalRestrictedTreeSpace n hn T)) := by
  rcases h with ⟨v, u, hleaf, rfl⟩
  exact ⟨terminalRestrictedLeafHomotopyEquiv n hn S v u hleaf⟩

/-- Every genuine finite chain of admissible deletions gives a homotopy
equivalence. No claimed chain is postulated here: it must be constructed
separately from the actual spanning tree. -/
theorem terminalPruningChain_hasHomotopyEquiv
    (n : ℕ) (hn : n ≥ 4)
    (S T : Finset (Vertex n))
    (h : Relation.ReflTransGen (TerminalPruningStep n hn) S T) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (terminalRestrictedTreeSpace n hn S)
      (terminalRestrictedTreeSpace n hn T)) := by
  induction h with
  | refl =>
      exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  | tail _ hstep ih =>
      obtain ⟨e⟩ := ih
      obtain ⟨f⟩ := terminalPruningStep_hasHomotopyEquiv n hn _ _ hstep
      exact ⟨e.trans f⟩

/-- Restricting to all ambient vertices does not change the tree space:
this is an actual homeomorphism. -/
def terminalRestrictedUnivHomeomorph
    (n : ℕ) (hn : n ≥ 4) :
    terminalRestrictedTreeSpace n hn Finset.univ ≃ₜ
      terminalTreeRealization n hn where
  toFun := Subtype.val
  invFun := fun w => ⟨w, by simp⟩
  left_inv := by intro w; rfl
  right_inv := by intro w; rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_id

#check terminalRestrictedLeaf_support_subset_pair
#check terminalRestrictedLeaf_flow_mem_tree
#check terminalRestrictedLeaf_flow_mem_erased
#check terminalRestrictedLeafStrongDeformation
#check terminalRestrictedLeafHomotopyEquiv
#check terminalPruningChain_hasHomotopyEquiv
#check terminalRestrictedUnivHomeomorph

#print axioms terminalRestrictedLeaf_flow_mem_tree
#print axioms terminalRestrictedLeafStrongDeformation
#print axioms terminalRestrictedLeafHomotopyEquiv
#print axioms terminalPruningChain_hasHomotopyEquiv

end MobiusTopology
