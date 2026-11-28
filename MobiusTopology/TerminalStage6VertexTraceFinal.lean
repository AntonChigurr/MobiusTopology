import MobiusTopology.TerminalStage6SeamsProof

/-!
# Stage 6: universal path-clock normalization and final closed-cover assembly

Instead of proving an equality between a `min`/`max`-clock and the two nested
`Homotopy.trans` clocks, use a clock BUILT FROM THE SAME PATH CONCATENATIONS.
The frame / moving-whisker / relative-homotopy decomposition has endpoint
tracks (refl ++ p ++ refl) and (refl ++ q ++ refl). Mapping the corresponding
unit-interval clock along p or q gives exactly these paths pointwise by Path.trans_apply.

This file attempts a constructive discharge of all geometric seams without
postulating `TerminalStage6Seams` or `TerminalStage6VertexTraces`.
Compilation against the target Lean/Mathlib project is required; this is a candidate repair.
-/

namespace MobiusTopology

private abbrev TraceI := Set.Icc (0 : ℝ) 1

/-! ## Generic lemmas: evaluation at a point commutes with trans. -/

theorem terminalStage6_evalAt_trans
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g h : C(X, Y)} (F : f.Homotopy g) (G : g.Homotopy h)
    (x : X) :
    (F.trans G).evalAt x = (F.evalAt x).trans (G.evalAt x) := by
  apply Path.ext
  funext t
  rw [ContinuousMap.Homotopy.evalAt_apply,
      ContinuousMap.Homotopy.trans_apply,
      Path.trans_apply]
  split_ifs <;> simp only [ContinuousMap.Homotopy.evalAt_apply]

/-! All boundary computations are pointwise.  Comparing entire `Path`s
was incorrect here: `evalAt` remembers the *definitional* endpoints of
the underlying continuous maps, which need not be definitionally equal
to the named endpoints `r`, `a`, and `b`. -/

/-- The left side of a relative path homotopy stays at its source. -/
theorem terminalStage6_rel_left
    {X : Type*} [TopologicalSpace X] {r a : X}
    {p q : Path r a} (H : p.Homotopy q) (t : TraceI) :
    (H.toHomotopy).evalAt (0 : TraceI) t = r := by
  rw [ContinuousMap.Homotopy.evalAt_apply]
  exact H.source t

/-- The right side of a relative path homotopy stays at its target. -/
theorem terminalStage6_rel_right
    {X : Type*} [TopologicalSpace X] {r a : X}
    {p q : Path r a} (H : p.Homotopy q) (t : TraceI) :
    (H.toHomotopy).evalAt (1 : TraceI) t = a := by
  rw [ContinuousMap.Homotopy.evalAt_apply]
  exact H.target t

/-- The moving-whisker square traces the first route on its left. -/
theorem terminalStage6_moving_left_evalAt
    {X : Type*} [TopologicalSpace X] {r a b : X}
    (p : Path r a) (m : Path r r) (q : Path r b) (t : TraceI) :
    (terminalUniversalMovingWhiskersHomotopy p m q).evalAt (0 : TraceI) t = p t := by
  rw [ContinuousMap.Homotopy.evalAt_apply]
  exact terminalUniversalMovingWhiskers_left p m q t

/-- The moving-whisker square traces the second route on its right. -/
theorem terminalStage6_moving_right_evalAt
    {X : Type*} [TopologicalSpace X] {r a b : X}
    (p : Path r a) (m : Path r r) (q : Path r b) (t : TraceI) :
    (terminalUniversalMovingWhiskersHomotopy p m q).evalAt (1 : TraceI) t = q t := by
  rw [ContinuousMap.Homotopy.evalAt_apply]
  exact terminalUniversalMovingWhiskers_right p m q t

/-- Pointwise left boundary of the full homotopy, including the
preparation and relative-endpoint phases. -/
theorem terminalStage6_universal_left_evalAt
    {X : Type*} [TopologicalSpace X] {r a b : X}
    (p : Path r a) (m : Path r r) (q : Path r b)
    (edge : Path a b)
    (h : ((p.symm.trans m).trans q).Homotopy edge)
    (t : TraceI) :
    (terminalUniversalEdgeHomotopy p m q edge h).evalAt (0 : TraceI) t =
      (((Path.refl r).trans p).trans (Path.refl a)) t := by
  change
    (((terminalUniversalFrameHomotopy m).toHomotopy.trans
      (terminalUniversalMovingWhiskersHomotopy p m q)).trans
      h.toHomotopy).evalAt (0 : TraceI) t = _
  rw [terminalStage6_evalAt_trans, terminalStage6_evalAt_trans]
  simp only [Path.trans_apply]
  split_ifs
  · rw [ContinuousMap.Homotopy.evalAt_apply]
    exact (terminalUniversalFrameHomotopy m).source _
  · exact terminalStage6_moving_left_evalAt p m q _
  · exact terminalStage6_rel_left h _

/-- Pointwise right boundary, analogously. -/
theorem terminalStage6_universal_right_evalAt
    {X : Type*} [TopologicalSpace X] {r a b : X}
    (p : Path r a) (m : Path r r) (q : Path r b)
    (edge : Path a b)
    (h : ((p.symm.trans m).trans q).Homotopy edge)
    (t : TraceI) :
    (terminalUniversalEdgeHomotopy p m q edge h).evalAt (1 : TraceI) t =
      (((Path.refl r).trans q).trans (Path.refl b)) t := by
  change
    (((terminalUniversalFrameHomotopy m).toHomotopy.trans
      (terminalUniversalMovingWhiskersHomotopy p m q)).trans
      h.toHomotopy).evalAt (1 : TraceI) t = _
  rw [terminalStage6_evalAt_trans, terminalStage6_evalAt_trans]
  simp only [Path.trans_apply]
  split_ifs
  · rw [ContinuousMap.Homotopy.evalAt_apply]
    exact (terminalUniversalFrameHomotopy m).target _
  · exact terminalStage6_moving_right_evalAt p m q _
  · exact terminalStage6_rel_right h _

/-! ## Clock as a path, not an explicit min/max expression. -/

/-- Identity traversal of the unit interval as a path. -/
def terminalStage6IntervalIdPath : Path (0 : TraceI) (1 : TraceI) where
  toFun := id
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

/-- The EXACT time schedule of two nested `Homotopy.trans`:
stationary, ordinary time, stationary. -/
noncomputable def terminalStage6TraceClockPath : Path (0 : TraceI) (1 : TraceI) :=
  ((Path.refl (0 : TraceI)).trans terminalStage6IntervalIdPath).trans
    (Path.refl (1 : TraceI))

noncomputable def terminalStage6TraceClock : C(TraceI, TraceI) :=
  terminalStage6TraceClockPath.toContinuousMap

theorem terminalStage6TraceClock_zero : terminalStage6TraceClock 0 = 0 :=
  terminalStage6TraceClockPath.source

theorem terminalStage6TraceClock_one : terminalStage6TraceClock 1 = 1 :=
  terminalStage6TraceClockPath.target

/-- Pointwise identity: the clock uses the exact same nested binary
path concatenation that the full homotopy uses.  The only simplifications
needed are the beginning and end of p. -/
theorem terminalStage6TraceClock_apply
    {X : Type*} [TopologicalSpace X] {r a : X}
    (p : Path r a) (t : TraceI) :
    p (terminalStage6TraceClock t) =
      (((Path.refl r).trans p).trans (Path.refl a)) t := by
  change p (((Path.refl (0 : TraceI)).trans terminalStage6IntervalIdPath).trans
    (Path.refl (1 : TraceI)) t) =
      (((Path.refl r).trans p).trans (Path.refl a)) t
  simp only [Path.trans_apply]
  split_ifs <;> simp [terminalStage6IntervalIdPath, p.source, p.target]

/-- Universal computation of the full square at its LEFT endpoint. -/
theorem terminalStage6_universal_left_clock
    {X : Type*} [TopologicalSpace X] {r a b : X}
    (p : Path r a) (m : Path r r) (q : Path r b)
    (edge : Path a b)
    (h : ((p.symm.trans m).trans q).Homotopy edge)
    (t : TraceI) :
    terminalUniversalEdgeHomotopy p m q edge h (t, 0) =
      p (terminalStage6TraceClock t) := by
  calc
    terminalUniversalEdgeHomotopy p m q edge h (t, 0) =
        ((terminalUniversalEdgeHomotopy p m q edge h).evalAt 0) t :=
      (ContinuousMap.Homotopy.evalAt_apply _ 0 t).symm
    _ = (((Path.refl r).trans p).trans (Path.refl a)) t := by
      exact terminalStage6_universal_left_evalAt p m q edge h t
    _ = p (terminalStage6TraceClock t) :=
      (terminalStage6TraceClock_apply p t).symm

/-- Universal computation at the RIGHT endpoint. -/
theorem terminalStage6_universal_right_clock
    {X : Type*} [TopologicalSpace X] {r a b : X}
    (p : Path r a) (m : Path r r) (q : Path r b)
    (edge : Path a b)
    (h : ((p.symm.trans m).trans q).Homotopy edge)
    (t : TraceI) :
    terminalUniversalEdgeHomotopy p m q edge h (t, 1) =
      q (terminalStage6TraceClock t) := by
  calc
    terminalUniversalEdgeHomotopy p m q edge h (t, 1) =
        ((terminalUniversalEdgeHomotopy p m q edge h).evalAt 1) t :=
      (ContinuousMap.Homotopy.evalAt_apply _ 1 t).symm
    _ = (((Path.refl r).trans q).trans (Path.refl b)) t := by
      exact terminalStage6_universal_right_evalAt p m q edge h t
    _ = q (terminalStage6TraceClock t) :=
      (terminalStage6TraceClock_apply q t).symm

/-! ## Specialize to the finite Möbius graph. -/

/-- Free-square boundary at the first vertex, including all phases. -/
theorem terminalStage6FreeNonTreeSquare_first_clock
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn)
    (t : TraceI) :
    terminalStage6FreeNonTreeSquare n hn e (t, 0) =
      terminalCoherentIncludedVertexRoute n hn
        (coverEdgeFirst n hn e) (terminalStage6TraceClock t) := by
  unfold terminalStage6FreeNonTreeSquare terminalStage6FreeNonTreeHomotopy
  exact terminalStage6_universal_left_clock _ _ _ _ _ t

/-- Free-square boundary at the second vertex. -/
theorem terminalStage6FreeNonTreeSquare_second_clock
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn)
    (t : TraceI) :
    terminalStage6FreeNonTreeSquare n hn e (t, 1) =
      terminalCoherentIncludedVertexRoute n hn
        (coverEdgeSecond n hn e) (terminalStage6TraceClock t) := by
  unfold terminalStage6FreeNonTreeSquare terminalStage6FreeNonTreeHomotopy
  exact terminalStage6_universal_right_clock _ _ _ _ _ t

/-! ## A tree patch with exactly the same universal path clock. -/

noncomputable def terminalStage6PathSyncedTreeCellPrism
    (n : ℕ) (hn : n ≥ 4) :
    C({z : TraceI × terminalRealization n hn //
      z ∈ terminalGraphCellPrism n hn none}, terminalRealization n hn) := by
  let P := {z : TraceI × terminalRealization n hn //
    z ∈ terminalGraphCellPrism n hn none}
  let clocked : P → P :=
    fun z => ⟨(terminalStage6TraceClock z.1.1, z.1.2), z.2⟩
  have ht : Continuous (fun z : P => terminalStage6TraceClock z.1.1) :=
    terminalStage6TraceClock.continuous.comp
      (continuous_fst.comp continuous_subtype_val)
  have hx : Continuous (fun z : P => z.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hc : Continuous clocked := by
    change Continuous (fun z : P =>
      (⟨(terminalStage6TraceClock z.1.1, z.1.2), z.2⟩ : P))
    apply Continuous.subtype_mk
    exact ht.prodMk hx
  exact (terminalSecondTreeCellPrism n hn).comp ⟨clocked, hc⟩

theorem terminalStage6PathSyncedTreeCellPrism_zero
    (n : ℕ) (hn : n ≥ 4) (x : terminalRealization n hn)
    (hx : x ∈ terminalTreeCarrier n hn) :
    terminalStage6PathSyncedTreeCellPrism n hn ⟨(0, x), hx⟩ =
      terminalTreeSecondComposite n hn x := by
  change terminalSecondTreeCellPrism n hn
    ⟨(terminalStage6TraceClock 0, x), hx⟩ = _
  rw [terminalStage6TraceClock_zero]
  exact terminalSecondTreeCellPrism_zero n hn x hx

theorem terminalStage6PathSyncedTreeCellPrism_one
    (n : ℕ) (hn : n ≥ 4) (x : terminalRealization n hn)
    (hx : x ∈ terminalTreeCarrier n hn) :
    terminalStage6PathSyncedTreeCellPrism n hn ⟨(1, x), hx⟩ = x := by
  change terminalSecondTreeCellPrism n hn
    ⟨(terminalStage6TraceClock 1, x), hx⟩ = _
  rw [terminalStage6TraceClock_one]
  exact terminalSecondTreeCellPrism_one n hn x hx

/-- The carrier inverse sends a realized graph vertex back to the
corresponding tree vertex exactly. -/
theorem terminalStage6_carrier_inverse_vertex
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n)
    (ha : terminalVertex n hn a ∈ terminalTreeCarrier n hn) :
    terminalTreeCarrierToTree n hn ⟨terminalVertex n hn a, ha⟩ =
      terminalTreeVertex n hn a := by
  apply Subtype.ext
  rfl

/-- A vertex of the spanning tree follows precisely the selected
coherent vertex route with the universal time clock. -/
theorem terminalStage6_pathSyncedTree_at_vertex
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) (t : TraceI)
    (ha : terminalVertex n hn a ∈ terminalTreeCarrier n hn) :
    terminalStage6PathSyncedTreeCellPrism n hn
      ⟨(t, terminalVertex n hn a), ha⟩ =
      terminalCoherentIncludedVertexRoute n hn a (terminalStage6TraceClock t) := by
  change terminalCoherentTreePrism n hn
    (terminalStage6TraceClock t,
      terminalTreeCarrierToTree n hn ⟨terminalVertex n hn a, ha⟩) = _
  rw [terminalStage6_carrier_inverse_vertex n hn a ha]
  exact (terminalCoherentIncludedVertexRoute_prism n hn a
    (terminalStage6TraceClock t)).symm

/-- Exact seam at the source of every non-tree edge.
We compare subtype points by their underlying points, *not* by rewriting
in dependent proofs of carrier membership. -/
theorem terminalStage6PathSyncedTree_first
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn)
    (t : TraceI) :
    terminalStage6FreeNonTreeSquare n hn e (t, (0 : TraceI)) =
      terminalStage6PathSyncedTreeCellPrism n hn
        ⟨(t, terminalNonTreeGeometricEdge n hn e (0 : TraceI)),
          terminalStage6_endpoint_in_tree n hn e (0 : TraceI) (Or.inl rfl)⟩ := by
  let a := coverEdgeFirst n hn e
  have hs : terminalNonTreeGeometricEdge n hn e (0 : TraceI) =
      terminalVertex n hn a :=
    (terminalNonTreeGeometricEdge n hn e).source
  have ha : terminalVertex n hn a ∈ terminalTreeCarrier n hn := by
    rw [← hs]
    exact terminalStage6_endpoint_in_tree n hn e (0 : TraceI) (Or.inl rfl)
  let P := {z : TraceI × terminalRealization n hn //
    z ∈ terminalGraphCellPrism n hn none}
  have hp :
      (⟨(t, terminalNonTreeGeometricEdge n hn e 0),
          terminalStage6_endpoint_in_tree n hn e 0 (Or.inl rfl)⟩ : P) =
      (⟨(t, terminalVertex n hn a), ha⟩ : P) := by
    apply Subtype.ext
    exact congrArg (fun x => (t, x)) hs
  rw [terminalStage6FreeNonTreeSquare_first_clock n hn e t]
  rw [hp]
  exact (terminalStage6_pathSyncedTree_at_vertex n hn a t ha).symm

/-- Exact seam at the target of every non-tree edge. -/
theorem terminalStage6PathSyncedTree_second
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn)
    (t : TraceI) :
    terminalStage6FreeNonTreeSquare n hn e (t, (1 : TraceI)) =
      terminalStage6PathSyncedTreeCellPrism n hn
        ⟨(t, terminalNonTreeGeometricEdge n hn e (1 : TraceI)),
          terminalStage6_endpoint_in_tree n hn e (1 : TraceI) (Or.inr rfl)⟩ := by
  let a := coverEdgeSecond n hn e
  have hs : terminalNonTreeGeometricEdge n hn e (1 : TraceI) =
      terminalVertex n hn a :=
    (terminalNonTreeGeometricEdge n hn e).target
  have ha : terminalVertex n hn a ∈ terminalTreeCarrier n hn := by
    rw [← hs]
    exact terminalStage6_endpoint_in_tree n hn e (1 : TraceI) (Or.inr rfl)
  let P := {z : TraceI × terminalRealization n hn //
    z ∈ terminalGraphCellPrism n hn none}
  have hp :
      (⟨(t, terminalNonTreeGeometricEdge n hn e 1),
          terminalStage6_endpoint_in_tree n hn e 1 (Or.inr rfl)⟩ : P) =
      (⟨(t, terminalVertex n hn a), ha⟩ : P) := by
    apply Subtype.ext
    exact congrArg (fun x => (t, x)) hs
  rw [terminalStage6FreeNonTreeSquare_second_clock n hn e t]
  rw [hp]
  exact (terminalStage6_pathSyncedTree_at_vertex n hn a t ha).symm

/-! ## Final closed-cover gluing: no seam hypotheses. -/

/-- Tree/edge intersections reduce to one of the two proven vertex
traces; all geometric information is inherited from the compiled
separation lemmas. -/
theorem terminalStage6PathTreeEdgeAgree
    (n : ℕ) (hn : n ≥ 4) :
    ∀ (e : terminalBouquetIndex n hn)
      (z : TraceI × terminalRealization n hn)
      (ht : z ∈ terminalGraphCellPrism n hn none)
      (he : z ∈ terminalGraphCellPrism n hn (some e)),
      terminalStage6PathSyncedTreeCellPrism n hn ⟨z, ht⟩ =
        terminalStage6CarrierSquare n hn e ⟨z, he⟩ := by
  intro e z ht he
  rcases z with ⟨t, x⟩
  change x ∈ terminalTreeCarrier n hn at ht
  change x ∈ Set.range (terminalNonTreeGeometricEdge n hn e) at he
  rcases he with ⟨s, hs⟩
  have htree : terminalNonTreeGeometricEdge n hn e s ∈
      terminalTreeCarrier n hn := by rw [hs]; exact ht
  rcases terminalStage6_edge_on_tree_is_endpoint n hn e s htree with h0 | h1
  · have hs0 : s = (0 : TraceI) := Subtype.ext h0
    subst s
    subst x
    calc
      terminalStage6PathSyncedTreeCellPrism n hn
          ⟨(t, terminalNonTreeGeometricEdge n hn e 0), ht⟩ =
          terminalStage6FreeNonTreeSquare n hn e (t, 0) :=
        (terminalStage6PathSyncedTree_first n hn e t).symm
      _ = terminalStage6CarrierSquare n hn e
          ⟨(t, terminalNonTreeGeometricEdge n hn e 0), ⟨0, rfl⟩⟩ :=
        (terminalStage6CarrierSquare_on_edge n hn e t 0).symm
  · have hs1 : s = (1 : TraceI) := Subtype.ext h1
    subst s
    subst x
    calc
      terminalStage6PathSyncedTreeCellPrism n hn
          ⟨(t, terminalNonTreeGeometricEdge n hn e 1), ht⟩ =
          terminalStage6FreeNonTreeSquare n hn e (t, 1) :=
        (terminalStage6PathSyncedTree_second n hn e t).symm
      _ = terminalStage6CarrierSquare n hn e
          ⟨(t, terminalNonTreeGeometricEdge n hn e 1), ⟨1, rfl⟩⟩ :=
        (terminalStage6CarrierSquare_on_edge n hn e t 1).symm

/-- Distinct non-tree cells can meet only on the tree, so agreement
follows from the already proved tree/edge seams. -/
theorem terminalStage6PathEdgeEdgeAgree
    (n : ℕ) (hn : n ≥ 4) :
    ∀ (e f : terminalBouquetIndex n hn)
      (z : TraceI × terminalRealization n hn)
      (he : z ∈ terminalGraphCellPrism n hn (some e))
      (hf : z ∈ terminalGraphCellPrism n hn (some f)),
      terminalStage6CarrierSquare n hn e ⟨z, he⟩ =
        terminalStage6CarrierSquare n hn f ⟨z, hf⟩ := by
  intro e f z he hf
  rcases terminalStage6_carrier_intersection_eq_or_tree n hn
    e f z.2 he hf with hef | htree
  · subst f
    rfl
  · have ht : z ∈ terminalGraphCellPrism n hn none := htree
    exact (terminalStage6PathTreeEdgeAgree n hn e z ht he).symm.trans
      (terminalStage6PathTreeEdgeAgree n hn f z ht hf)

/-- One closed cell patch for the tree and each edge, with no
postulated compatibility data. -/
noncomputable def terminalStage6PathAllPieces
    (n : ℕ) (hn : n ≥ 4) :
    ∀ i : terminalGraphCellIndex n hn,
      C({z : TraceI × terminalRealization n hn //
        z ∈ terminalGraphCellPrism n hn i}, terminalRealization n hn)
  | none => terminalStage6PathSyncedTreeCellPrism n hn
  | some e => terminalStage6CarrierSquare n hn e

theorem terminalStage6PathAllPieces_agree
    (n : ℕ) (hn : n ≥ 4) :
    ∀ i j (z : TraceI × terminalRealization n hn)
      (hi : z ∈ terminalGraphCellPrism n hn i)
      (hj : z ∈ terminalGraphCellPrism n hn j),
      terminalStage6PathAllPieces n hn i ⟨z, hi⟩ =
        terminalStage6PathAllPieces n hn j ⟨z, hj⟩ := by
  intro i j z hi hj
  cases i with
  | none =>
      cases j with
      | none => rfl
      | some e => exact terminalStage6PathTreeEdgeAgree n hn e z hi hj
  | some e =>
      cases j with
      | none => exact (terminalStage6PathTreeEdgeAgree n hn e z hj hi).symm
      | some f => exact terminalStage6PathEdgeEdgeAgree n hn e f z hi hj

theorem terminalStage6PathAllPieces_zero
    (n : ℕ) (hn : n ≥ 4) :
    ∀ i (x : terminalRealization n hn)
      (hx : x ∈ terminalGraphCellCarrier n hn i),
      terminalStage6PathAllPieces n hn i ⟨(0, x), hx⟩ =
        terminalTreeSecondComposite n hn x := by
  intro i x hx
  cases i with
  | none => exact terminalStage6PathSyncedTreeCellPrism_zero n hn x hx
  | some e => exact terminalStage6CarrierSquare_zero n hn e x hx

theorem terminalStage6PathAllPieces_one
    (n : ℕ) (hn : n ≥ 4) :
    ∀ i (x : terminalRealization n hn)
      (hx : x ∈ terminalGraphCellCarrier n hn i),
      terminalStage6PathAllPieces n hn i ⟨(1, x), hx⟩ = x := by
  intro i x hx
  cases i with
  | none => exact terminalStage6PathSyncedTreeCellPrism_one n hn x hx
  | some e => exact terminalStage6CarrierSquare_one n hn e x hx

/-- The promised second global homotopy, with NO seam premise. -/
noncomputable def terminalStage6SecondHomotopy_complete
    (n : ℕ) (hn : n ≥ 4) :
    (terminalTreeSecondComposite n hn).Homotopy
      (ContinuousMap.id (terminalRealization n hn)) :=
  terminalSecondGlobalHomotopy_of_cellPrisms n hn
    (terminalStage6PathAllPieces n hn)
    (terminalStage6PathAllPieces_agree n hn)
    (terminalStage6PathAllPieces_zero n hn)
    (terminalStage6PathAllPieces_one n hn)

/-- Final unconditional equivalence to the bouquet (provided Lean
accepts all of the preceding proofs). -/
noncomputable def terminalStage6HomotopyEquiv_complete
    (n : ℕ) (hn : n ≥ 4) :
    ContinuousMap.HomotopyEquiv
      (terminalRealization n hn) (terminalBouquetSpace n hn) :=
  terminalStage6_bouquetHomotopyEquiv_of_second n hn
    (terminalStage6_second_of_homotopy n hn
      (terminalStage6SecondHomotopy_complete n hn))

#check terminalStage6_evalAt_trans
#check terminalStage6TraceClock_apply
#check terminalStage6_universal_left_clock
#check terminalStage6_universal_right_clock
#check terminalStage6FreeNonTreeSquare_first_clock
#check terminalStage6FreeNonTreeSquare_second_clock
#check terminalStage6PathTreeEdgeAgree
#check terminalStage6PathEdgeEdgeAgree
#check terminalStage6PathAllPieces_agree
#check terminalStage6SecondHomotopy_complete
#check terminalStage6HomotopyEquiv_complete

#print axioms terminalStage6SecondHomotopy_complete
#print axioms terminalStage6HomotopyEquiv_complete

end MobiusTopology
