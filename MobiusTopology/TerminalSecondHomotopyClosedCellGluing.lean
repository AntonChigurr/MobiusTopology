import MobiusTopology.TerminalSecondHomotopyCoherentTreeTracks
import Mathlib.Topology.LocallyFinite

/-!
# Stage 6: a verified closed-cell gluing mechanism for s ∘ q ~ id

The actual terminal graph is covered by one CLOSED spanning-tree carrier
and finitely many CLOSED non-tree edge carriers.  We prove:

* each cell is closed;
* these cells cover the whole graph;
* their prisms (time interval times each cell) are closed and cover
  the whole homotopy domain;
* compatible continuous maps on the cell prisms glue to ONE continuous
  map on the entire time-by-graph product;
* if those patches have the required end maps, they assemble into a
  real `ContinuousMap.Homotopy` of the SECOND composite to the identity.

We additionally build the actual tree-carrier inverse and the REAL
continuous tree prism patch.  Its boundaries are checked against s ∘ q
and id, rather than being postulated.

What remains: produce the matching continuous square on each non-tree
edge and prove that these squares agree with the tree patch where
carriers intersect.  These are NOT assumed as axioms here.

No sorry, admit, or new axioms.
-/

namespace MobiusTopology

/-- The finite index set of closed cells: the spanning tree is `none`,
    while `some e` is the closed arc corresponding to non-tree edge e. -/
abbrev terminalGraphCellIndex (n : ℕ) (hn : n ≥ 4) :=
  Option (terminalBouquetIndex n hn)

/-- Concrete closed carriers of the actual graph. -/
noncomputable def terminalGraphCellCarrier (n : ℕ) (hn : n ≥ 4) :
    terminalGraphCellIndex n hn → Set (terminalRealization n hn) := by
  classical
  exact fun
  | none => terminalTreeCarrier n hn
  | some e => Set.range (terminalNonTreeGeometricEdge n hn e)

/-- Non-tree edge arcs are closed, since their domains are compact
    intervals and the barycentric realization is Hausdorff. -/
theorem terminalNonTreeGeometricEdge_range_isClosed
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn) :
    IsClosed (Set.range (terminalNonTreeGeometricEdge n hn e)) := by
  have hc : IsCompact
      ((terminalNonTreeGeometricEdge n hn e) '' Set.univ) :=
    isCompact_univ.image (terminalNonTreeGeometricEdge n hn e).continuous
  have hclosed : IsClosed
      ((terminalNonTreeGeometricEdge n hn e) '' Set.univ) := hc.isClosed
  simpa only [Set.image_univ] using hclosed

/-- Every chosen cell is closed in the ambient graph. -/
theorem terminalGraphCellCarrier_isClosed
    (n : ℕ) (hn : n ≥ 4) (i : terminalGraphCellIndex n hn) :
    IsClosed (terminalGraphCellCarrier n hn i) := by
  cases i with
  | none => exact terminalTreeCarrier_isClosed n hn
  | some e => exact terminalNonTreeGeometricEdge_range_isClosed n hn e

/-- The closed tree and the closed non-tree edge arcs cover the
    COMPLETE graph, with no omitted barycentric points. -/
theorem terminalGraphCellCarrier_cover
    (n : ℕ) (hn : n ≥ 4) :
    (⋃ i : terminalGraphCellIndex n hn,
      terminalGraphCellCarrier n hn i) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  rcases terminalGraph_tree_or_nonTreeEdge_cover n hn x with
    hx | ⟨e, t, ht⟩
  · exact Set.mem_iUnion.mpr ⟨none, hx⟩
  · apply Set.mem_iUnion.mpr
    refine ⟨some e, ?_⟩
    change x ∈ Set.range (terminalNonTreeGeometricEdge n hn e)
    exact ⟨t, ht.symm⟩

/-- The time-by-cell prism of a single geometric cell. -/
def terminalGraphCellPrism (n : ℕ) (hn : n ≥ 4)
    (i : terminalGraphCellIndex n hn) :
    Set ((Set.Icc (0 : ℝ) 1) × terminalRealization n hn) :=
  {z | z.2 ∈ terminalGraphCellCarrier n hn i}

/-- Each time-by-cell prism is closed in the full homotopy domain. -/
theorem terminalGraphCellPrism_isClosed
    (n : ℕ) (hn : n ≥ 4) (i : terminalGraphCellIndex n hn) :
    IsClosed (terminalGraphCellPrism n hn i) := by
  exact (terminalGraphCellCarrier_isClosed n hn i).preimage continuous_snd

/-- Finitely many time-by-cell prisms cover the entire square over
    the graph, including all points of the spanning tree. -/
theorem terminalGraphCellPrism_cover
    (n : ℕ) (hn : n ≥ 4) :
    (⋃ i : terminalGraphCellIndex n hn,
      terminalGraphCellPrism n hn i) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  have hz : z.2 ∈ ⋃ i : terminalGraphCellIndex n hn,
      terminalGraphCellCarrier n hn i := by
    rw [terminalGraphCellCarrier_cover n hn]
    trivial
  rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-! The next lemma is a self-contained, reusable gluing constructor.
It does not assume a pre-existing global map.  Compatibility is
required only at genuine intersections of the finite closed cover. -/

private noncomputable def terminalFiniteClosedCoverSelect
    {X : Type*} [TopologicalSpace X]
    {ι : Type*} (S : ι → Set X)
    (hcover : ⋃ i, S i = Set.univ) (x : X) :
    {i : ι // x ∈ S i} := by
  classical
  have hmem : x ∈ ⋃ i, S i := by rw [hcover]; trivial
  let i := Classical.choose (Set.mem_iUnion.mp hmem)
  have hi : x ∈ S i := Classical.choose_spec (Set.mem_iUnion.mp hmem)
  exact ⟨i, hi⟩

private noncomputable def terminalFiniteClosedCoverRaw
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} (S : ι → Set X)
    (hcover : ⋃ i, S i = Set.univ)
    (pieces : ∀ i, C({x : X // x ∈ S i}, Y)) : X → Y :=
  fun x =>
    let k := terminalFiniteClosedCoverSelect S hcover x
    pieces k.1 ⟨x, k.2⟩

/-- Values of the chosen global function agree with ANY patch whose
    carrier contains the point.  All dependence on the noncomputable
    choice disappears from the mathematical result. -/
theorem terminalFiniteClosedCoverRaw_apply
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} (S : ι → Set X)
    (hcover : ⋃ i, S i = Set.univ)
    (pieces : ∀ i, C({x : X // x ∈ S i}, Y))
    (hagree : ∀ i j (x : X) (hi : x ∈ S i) (hj : x ∈ S j),
      pieces i ⟨x, hi⟩ = pieces j ⟨x, hj⟩)
    (i : ι) (x : X) (hx : x ∈ S i) :
    terminalFiniteClosedCoverRaw S hcover pieces x =
      pieces i ⟨x, hx⟩ := by
  unfold terminalFiniteClosedCoverRaw
  let k := terminalFiniteClosedCoverSelect S hcover x
  exact hagree k.1 i x k.2 hx

/-- Closed-cover pasting with FINITELY MANY patches.  The resulting
    output is an actual `ContinuousMap`, not just a set-theoretic lift. -/
noncomputable def terminalFiniteClosedCoverGlue
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} [Finite ι] (S : ι → Set X)
    (hcover : ⋃ i, S i = Set.univ)
    (hclosed : ∀ i, IsClosed (S i))
    (pieces : ∀ i, C({x : X // x ∈ S i}, Y))
    (hagree : ∀ i j (x : X) (hi : x ∈ S i) (hj : x ∈ S j),
      pieces i ⟨x, hi⟩ = pieces j ⟨x, hj⟩) : C(X, Y) := by
  let f := terminalFiniteClosedCoverRaw S hcover pieces
  have hf : ∀ i, ContinuousOn f (S i) := by
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (S i).domRestrict f = pieces i := by
      funext x
      exact terminalFiniteClosedCoverRaw_apply S hcover pieces hagree i x.1 x.2
    rw [heq]
    exact (pieces i).continuous
  exact ⟨f, (locallyFinite_of_finite S).continuous hcover hclosed hf⟩

/-- The pasted continuous map restricts EXACTLY to each input cell.
    There is no merely up-to-homotopy agreement at the seams. -/
theorem terminalFiniteClosedCoverGlue_apply
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} [Finite ι] (S : ι → Set X)
    (hcover : ⋃ i, S i = Set.univ)
    (hclosed : ∀ i, IsClosed (S i))
    (pieces : ∀ i, C({x : X // x ∈ S i}, Y))
    (hagree : ∀ i j (x : X) (hi : x ∈ S i) (hj : x ∈ S j),
      pieces i ⟨x, hi⟩ = pieces j ⟨x, hj⟩)
    (i : ι) (x : X) (hx : x ∈ S i) :
    terminalFiniteClosedCoverGlue S hcover hclosed pieces hagree x =
      pieces i ⟨x, hx⟩ := by
  exact terminalFiniteClosedCoverRaw_apply S hcover pieces hagree i x hx

/-- Instantiate the real gluing constructor on our actual terminal
    graph. The inputs are continuous prism patches, not functions
    abstractly assumed continuous after gluing. -/
noncomputable def terminalGraphGlueCellPrisms
    (n : ℕ) (hn : n ≥ 4)
    (pieces : ∀ i : terminalGraphCellIndex n hn,
      C({z : (Set.Icc (0 : ℝ) 1) × terminalRealization n hn //
        z ∈ terminalGraphCellPrism n hn i}, terminalRealization n hn))
    (hagree : ∀ i j (z : (Set.Icc (0 : ℝ) 1) × terminalRealization n hn)
      (hi : z ∈ terminalGraphCellPrism n hn i)
      (hj : z ∈ terminalGraphCellPrism n hn j),
      pieces i ⟨z, hi⟩ = pieces j ⟨z, hj⟩) :
    C((Set.Icc (0 : ℝ) 1) × terminalRealization n hn,
      terminalRealization n hn) :=
  terminalFiniteClosedCoverGlue
    (terminalGraphCellPrism n hn)
    (terminalGraphCellPrism_cover n hn)
    (terminalGraphCellPrism_isClosed n hn) pieces hagree

/-- Actual global map's pointwise restriction to each graph prism. -/
theorem terminalGraphGlueCellPrisms_apply
    (n : ℕ) (hn : n ≥ 4)
    (pieces : ∀ i : terminalGraphCellIndex n hn,
      C({z : (Set.Icc (0 : ℝ) 1) × terminalRealization n hn //
        z ∈ terminalGraphCellPrism n hn i}, terminalRealization n hn))
    (hagree : ∀ i j (z : (Set.Icc (0 : ℝ) 1) × terminalRealization n hn)
      (hi : z ∈ terminalGraphCellPrism n hn i)
      (hj : z ∈ terminalGraphCellPrism n hn j),
      pieces i ⟨z, hi⟩ = pieces j ⟨z, hj⟩)
    (i : terminalGraphCellIndex n hn)
    (z : (Set.Icc (0 : ℝ) 1) × terminalRealization n hn)
    (hz : z ∈ terminalGraphCellPrism n hn i) :
    terminalGraphGlueCellPrisms n hn pieces hagree z =
      pieces i ⟨z, hz⟩ :=
  terminalFiniteClosedCoverGlue_apply
    (terminalGraphCellPrism n hn)
    (terminalGraphCellPrism_cover n hn)
    (terminalGraphCellPrism_isClosed n hn) pieces hagree i z hz

/-- An unconditional global homotopy FROM genuine local square data:
    one continuous patch per cell; agreement on their intersections;
    the prescribed initial and final maps on every patch. -/
noncomputable def terminalSecondGlobalHomotopy_of_cellPrisms
    (n : ℕ) (hn : n ≥ 4)
    (pieces : ∀ i : terminalGraphCellIndex n hn,
      C({z : (Set.Icc (0 : ℝ) 1) × terminalRealization n hn //
        z ∈ terminalGraphCellPrism n hn i}, terminalRealization n hn))
    (hagree : ∀ i j (z : (Set.Icc (0 : ℝ) 1) × terminalRealization n hn)
      (hi : z ∈ terminalGraphCellPrism n hn i)
      (hj : z ∈ terminalGraphCellPrism n hn j),
      pieces i ⟨z, hi⟩ = pieces j ⟨z, hj⟩)
    (hzero : ∀ i (x : terminalRealization n hn)
      (hx : x ∈ terminalGraphCellCarrier n hn i),
      pieces i ⟨(0, x), hx⟩ = terminalTreeSecondComposite n hn x)
    (hone : ∀ i (x : terminalRealization n hn)
      (hx : x ∈ terminalGraphCellCarrier n hn i),
      pieces i ⟨(1, x), hx⟩ = x) :
    (terminalTreeSecondComposite n hn).Homotopy
      (ContinuousMap.id (terminalRealization n hn)) where
  toContinuousMap := terminalGraphGlueCellPrisms n hn pieces hagree
  map_zero_left := by
    intro x
    have hx : x ∈ ⋃ i : terminalGraphCellIndex n hn,
        terminalGraphCellCarrier n hn i := by
      rw [terminalGraphCellCarrier_cover n hn]
      trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (terminalGraphGlueCellPrisms_apply n hn pieces hagree
      i (0, x) hi).trans (hzero i x hi)
  map_one_left := by
    intro x
    have hx : x ∈ ⋃ i : terminalGraphCellIndex n hn,
        terminalGraphCellCarrier n hn i := by
      rw [terminalGraphCellCarrier_cover n hn]
      trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (terminalGraphGlueCellPrisms_apply n hn pieces hagree
      i (1, x) hi).trans (hone i x hi)

/-! ## The tree prism is ALREADY present, and it is not postulated. -/

/-- Continuous inverse to the geometric tree's inclusion onto its
    actual carrier subset.  The proof explicitly uses the coordinates
    and the proven tree-face membership. -/
noncomputable def terminalTreeCarrierToTree
    (n : ℕ) (hn : n ≥ 4) :
    C({x : terminalRealization n hn // x ∈ terminalTreeCarrier n hn},
      terminalTreeRealization n hn) := by
  refine ⟨(fun x => ⟨x.1.1, ⟨x.1.property.1, x.2⟩⟩), ?_⟩
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp continuous_subtype_val

/-- The original embedding composed with its concrete carrier inverse
    recovers the exact graph point, not only a homotopic point. -/
theorem terminalTreeCarrierToTree_inclusion
    (n : ℕ) (hn : n ≥ 4)
    (x : {x : terminalRealization n hn // x ∈ terminalTreeCarrier n hn}) :
    terminalTreeInclusion n hn (terminalTreeCarrierToTree n hn x) = x.1 := by
  apply Subtype.ext
  rfl

/-- A specific continuous patch on the CLOSED tree prism obtained
    from the already-verified coherent contraction of the tree. -/
noncomputable def terminalSecondTreeCellPrism
    (n : ℕ) (hn : n ≥ 4) :
    C({z : (Set.Icc (0 : ℝ) 1) × terminalRealization n hn //
      z ∈ terminalGraphCellPrism n hn none},
      terminalRealization n hn) := by
  let P := {z : (Set.Icc (0 : ℝ) 1) × terminalRealization n hn //
    z ∈ terminalGraphCellPrism n hn none}
  let t : P → Set.Icc (0 : ℝ) 1 := fun z => z.1.1
  let tree : P → terminalTreeRealization n hn := fun z =>
    terminalTreeCarrierToTree n hn ⟨z.1.2, z.2⟩
  have ht : Continuous t := continuous_fst.comp continuous_subtype_val
  have hsub : Continuous
      (fun z : P => (⟨z.1.2, z.2⟩ :
        {x : terminalRealization n hn // x ∈ terminalTreeCarrier n hn})) := by
    apply Continuous.subtype_mk
    exact continuous_snd.comp continuous_subtype_val
  have htree : Continuous tree :=
    (terminalTreeCarrierToTree n hn).continuous.comp hsub
  exact ⟨fun z => terminalCoherentTreePrism n hn (t z, tree z),
    (terminalCoherentTreePrism n hn).continuous.comp (ht.prodMk htree)⟩

/-- Exact initial boundary of the actual tree cell. -/
theorem terminalSecondTreeCellPrism_zero
    (n : ℕ) (hn : n ≥ 4)
    (x : terminalRealization n hn)
    (hx : x ∈ terminalTreeCarrier n hn) :
    terminalSecondTreeCellPrism n hn ⟨(0, x), hx⟩ =
      terminalTreeSecondComposite n hn x := by
  change terminalCoherentTreePrism n hn
    (0, terminalTreeCarrierToTree n hn ⟨x, hx⟩) = _
  rw [terminalCoherentTreePrism_zero]
  rw [terminalTreeCarrierToTree_inclusion n hn ⟨x, hx⟩]

/-- Exact final boundary of the actual tree cell. -/
theorem terminalSecondTreeCellPrism_one
    (n : ℕ) (hn : n ≥ 4)
    (x : terminalRealization n hn)
    (hx : x ∈ terminalTreeCarrier n hn) :
    terminalSecondTreeCellPrism n hn ⟨(1, x), hx⟩ = x := by
  change terminalCoherentTreePrism n hn
    (1, terminalTreeCarrierToTree n hn ⟨x, hx⟩) = x
  rw [terminalCoherentTreePrism_one]
  exact terminalTreeCarrierToTree_inclusion n hn ⟨x, hx⟩

#check terminalGraphCellCarrier_isClosed
#check terminalGraphCellCarrier_cover
#check terminalGraphCellPrism_isClosed
#check terminalGraphCellPrism_cover
#check terminalFiniteClosedCoverGlue
#check terminalGraphGlueCellPrisms
#check terminalSecondGlobalHomotopy_of_cellPrisms
#check terminalTreeCarrierToTree
#check terminalSecondTreeCellPrism
#check terminalSecondTreeCellPrism_zero
#check terminalSecondTreeCellPrism_one

#print axioms terminalGraphCellCarrier_cover
#print axioms terminalFiniteClosedCoverGlue_apply
#print axioms terminalSecondGlobalHomotopy_of_cellPrisms
#print axioms terminalSecondTreeCellPrism_zero
#print axioms terminalSecondTreeCellPrism_one

end MobiusTopology
