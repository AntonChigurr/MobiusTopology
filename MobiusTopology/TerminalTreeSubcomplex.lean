import MobiusTopology.TerminalTreePaths
import Mathlib.Topology.Constructions

/-!
# Stage 6: the actual geometric realization of the spanning tree

This module upgrades the spanning tree from a finite combinatorial object
inside `fifthStageGraph` to a concrete topological subcomplex of the actual
terminal barycentric realization.

Proved here:
* a face complex containing exactly the subsets of tree vertices and edges;
* inclusion of this face complex into the terminal complex;
* a continuous, injective inclusion of their geometric realizations;
* exact characterization of the image of that inclusion;
* continuous tree-edge paths *inside the tree's own realization*;
* continuous paths inside the tree realization connecting any two vertices.

NOT proved here:
* contractibility of the whole tree realization;
* the tree quotient being homotopy equivalent to the original graph;
* identification of that quotient with a wedge of circles.

The topological claims above are not inferred from the numerical cycle rank.
There are no added axioms or proof placeholders.
-/

namespace MobiusTopology

/-- The one-dimensional face complex of the *chosen actual spanning tree*.
Singleton faces are included explicitly; empty is a face because `n ≥ 4`.
The other faces are subsets of actual tree edges. -/
def terminalTreeComplex (n : ℕ) (hn : n ≥ 4) : CutComplex n where
  IsFace := fun s =>
    (∃ a : Vertex n, s ⊆ ({a} : Set (Vertex n))) ∨
    (∃ a b : Vertex n,
      (fifthStageSpanningTree n hn).Adj a b ∧
      s ⊆ ({a, b} : Set (Vertex n)))
  empty_face := by
    left
    exact ⟨⟨0, by omega⟩, Set.empty_subset _⟩
  downward_closed := by
    intro s t hts hs
    rcases hs with ⟨a, ha⟩ | ⟨a, b, hab, habs⟩
    · exact Or.inl ⟨a, hts.trans ha⟩
    · exact Or.inr ⟨a, b, hab, hts.trans habs⟩

/-- Every tree face is an actual face of the already-verified terminal
complex.  The proof uses the *same* tree selected in `SpanningTreeCycleRank`. -/
theorem terminalTreeComplex_face_in_final
    (n : ℕ) (hn : n ≥ 4)
    (s : Set (Vertex n))
    (hs : (terminalTreeComplex n hn).IsFace s) :
    (fourthSpokeAfter n hn Finset.univ).IsFace s := by
  rcases hs with ⟨a, ha⟩ | ⟨a, b, hab, hsub⟩
  · exact (fourthSpokeAfter n hn Finset.univ).downward_closed
      ({a} : Set (Vertex n)) s ha
      (fifthStage_all_singletons_survive n hn a)
  · have habG : (fifthStageGraph n hn).Adj a b :=
      (fifthStageSpanningTree_le n hn) hab
    have hface : (fourthSpokeAfter n hn Finset.univ).IsFace
        ({a, b} : Set (Vertex n)) :=
      ((fifthStageGraph_adj_iff n hn a b).mp habG).2
    exact (fourthSpokeAfter n hn Finset.univ).downward_closed
      ({a, b} : Set (Vertex n)) s hsub hface

/-- Every vertex is present in the tree subcomplex. -/
theorem terminalTreeComplex_singleton
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    (terminalTreeComplex n hn).IsFace ({a} : Set (Vertex n)) := by
  exact Or.inl ⟨a, by intro v hv; exact hv⟩

/-- Every actual spanning-tree edge is a face of the tree subcomplex. -/
theorem terminalTreeComplex_edge
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageSpanningTree n hn).Adj a b) :
    (terminalTreeComplex n hn).IsFace ({a, b} : Set (Vertex n)) := by
  exact Or.inr ⟨a, b, hab, by intro v hv; exact hv⟩

/-- The *geometric* tree with its inherited topology, distinct from the
ambient graph and from its graph-theoretic combinatorial carrier. -/
abbrev terminalTreeRealization (n : ℕ) (hn : n ≥ 4) : Type :=
  RealizedComplex n (terminalTreeComplex n hn)

/-- The image of the tree in the terminal geometric realization. -/
def terminalTreeCarrier (n : ℕ) (hn : n ≥ 4) :
    Set (terminalRealization n hn) :=
  {w | (terminalTreeComplex n hn).IsFace
    ((barycentricSupport n w.1) : Set (Vertex n))}

/-- The canonical inclusion of the actual geometric tree into the
actual terminal graph realization. -/
def terminalTreeInclusion
    (n : ℕ) (hn : n ≥ 4) :
    terminalTreeRealization n hn → terminalRealization n hn :=
  fun w => ⟨w.1, ⟨w.property.1,
    terminalTreeComplex_face_in_final n hn _ w.property.2⟩⟩

/-- The canonical inclusion is continuous, not merely set-theoretic. -/
theorem terminalTreeInclusion_continuous
    (n : ℕ) (hn : n ≥ 4) :
    Continuous (terminalTreeInclusion n hn) := by
  unfold terminalTreeInclusion
  apply Continuous.subtype_mk
  exact continuous_subtype_val

/-- No distinct points of the tree are identified by inclusion. -/
theorem terminalTreeInclusion_injective
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective (terminalTreeInclusion n hn) := by
  intro x y hxy
  apply Subtype.ext
  exact congrArg (fun z : terminalRealization n hn => z.1) hxy

/-- The concrete subset occupied by the spanning tree is precisely the
range of its geometric inclusion. -/
theorem terminalTreeInclusion_range
    (n : ℕ) (hn : n ≥ 4) :
    Set.range (terminalTreeInclusion n hn) = terminalTreeCarrier n hn := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    exact x.property.2
  · intro hw
    refine ⟨⟨w.1, ⟨w.property.1, hw⟩⟩, ?_⟩
    apply Subtype.ext
    rfl

/-- Each original tree vertex defines a point in the tree's *own*
realization. -/
noncomputable def terminalTreeVertex
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    terminalTreeRealization n hn :=
  ⟨barycentricVertex n a,
    barycentricVertex_mem_realization n (terminalTreeComplex n hn) a
      (terminalTreeComplex_singleton n hn a)⟩

/-- These vertices agree with the terminal graph vertices under inclusion. -/
theorem terminalTreeInclusion_vertex
    (n : ℕ) (hn : n ≥ 4) (a : Vertex n) :
    terminalTreeInclusion n hn (terminalTreeVertex n hn a) =
      terminalVertex n hn a := by
  apply Subtype.ext
  rfl

/-- Affine interpolation along a genuine tree edge stays in the *tree*
subcomplex for all parameters in the closed unit interval. -/
theorem terminalTree_edge_segment_mem
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageSpanningTree n hn).Adj a b)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    barycentricEdge n a b t ∈
      barycentricRealization n (terminalTreeComplex n hn) := by
  have habG : (fifthStageGraph n hn).Adj a b :=
    (fifthStageSpanningTree_le n hn) hab
  refine ⟨⟨barycentricEdge_nonneg n a b t ht0 ht1,
    barycentricEdge_sum n a b habG.1 t⟩, ?_⟩
  apply (terminalTreeComplex n hn).downward_closed
    ({a, b} : Set (Vertex n))
    ((barycentricSupport n (barycentricEdge n a b t)) : Set (Vertex n))
  · intro v hv
    have hvs : v ∈ barycentricSupport n (barycentricEdge n a b t) := hv
    simpa using (barycentricEdge_support_subset n a b t) hvs
  · exact terminalTreeComplex_edge n hn a b hab

/-- A continuous path along a tree edge *inside the actual tree space*. -/
noncomputable def terminalTreeGeometricEdgePath
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (hab : (fifthStageSpanningTree n hn).Adj a b) :
    Path (terminalTreeVertex n hn a) (terminalTreeVertex n hn b) := by
  let edge : Set.Icc (0 : ℝ) 1 → terminalTreeRealization n hn :=
    fun t => ⟨barycentricEdge n a b (t : ℝ),
      terminalTree_edge_segment_mem n hn a b hab
        (t : ℝ) t.property.1 t.property.2⟩
  have hcont : Continuous edge := by
    dsimp [edge]
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    change Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
      if v = a then 1 - (t : ℝ)
      else if v = b then (t : ℝ) else 0)
    split_ifs <;> fun_prop
  have hstart : edge 0 = terminalTreeVertex n hn a := by
    apply Subtype.ext
    exact barycentricEdge_zero n a b
  have hend : edge 1 = terminalTreeVertex n hn b := by
    apply Subtype.ext
    have habG : (fifthStageGraph n hn).Adj a b :=
      (fifthStageSpanningTree_le n hn) hab
    exact barycentricEdge_one n a b habG.1
  exact { toFun := edge
          continuous_toFun := hcont
          source' := hstart
          target' := hend }

/-- Tree walks yield paths whose entire image lies in the geometric tree,
not just in the larger terminal graph space. -/
theorem terminalTreeReachable_hasInternalPath
    (n : ℕ) (hn : n ≥ 4)
    (a b : Vertex n)
    (h : (fifthStageSpanningTree n hn).Reachable a b) :
    Nonempty (Path (terminalTreeVertex n hn a)
      (terminalTreeVertex n hn b)) := by
  have hchain :
      Relation.ReflTransGen (fifthStageSpanningTree n hn).Adj a b :=
    (SimpleGraph.reachable_iff_reflTransGen
      (G := fifthStageSpanningTree n hn) a b).mp h
  induction hchain with
  | refl => exact ⟨Path.refl _⟩
  | tail hprev hlast ih =>
      have hprevReach :
          (fifthStageSpanningTree n hn).Reachable a _ :=
        (SimpleGraph.reachable_iff_reflTransGen
          (G := fifthStageSpanningTree n hn) a _).mpr hprev
      obtain ⟨γ⟩ := ih hprevReach
      exact ⟨γ.trans
        (terminalTreeGeometricEdgePath n hn _ _ hlast)⟩


/-- Any pair of tree vertices is connected by an actual continuous path
inside the subrealization of the chosen spanning tree. -/
theorem terminalTreeVertices_haveInternalPath
    (n : ℕ) (hn : n ≥ 4) (a b : Vertex n) :
    Nonempty (Path (terminalTreeVertex n hn a)
      (terminalTreeVertex n hn b)) := by
  apply terminalTreeReachable_hasInternalPath n hn a b
  exact (fifthStageSpanningTree_isTree n hn).preconnected a b


/-! ## The underlying set-quotient that contracts the entire tree -/

/-- The carrier is nonempty: it contains the distinguished terminal vertex. -/
theorem terminalTreeCarrier_nonempty
    (n : ℕ) (hn : n ≥ 4) :
    (terminalTreeCarrier n hn).Nonempty := by
  refine ⟨terminalVertex n hn (terminalRoot n hn), ?_⟩
  change (terminalTreeComplex n hn).IsFace
    ((barycentricSupport n
      (barycentricVertex n (terminalRoot n hn))) : Set (Vertex n))
  simpa [barycentricSupport_vertex] using
    terminalTreeComplex_singleton n hn (terminalRoot n hn)

/-- Exactly the equivalence relation of collapsing the geometric tree to
one point: two points are identified iff they coincide or both lie in the
tree carrier. This is an actual equivalence relation, not a postulated
homotopy equivalence. -/
def terminalTreeCollapseSetoid
    (n : ℕ) (hn : n ≥ 4) : Setoid (terminalRealization n hn) where
  r x y := x = y ∨
    (x ∈ terminalTreeCarrier n hn ∧ y ∈ terminalTreeCarrier n hn)
  iseqv := by
    constructor
    · intro x
      exact Or.inl rfl
    · intro x y h
      rcases h with h | ⟨hx, hy⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hy, hx⟩
    · intro x y z hxy hyz
      rcases hxy with hxy | ⟨hx, hy⟩
      · subst y
        exact hyz
      · rcases hyz with hyz | ⟨hy', hz⟩
        · subst z
          exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩

/-- The quotient of the actual terminal realization obtained by
identifying all points of the tree carrier, and no other distinct points.
Mathlib equips `Quotient` with the quotient topology (the coinduced topology).
No homotopy equivalence is claimed by this definition. -/
abbrev terminalTreeCollapsedSpace
    (n : ℕ) (hn : n ≥ 4) : Type :=
  Quotient (terminalTreeCollapseSetoid n hn)

/-- Canonical projection onto the set quotient. -/
def terminalTreeCollapseProjection
    (n : ℕ) (hn : n ≥ 4) :
    terminalRealization n hn → terminalTreeCollapsedSpace n hn :=
  fun x => Quotient.mk (terminalTreeCollapseSetoid n hn) x

/-- The projection is continuous with the genuine quotient topology.
This follows from the generic quotient topology construction in Mathlib. -/
theorem terminalTreeCollapseProjection_continuous
    (n : ℕ) (hn : n ≥ 4) :
    Continuous (terminalTreeCollapseProjection n hn) := by
  let : Setoid (terminalRealization n hn) :=
    terminalTreeCollapseSetoid n hn
  change Continuous
    (Quotient.mk' : terminalRealization n hn → terminalTreeCollapsedSpace n hn)
  exact continuous_quotient_mk'

/-- The map is the genuine quotient map, rather than a surjective map
with an unspecified topology on its codomain. -/
theorem terminalTreeCollapseProjection_isQuotientMap
    (n : ℕ) (hn : n ≥ 4) :
    Topology.IsQuotientMap (terminalTreeCollapseProjection n hn) := by
  let : Setoid (terminalRealization n hn) :=
    terminalTreeCollapseSetoid n hn
  change Topology.IsQuotientMap
    (Quotient.mk' : terminalRealization n hn → terminalTreeCollapsedSpace n hn)
  exact isQuotientMap_quotient_mk'

/-- The projection really identifies *every pair* of points of the
selected geometric spanning tree. -/
theorem terminalTreeCollapseProjection_eq_of_mem
    (n : ℕ) (hn : n ≥ 4)
    (x y : terminalRealization n hn)
    (hx : x ∈ terminalTreeCarrier n hn)
    (hy : y ∈ terminalTreeCarrier n hn) :
    terminalTreeCollapseProjection n hn x =
      terminalTreeCollapseProjection n hn y := by
  apply Quotient.sound
  exact Or.inr ⟨hx, hy⟩

/-- No assertion about the topological quotient or bouquet of circles is
used in the proof of this equivalence relation. -/
theorem terminalTreeCollapseRelation_iff
    (n : ℕ) (hn : n ≥ 4)
    (x y : terminalRealization n hn) :
    (terminalTreeCollapseSetoid n hn).r x y ↔
      x = y ∨
      (x ∈ terminalTreeCarrier n hn ∧
       y ∈ terminalTreeCarrier n hn) := by
  rfl

#check terminalTreeComplex
#check terminalTreeComplex_face_in_final
#check terminalTreeInclusion_continuous
#check terminalTreeInclusion_injective
#check terminalTreeInclusion_range
#check terminalTreeGeometricEdgePath
#check terminalTreeVertices_haveInternalPath
#check terminalTreeCarrier_nonempty
#check terminalTreeCollapseSetoid
#check terminalTreeCollapseProjection_eq_of_mem
#check terminalTreeCollapseProjection_continuous
#check terminalTreeCollapseProjection_isQuotientMap

#print axioms terminalTreeInclusion_range
#print axioms terminalTreeVertices_haveInternalPath
#print axioms terminalTreeCollapseProjection_eq_of_mem
#print axioms terminalTreeCollapseProjection_isQuotientMap
#print axioms terminalTreeReachable_hasInternalPath
#print axioms terminalTreeVertices_haveInternalPath
end MobiusTopology
