import MobiusTopology.TerminalCollapsedEdgeLoops
import Mathlib.Topology.Constructions

/-!
# Stage 6 — A concrete finite bouquet model

For every edge not belonging to the spanning tree we take a copy of the
closed real unit interval.  We identify ALL endpoints of ALL intervals
and do not identify interior points.  The resulting quotient carries
its actual quotient topology.

This is a *definition* of a finite bouquet of circles, not a claim
that the quotient of the terminal graph is already homeomorphic to it.

The two remaining major tasks are:
(1) construct and prove a homeomorphism between the collapsed-graph
    space and this interval quotient;
(2) show the graph-to-tree-collapse quotient is a homotopy equivalence.

No `sorry`, `admit`, or new axiom declarations.
-/

namespace MobiusTopology

/-- The indexing set consists of the actual edges of G outside T. -/
abbrev terminalBouquetIndex
    (n : ℕ) (hn : n ≥ 4) :=
  {e : Sym2 (Vertex n) // e ∈ fifthStageNonTreeEdges n hn}

/-- The disjoint union of closed intervals, one per surviving edge. -/
abbrev terminalBouquetIntervals
    (n : ℕ) (hn : n ≥ 4) :=
  Σ _ : terminalBouquetIndex n hn, Set.Icc (0 : ℝ) 1

/-- The points to be identified are exactly the interval endpoints. -/
def terminalBouquetIsEndpoint
    (n : ℕ) (hn : n ≥ 4)
    (z : terminalBouquetIntervals n hn) : Prop :=
  (z.2 : ℝ) = 0 ∨ (z.2 : ℝ) = 1

/-- The equivalence relation glues all endpoints to a common point,
and leaves all other interval points distinct. -/
def terminalBouquetSetoid
    (n : ℕ) (hn : n ≥ 4) :
    Setoid (terminalBouquetIntervals n hn) where
  r x y :=
    x = y ∨
      (terminalBouquetIsEndpoint n hn x ∧
       terminalBouquetIsEndpoint n hn y)
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact Or.inl rfl
    · intro x y h
      rcases h with h | ⟨hx, hy⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hy, hx⟩
    · intro x y z hxy hyz
      rcases hxy with rfl | ⟨hx, hy⟩
      · exact hyz
      rcases hyz with rfl | ⟨hy', hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩

/-- The actual topological quotient: a bouquet of closed intervals
with both ends of every interval glued to one common vertex. -/
abbrev terminalBouquetSpace
    (n : ℕ) (hn : n ≥ 4) :=
  Quotient (terminalBouquetSetoid n hn)

/-- The canonical quotient map, equipped with the quotient topology. -/
def terminalBouquetProjection
    (n : ℕ) (hn : n ≥ 4) :
    terminalBouquetIntervals n hn →
      terminalBouquetSpace n hn :=
  Quotient.mk (terminalBouquetSetoid n hn)

/-- The projection is continuous in the genuine quotient topology. -/
theorem terminalBouquetProjection_continuous
    (n : ℕ) (hn : n ≥ 4) :
    Continuous (terminalBouquetProjection n hn) := by
  exact continuous_quotient_mk'

/-- The projection is a quotient map, not just a continuous function. -/
theorem terminalBouquetProjection_isQuotientMap
    (n : ℕ) (hn : n ≥ 4) :
    Topology.IsQuotientMap (terminalBouquetProjection n hn) := by
  exact isQuotientMap_quotient_mk'

/-- Insert one individual interval into the bouquet. -/
def terminalBouquetIntervalMap
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    Set.Icc (0 : ℝ) 1 → terminalBouquetSpace n hn :=
  fun t => terminalBouquetProjection n hn ⟨e, t⟩

/-- Each constituent interval gives a continuous map into the bouquet. -/
theorem terminalBouquetIntervalMap_continuous
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    Continuous (terminalBouquetIntervalMap n hn e) := by
  have hsigma :
      Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        (⟨e, t⟩ : terminalBouquetIntervals n hn)) :=
    continuous_sigmaMk.comp continuous_id
  exact (terminalBouquetProjection_continuous n hn).comp hsigma

/-- The beginning and end of one interval are identified. -/
theorem terminalBouquetIntervalMap_endpoints
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn) :
    terminalBouquetIntervalMap n hn e ⟨0, by norm_num⟩ =
      terminalBouquetIntervalMap n hn e ⟨1, by norm_num⟩ := by
  apply Quotient.sound
  exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩

/-- The endpoints of any two different intervals are all identified. -/
theorem terminalBouquetIntervalMap_start_eq
    (n : ℕ) (hn : n ≥ 4)
    (e f : terminalBouquetIndex n hn) :
    terminalBouquetIntervalMap n hn e ⟨0, by norm_num⟩ =
      terminalBouquetIntervalMap n hn f ⟨0, by norm_num⟩ := by
  apply Quotient.sound
  exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩

/-- Interior points of DIFFERENT intervals are never identified.
This is a structural property of the quotient, not an assumed
independence assertion about homotopy classes. -/
theorem terminalBouquetInterior_different
    (n : ℕ) (hn : n ≥ 4)
    (e f : terminalBouquetIndex n hn)
    (t s : Set.Icc (0 : ℝ) 1)
    (het0 : (t : ℝ) ≠ 0) (het1 : (t : ℝ) ≠ 1)
    (hef : e ≠ f) :
    terminalBouquetIntervalMap n hn e t ≠
      terminalBouquetIntervalMap n hn f s := by
  intro h
  have hrel :
      (⟨e, t⟩ : terminalBouquetIntervals n hn) =
        ⟨f, s⟩ ∨
        (terminalBouquetIsEndpoint n hn ⟨e, t⟩ ∧
         terminalBouquetIsEndpoint n hn ⟨f, s⟩) :=
    Quotient.exact h
  rcases hrel with heq | ⟨hend, _⟩
  · exact hef (congrArg Sigma.fst heq)
  · rcases hend with h0 | h1
    · exact het0 h0
    · exact het1 h1

/-- Number of constituent intervals, with the same finite index
already counted in the spanning-tree cycle-rank module. -/
theorem terminalBouquetIndex_card_add
    (n : ℕ) (hn : n ≥ 4) :
    Fintype.card (terminalBouquetIndex n hn) + 8 * n =
      2 * n * n + 1 := by
  simpa [terminalBouquetIndex] using
    (fifthStageNonTreeEdges_card_add n hn)

/-- The precise number of circles, expressed over the integers. -/
theorem terminalBouquetIndex_card_int
    (n : ℕ) (hn : n ≥ 4) :
    (Fintype.card (terminalBouquetIndex n hn) : ℤ) =
      2 * (n : ℤ)^2 - 8 * (n : ℤ) + 1 := by
  simpa [terminalBouquetIndex] using
    (fifthStageNonTreeEdges_card_int n hn)

#check terminalBouquetProjection_continuous
#check terminalBouquetProjection_isQuotientMap
#check terminalBouquetIntervalMap_continuous
#check terminalBouquetIntervalMap_endpoints
#check terminalBouquetIntervalMap_start_eq
#check terminalBouquetInterior_different
#check terminalBouquetIndex_card_int

#print axioms terminalBouquetProjection_isQuotientMap
#print axioms terminalBouquetInterior_different
#print axioms terminalBouquetIndex_card_int

end MobiusTopology
