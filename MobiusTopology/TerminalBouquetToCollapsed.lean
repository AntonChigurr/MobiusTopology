import MobiusTopology.TerminalBouquetModel

/-!
# Stage 6: continuous map from the finite bouquet into the collapsed graph

The verified previous modules give:
* a concrete quotient model of the bouquet of intervals;
* a continuous loop in the actual tree-collapsed graph for every non-tree edge;
* all those loops have the same basepoint.

This file assembles those loops into ONE continuous map on the quotient
bouquet.  The map is defined using the real quotient universal property.

No claim of a homeomorphism or homotopy equivalence is made here.
To establish a homeomorphism we must still prove that this map is bijective
and that it has a continuous inverse (e.g. by compact/Hausdorff methods).
The equivalence between |G| and |G|/|T| also remains separate.
-/

namespace MobiusTopology

/-- Evaluate the existing based loop corresponding to the current interval. -/
noncomputable def terminalBouquetLoopSource
    (n : ℕ) (hn : n ≥ 4) :
    terminalBouquetIntervals n hn →
      terminalTreeCollapsedSpace n hn :=
  fun z => terminalCollapsedLoopFamily n hn z.1 z.2

/-- On each separate interval, the evaluation is an already-verified
continuous path. Hence it is continuous on their disjoint union. -/
theorem terminalBouquetLoopSource_continuous
    (n : ℕ) (hn : n ≥ 4) :
    Continuous (terminalBouquetLoopSource n hn) := by
  apply continuous_sigma
  intro e
  exact (terminalCollapsedLoopFamily n hn e).continuous

/-- Every endpoint of every constituent interval maps to the single
collapsed-tree basepoint. -/
theorem terminalBouquetLoopSource_endpoint
    (n : ℕ) (hn : n ≥ 4)
    (z : terminalBouquetIntervals n hn)
    (hz : terminalBouquetIsEndpoint n hn z) :
    terminalBouquetLoopSource n hn z =
      terminalCollapseBasepoint n hn := by
  rcases z with ⟨e, t⟩
  rcases hz with hzero | hone
  · have ht : t = (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) :=
      Subtype.ext hzero
    subst t
    exact (terminalCollapsedLoopFamily n hn e).source
  · have ht : t = (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) :=
      Subtype.ext hone
    subst t
    exact (terminalCollapsedLoopFamily n hn e).target

/-- The loop-source map respects precisely the setoid used to define
the concrete bouquet, so it really descends through its quotient. -/
theorem terminalBouquetLoopSource_respects
    (n : ℕ) (hn : n ≥ 4)
    (x y : terminalBouquetIntervals n hn)
    (h : terminalBouquetSetoid n hn x y) :
    terminalBouquetLoopSource n hn x =
      terminalBouquetLoopSource n hn y := by
  rcases h with hxy | ⟨hx, hy⟩
  · exact congrArg (terminalBouquetLoopSource n hn) hxy
  · calc
      terminalBouquetLoopSource n hn x =
          terminalCollapseBasepoint n hn :=
        terminalBouquetLoopSource_endpoint n hn x hx
      _ = terminalBouquetLoopSource n hn y :=
        (terminalBouquetLoopSource_endpoint n hn y hy).symm

/-- Assemble the family of loops into a map on the real bouquet quotient. -/
noncomputable def terminalBouquetToCollapsed
    (n : ℕ) (hn : n ≥ 4) :
    terminalBouquetSpace n hn → terminalTreeCollapsedSpace n hn :=
  Quotient.lift
    (terminalBouquetLoopSource n hn)
    (terminalBouquetLoopSource_respects n hn)

/-- The map from the bouquet to the tree-collapsed graph is continuous. -/
theorem terminalBouquetToCollapsed_continuous
    (n : ℕ) (hn : n ≥ 4) :
    Continuous (terminalBouquetToCollapsed n hn) := by
  apply (terminalBouquetProjection_isQuotientMap n hn).continuous_iff.mpr
  change Continuous (terminalBouquetLoopSource n hn)
  exact terminalBouquetLoopSource_continuous n hn

/-- Package the constructed continuous function as a genuine
`ContinuousMap`, suitable for a later `Homeomorph` construction. -/
noncomputable def terminalBouquetToCollapsedContinuousMap
    (n : ℕ) (hn : n ≥ 4) :
    C(terminalBouquetSpace n hn, terminalTreeCollapsedSpace n hn) :=
  ⟨terminalBouquetToCollapsed n hn,
    terminalBouquetToCollapsed_continuous n hn⟩

/-- On each indexed interval, the descended map is exactly the original
loop, with no reparametrization or additional identification. -/
theorem terminalBouquetToCollapsed_interval
    (n : ℕ) (hn : n ≥ 4)
    (e : terminalBouquetIndex n hn)
    (t : Set.Icc (0 : ℝ) 1) :
    terminalBouquetToCollapsed n hn
      (terminalBouquetIntervalMap n hn e t) =
        terminalCollapsedLoopFamily n hn e t := by
  rfl

/-- The image of any endpoint is the collapsed-tree basepoint. -/
theorem terminalBouquetToCollapsed_endpoint
    (n : ℕ) (hn : n ≥ 4)
    (z : terminalBouquetIntervals n hn)
    (hz : terminalBouquetIsEndpoint n hn z) :
    terminalBouquetToCollapsed n hn
      (terminalBouquetProjection n hn z) =
        terminalCollapseBasepoint n hn := by
  exact terminalBouquetLoopSource_endpoint n hn z hz

/-- Uniqueness: the continuous map is entirely specified by its
restrictions to the constituent edge intervals. -/
theorem terminalBouquetToCollapsed_unique
    (n : ℕ) (hn : n ≥ 4)
    (f : terminalBouquetSpace n hn → terminalTreeCollapsedSpace n hn)
    (hf : ∀ e : terminalBouquetIndex n hn,
      ∀ t : Set.Icc (0 : ℝ) 1,
        f (terminalBouquetIntervalMap n hn e t) =
          terminalCollapsedLoopFamily n hn e t) :
    f = terminalBouquetToCollapsed n hn := by
  funext q
  refine Quotient.inductionOn q ?_
  intro z
  rcases z with ⟨e, t⟩
  exact (hf e t).trans
    (terminalBouquetToCollapsed_interval n hn e t).symm

#check terminalBouquetLoopSource_continuous
#check terminalBouquetLoopSource_respects
#check terminalBouquetToCollapsed_continuous
#check terminalBouquetToCollapsedContinuousMap
#check terminalBouquetToCollapsed_interval
#check terminalBouquetToCollapsed_unique

#print axioms terminalBouquetLoopSource_respects
#print axioms terminalBouquetToCollapsed_continuous
#print axioms terminalBouquetToCollapsed_unique

end MobiusTopology
