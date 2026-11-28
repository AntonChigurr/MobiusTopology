import MobiusTopology.TerminalBouquetToCollapsed

/-!
# Stage 6 — Exact bijectivity criteria for the bouquet-to-quotient map

Previous Lean modules construct the continuous map

  terminalBouquetToCollapsed :
    terminalBouquetSpace n hn → terminalTreeCollapsedSpace n hn.

Here we prove that its bijectivity is equivalent to TWO precise,
independent geometric facts about the already constructed edge loops:

* Cover: every point of the collapsed graph lies on some edge loop.
* Separation: if two edge-loop parameter values have the same image,
  they are identified by the bouquet's defining endpoint equivalence.

Neither fact is postulated as a new axiom, and this file DOES NOT
claim either has already been proved for the particular Möbius graph.

The last geometric obligations are to prove both facts from the
barycentric realization of the terminal graph.  Afterward we can
turn the continuous bijection into a homeomorphism using the
appropriate compact/Hausdorff theorem.
-/

namespace MobiusTopology

/-- Every point of the collapsed graph is represented by one
of the loops corresponding to the edges outside the chosen tree. -/
def TerminalCollapsedLoopCover
    (n : ℕ) (hn : n ≥ 4) : Prop :=
  Function.Surjective (terminalBouquetLoopSource n hn)

/-- Two parameters of the edge-loop family can have the same
image only if the bouquet relation identifies them. -/
def TerminalCollapsedLoopSeparation
    (n : ℕ) (hn : n ≥ 4) : Prop :=
  ∀ x y : terminalBouquetIntervals n hn,
    terminalBouquetLoopSource n hn x =
      terminalBouquetLoopSource n hn y →
    terminalBouquetSetoid n hn x y

/-- Surjectivity of the completed bouquet map is EXACTLY the
corresponding coverage property of the loops on the disjoint
union of intervals. -/
theorem terminalBouquetToCollapsed_surjective_iff
    (n : ℕ) (hn : n ≥ 4) :
    Function.Surjective (terminalBouquetToCollapsed n hn) ↔
      TerminalCollapsedLoopCover n hn := by
  constructor
  · intro h p
    obtain ⟨q, hq⟩ := h p
    refine Quotient.inductionOn q ?_ hq
    intro x hx
    exact ⟨x, hx⟩
  · intro h p
    obtain ⟨x, hx⟩ := h p
    exact ⟨terminalBouquetProjection n hn x, hx⟩

/-- Injectivity of the completed bouquet map is EXACTLY the
condition that the edge loops have no unexpected intersections,
with the common endpoints already accounted for by the setoid. -/
theorem terminalBouquetToCollapsed_injective_iff
    (n : ℕ) (hn : n ≥ 4) :
    Function.Injective (terminalBouquetToCollapsed n hn) ↔
      TerminalCollapsedLoopSeparation n hn := by
  constructor
  · intro hinj x y hxy
    have hq :
        terminalBouquetToCollapsed n hn
            (terminalBouquetProjection n hn x) =
          terminalBouquetToCollapsed n hn
            (terminalBouquetProjection n hn y) := hxy
    exact Quotient.exact (hinj hq)
  · intro hsep x y hxy
    refine Quotient.inductionOn₂ x y ?_ hxy
    intro a b hab
    apply Quotient.sound
    exact hsep a b hab

/-- The two exact geometric obligations are jointly equivalent
to bijectivity of the already constructed continuous map. -/
theorem terminalBouquetToCollapsed_bijective_iff
    (n : ℕ) (hn : n ≥ 4) :
    Function.Bijective (terminalBouquetToCollapsed n hn) ↔
      TerminalCollapsedLoopSeparation n hn ∧
      TerminalCollapsedLoopCover n hn := by
  constructor
  · intro h
    exact ⟨(terminalBouquetToCollapsed_injective_iff n hn).mp h.1,
      (terminalBouquetToCollapsed_surjective_iff n hn).mp h.2⟩
  · intro h
    exact ⟨(terminalBouquetToCollapsed_injective_iff n hn).mpr h.1,
      (terminalBouquetToCollapsed_surjective_iff n hn).mpr h.2⟩

/-- A useful explicit form of separation: each collision of two
interval points must arise either from being literally the same
parameter pair, or from both being endpoints. -/
theorem terminalCollapsedLoopSeparation_iff
    (n : ℕ) (hn : n ≥ 4) :
    TerminalCollapsedLoopSeparation n hn ↔
      ∀ x y : terminalBouquetIntervals n hn,
        terminalBouquetLoopSource n hn x =
          terminalBouquetLoopSource n hn y →
        x = y ∨
          (terminalBouquetIsEndpoint n hn x ∧
           terminalBouquetIsEndpoint n hn y) := by
  rfl

/-- Once cover and separation have been established from the
actual graph geometry, bijectivity follows with NO added
topological assumptions. -/
theorem terminalBouquetToCollapsed_bijective_of_geometry
    (n : ℕ) (hn : n ≥ 4)
    (hcover : TerminalCollapsedLoopCover n hn)
    (hseparate : TerminalCollapsedLoopSeparation n hn) :
    Function.Bijective (terminalBouquetToCollapsed n hn) := by
  exact (terminalBouquetToCollapsed_bijective_iff n hn).mpr
    ⟨hseparate, hcover⟩

#check TerminalCollapsedLoopCover
#check TerminalCollapsedLoopSeparation
#check terminalBouquetToCollapsed_surjective_iff
#check terminalBouquetToCollapsed_injective_iff
#check terminalBouquetToCollapsed_bijective_iff
#check terminalCollapsedLoopSeparation_iff

#print axioms terminalBouquetToCollapsed_surjective_iff
#print axioms terminalBouquetToCollapsed_injective_iff
#print axioms terminalBouquetToCollapsed_bijective_iff

end MobiusTopology
