import MobiusTopology.TerminalStage6MovingEndpointPackage
import MobiusTopology.TerminalSecondHomotopyNonTreeCells
import MobiusTopology.TerminalStageHomotopy
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Stage 6 — affine-edge descent and exact final assembly

This module does NOT assume that the free squares agree with the tree.
It completes an important independent piece of the globalization:

1. Each actual non-tree geometric edge is an embedding of the closed
   interval into the terminal realization.
2. Every previously constructed free square therefore induces a genuine
   continuous map on the CLOSED edge carrier prism — not merely on a
   parametrizing interval.
3. Its lower and upper time boundaries are proved pointwise on EVERY
   point of the carrier.
4. One universal clock is built to synchronize the movement of the
   tree with the three-stage edge squares.
5. The already verified closed-cover glue and the first homotopy give
   the final homotopy equivalence from ONLY two seam equalities.

The two seam equalities (tree/edge and edge/edge) are genuine remaining
proof obligations.  Their existence is NOT claimed here.  In particular,
`terminalStage6FinalEquiv_of_seams` is CONDITIONAL on the `Seams` data.

Why the seam hypotheses are not automatic: the free square was built by
concatenating three homotopies.  Its vertex tracks have an initial pause,
then traverse the coherent tree routes, then have a final pause.  The
unmodified tree square traverses its tree contraction on the entire
interval.  We explicitly reparameterize that tree square below.
The remaining theorem must show that the reparameterized tree track
really equals the free square tracks (and that different edges agree).

No `sorry`, `admit`, or new logical axioms are introduced.  Lean compilation
is required before treating the code in this module as verified.
-/

namespace MobiusTopology

private abbrev Stage6I := Set.Icc (0 : ℝ) 1

/-! ### A closed non-tree geometric edge is an embedded interval. -/

/-- Injectivity of the ACTUAL barycentric edge, in the actual terminal
realization, not only in the abstract graph or in its quotient. -/
theorem terminalStage6NonTreeEdge_injective
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn) :
    Function.Injective (terminalNonTreeGeometricEdge n hn e) := by
  intro s t heq
  let a := coverEdgeFirst n hn e
  let b := coverEdgeSecond n hn e
  have hne : b ≠ a := (coverEdge_spec n hn e).2.1.1.symm
  have hval := congrArg (fun x : terminalRealization n hn => x.1 b) heq
  change barycentricEdge n a b (s : ℝ) b =
    barycentricEdge n a b (t : ℝ) b at hval
  have hs : (s : ℝ) = (t : ℝ) := by
    simpa [barycentricEdge, hne] using hval
  exact Subtype.ext hs

/-- The closed non-tree edge is a topological embedding; compactness
of the interval and the Hausdorff property of the barycentric
realization supply the topological part of the argument. -/
theorem terminalStage6NonTreeEdge_isEmbedding
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn) :
    Topology.IsEmbedding (terminalNonTreeGeometricEdge n hn e) :=
  ((terminalNonTreeGeometricEdge n hn e).continuous.isClosedEmbedding
    (terminalStage6NonTreeEdge_injective n hn e)).isEmbedding

/-- An explicit homeomorphism from the unit interval to the actual,
closed edge carrier inside the terminal geometric realization. -/
noncomputable def terminalStage6NonTreeEdge_homeomorph
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn) :
    Stage6I ≃ₜ {x : terminalRealization n hn //
      x ∈ Set.range (terminalNonTreeGeometricEdge n hn e)} :=
  (terminalStage6NonTreeEdge_isEmbedding n hn e).toHomeomorph

/-- Inverting the edge embedding at one of its own points recovers
its unique interval parameter. -/
theorem terminalStage6NonTreeEdge_homeomorph_symm_apply
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn)
    (s : Stage6I) :
    (terminalStage6NonTreeEdge_homeomorph n hn e).symm
      ⟨terminalNonTreeGeometricEdge n hn e s, ⟨s, rfl⟩⟩ = s := by
  simp [terminalStage6NonTreeEdge_homeomorph]

/-! ### Descend a free parameter square to the *actual* closed carrier. -/

/-- The domain of a closed non-tree cell in the finite closed cover. -/
private abbrev terminalStage6EdgePrism
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn) :=
  {z : Stage6I × terminalRealization n hn //
    z ∈ terminalGraphCellPrism n hn (some e)}

/-- A continuous square on the ACTUAL CLOSED CARRIER of a non-tree
edge.  The inverse edge parametrization is continuous by the
homeomorphism above. -/
noncomputable def terminalStage6CarrierSquare
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn) :
    C(terminalStage6EdgePrism n hn e, terminalRealization n hn) := by
  let P := terminalStage6EdgePrism n hn e
  let E := terminalStage6NonTreeEdge_homeomorph n hn e
  let time : P → Stage6I := fun z => z.1.1
  let carrier : P → {x : terminalRealization n hn //
    x ∈ Set.range (terminalNonTreeGeometricEdge n hn e)} :=
      fun z => ⟨z.1.2, z.2⟩
  have ht : Continuous time :=
    continuous_fst.comp continuous_subtype_val
  have hc : Continuous carrier := by
    apply Continuous.subtype_mk
    exact continuous_snd.comp continuous_subtype_val
  let parameter : P → Stage6I := fun z => E.symm (carrier z)
  have hp : Continuous parameter := E.symm.continuous.comp hc
  exact ⟨fun z => terminalStage6FreeNonTreeSquare n hn e
      (time z, parameter z),
    (terminalStage6FreeNonTreeSquare n hn e).continuous.comp
      (ht.prodMk hp)⟩

/-- The closed-carrier square evaluates to the already proved free
square on ANY parametrized edge point, at ANY time. -/
theorem terminalStage6CarrierSquare_on_edge
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn)
    (t s : Stage6I) :
    terminalStage6CarrierSquare n hn e
      ⟨(t, terminalNonTreeGeometricEdge n hn e s), ⟨s, rfl⟩⟩ =
    terminalStage6FreeNonTreeSquare n hn e (t, s) := by
  change terminalStage6FreeNonTreeSquare n hn e
    (t, (terminalStage6NonTreeEdge_homeomorph n hn e).symm
      ⟨terminalNonTreeGeometricEdge n hn e s, ⟨s, rfl⟩⟩) = _
  rw [terminalStage6NonTreeEdge_homeomorph_symm_apply]

/-- The INITIAL state of the descended square is EXACTLY the real
second composite, for every point of the geometric closed edge. -/
theorem terminalStage6CarrierSquare_zero
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn)
    (x : terminalRealization n hn)
    (hx : x ∈ terminalGraphCellCarrier n hn (some e)) :
    terminalStage6CarrierSquare n hn e ⟨(0, x), hx⟩ =
      terminalTreeSecondComposite n hn x := by
  change x ∈ Set.range (terminalNonTreeGeometricEdge n hn e) at hx
  rcases hx with ⟨s, rfl⟩
  rw [terminalStage6CarrierSquare_on_edge]
  exact terminalStage6FreeNonTreeSquare_zero n hn e s

/-- The FINAL state of the descended square is the identity on the
entire geometric closed edge, with no additional hypothesis. -/
theorem terminalStage6CarrierSquare_one
    (n : ℕ) (hn : n ≥ 4) (e : terminalBouquetIndex n hn)
    (x : terminalRealization n hn)
    (hx : x ∈ terminalGraphCellCarrier n hn (some e)) :
    terminalStage6CarrierSquare n hn e ⟨(1, x), hx⟩ = x := by
  change x ∈ Set.range (terminalNonTreeGeometricEdge n hn e) at hx
  rcases hx with ⟨s, rfl⟩
  rw [terminalStage6CarrierSquare_on_edge]
  exact terminalStage6FreeNonTreeSquare_one n hn e s

/-! ### A single, explicit time clock for the tree prism. -/

/-- The three-phase edge construction has its moving-endpoint phase on
`[1/4, 1/2]`.  The clock is 0 before that phase, increases linearly
from 0 to 1 during it, and is 1 afterwards.  Thus the global tree
contraction will have the same pause/movement/pause schedule. -/
noncomputable def terminalStage6TreeClock : C(Stage6I, Stage6I) := by
  let g : Stage6I → ℝ := fun t => max 0 (min 1 (4 * (t : ℝ) - 1))
  have hg : ∀ t : Stage6I, g t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    constructor
    · exact le_max_left _ _
    · apply max_le
      · norm_num
      · exact min_le_left _ _
  refine ⟨fun t => ⟨g t, hg t⟩, ?_⟩
  apply Continuous.subtype_mk
  dsimp [g]
  fun_prop

/-- The clock preserves the initial time. -/
theorem terminalStage6TreeClock_zero : terminalStage6TreeClock 0 = 0 := by
  apply Subtype.ext
  norm_num [terminalStage6TreeClock]

/-- The clock preserves the final time. -/
theorem terminalStage6TreeClock_one : terminalStage6TreeClock 1 = 1 := by
  apply Subtype.ext
  norm_num [terminalStage6TreeClock]

/-- THE REPARAMETERIZED TREE PATCH.  This uses the existing actual
continuous tree prism, not a separately selected contraction. -/
noncomputable def terminalStage6SyncedTreeCellPrism
    (n : ℕ) (hn : n ≥ 4) :
    C({z : Stage6I × terminalRealization n hn //
      z ∈ terminalGraphCellPrism n hn none},
      terminalRealization n hn) := by
  let P := {z : Stage6I × terminalRealization n hn //
    z ∈ terminalGraphCellPrism n hn none}
  let clocked : P → P :=
    fun z => ⟨(terminalStage6TreeClock z.1.1, z.1.2), z.2⟩
  have ht : Continuous (fun z : P => terminalStage6TreeClock z.1.1) :=
    terminalStage6TreeClock.continuous.comp
      (continuous_fst.comp continuous_subtype_val)
  have hx : Continuous (fun z : P => z.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hc : Continuous clocked := by
    apply Continuous.subtype_mk (ht.prodMk hx)
  exact (terminalSecondTreeCellPrism n hn).comp ⟨clocked, hc⟩

/-- Its initial boundary is still the actual second composite. -/
theorem terminalStage6SyncedTreeCellPrism_zero
    (n : ℕ) (hn : n ≥ 4)
    (x : terminalRealization n hn) (hx : x ∈ terminalTreeCarrier n hn) :
    terminalStage6SyncedTreeCellPrism n hn ⟨(0, x), hx⟩ =
      terminalTreeSecondComposite n hn x := by
  change terminalSecondTreeCellPrism n hn
    ⟨(terminalStage6TreeClock 0, x), hx⟩ = _
  rw [terminalStage6TreeClock_zero]
  exact terminalSecondTreeCellPrism_zero n hn x hx

/-- Its final boundary is still the identity. -/
theorem terminalStage6SyncedTreeCellPrism_one
    (n : ℕ) (hn : n ≥ 4)
    (x : terminalRealization n hn) (hx : x ∈ terminalTreeCarrier n hn) :
    terminalStage6SyncedTreeCellPrism n hn ⟨(1, x), hx⟩ = x := by
  change terminalSecondTreeCellPrism n hn
    ⟨(terminalStage6TreeClock 1, x), hx⟩ = _
  rw [terminalStage6TreeClock_one]
  exact terminalSecondTreeCellPrism_one n hn x hx

/-! ### Exactly the unproved seam equalities, and no other inputs. -/

/-- The only remaining data needed to glue the ACTUAL existing
closed-carrier squares to the tree prism.  This is an explicitly
conditional structure: the present file DOES NOT construct a value
of this type. -/
structure TerminalStage6Seams (n : ℕ) (hn : n ≥ 4) : Type where
  tree_edge : ∀ (e : terminalBouquetIndex n hn)
      (z : Stage6I × terminalRealization n hn)
      (ht : z ∈ terminalGraphCellPrism n hn none)
      (he : z ∈ terminalGraphCellPrism n hn (some e)),
      terminalStage6SyncedTreeCellPrism n hn ⟨z, ht⟩ =
        terminalStage6CarrierSquare n hn e ⟨z, he⟩
  edge_edge : ∀ (e f : terminalBouquetIndex n hn)
      (z : Stage6I × terminalRealization n hn)
      (he : z ∈ terminalGraphCellPrism n hn (some e))
      (hf : z ∈ terminalGraphCellPrism n hn (some f)),
      terminalStage6CarrierSquare n hn e ⟨z, he⟩ =
        terminalStage6CarrierSquare n hn f ⟨z, hf⟩

/-- Assemble actual closed-carrier patches: the tree square with the
new clock on `none`, and actual descended edge squares on `some e`. -/
noncomputable def terminalStage6AllPieces
    (n : ℕ) (hn : n ≥ 4) :
    ∀ i : terminalGraphCellIndex n hn,
      C({z : Stage6I × terminalRealization n hn //
        z ∈ terminalGraphCellPrism n hn i}, terminalRealization n hn)
  | none => terminalStage6SyncedTreeCellPrism n hn
  | some e => terminalStage6CarrierSquare n hn e

/-- Agreement of actual pieces from the two remaining seam proofs. -/
theorem terminalStage6AllPieces_agree
    (n : ℕ) (hn : n ≥ 4) (S : TerminalStage6Seams n hn) :
    ∀ i j (z : Stage6I × terminalRealization n hn)
      (hi : z ∈ terminalGraphCellPrism n hn i)
      (hj : z ∈ terminalGraphCellPrism n hn j),
      terminalStage6AllPieces n hn i ⟨z, hi⟩ =
        terminalStage6AllPieces n hn j ⟨z, hj⟩ := by
  intro i j z hi hj
  cases i with
  | none =>
      cases j with
      | none => rfl
      | some e => exact S.tree_edge e z hi hj
  | some e =>
      cases j with
      | none => exact (S.tree_edge e z hj hi).symm
      | some f => exact S.edge_edge e f z hi hj

/-- All initial boundaries of all actual cells are proved. -/
theorem terminalStage6AllPieces_zero
    (n : ℕ) (hn : n ≥ 4) :
    ∀ i (x : terminalRealization n hn)
      (hx : x ∈ terminalGraphCellCarrier n hn i),
      terminalStage6AllPieces n hn i ⟨(0, x), hx⟩ =
        terminalTreeSecondComposite n hn x := by
  intro i x hx
  cases i with
  | none => exact terminalStage6SyncedTreeCellPrism_zero n hn x hx
  | some e => exact terminalStage6CarrierSquare_zero n hn e x hx

/-- All final boundaries of all actual cells are proved. -/
theorem terminalStage6AllPieces_one
    (n : ℕ) (hn : n ≥ 4) :
    ∀ i (x : terminalRealization n hn)
      (hx : x ∈ terminalGraphCellCarrier n hn i),
      terminalStage6AllPieces n hn i ⟨(1, x), hx⟩ = x := by
  intro i x hx
  cases i with
  | none => exact terminalStage6SyncedTreeCellPrism_one n hn x hx
  | some e => exact terminalStage6CarrierSquare_one n hn e x hx

/-- Conditional GLOBAL homotopy, now applying the original closed-cover
constructor directly to the actual synchronized tree and edge maps. -/
noncomputable def terminalStage6SecondHomotopy_of_seams
    (n : ℕ) (hn : n ≥ 4) (S : TerminalStage6Seams n hn) :
    (terminalTreeSecondComposite n hn).Homotopy
      (ContinuousMap.id (terminalRealization n hn)) :=
  terminalSecondGlobalHomotopy_of_cellPrisms n hn
    (terminalStage6AllPieces n hn)
    (terminalStage6AllPieces_agree n hn S)
    (terminalStage6AllPieces_zero n hn)
    (terminalStage6AllPieces_one n hn)

/-- Conditional final homotopy equivalence to the bouquet.  Crucially,
S is a VISIBLE mathematical premise, not an axiom hidden in code. -/
noncomputable def terminalStage6FinalEquiv_of_seams
    (n : ℕ) (hn : n ≥ 4) (S : TerminalStage6Seams n hn) :
    ContinuousMap.HomotopyEquiv
      (terminalRealization n hn) (terminalBouquetSpace n hn) :=
  terminalStage6_bouquetHomotopyEquiv_of_second n hn
    (terminalStage6_second_of_homotopy n hn
      (terminalStage6SecondHomotopy_of_seams n hn S))

/-! AUDIT: this module does not declare `TerminalStage6Seams` inhabited.
To truly CLOSE stage 6, the next mathematical obligation is

    ∀ n (hn : n ≥ 4), Nonempty (TerminalStage6Seams n hn)

but WITHOUT simply assuming that proposition, postulating it as an
axiom, or proving a different (weaker) statement.  The free squares
have the correct time reparameterization, but it must still be proved
that their vertical tracks and the pairwise edge intersections agree.
-/

#check terminalStage6NonTreeEdge_injective
#check terminalStage6NonTreeEdge_isEmbedding
#check terminalStage6NonTreeEdge_homeomorph
#check terminalStage6CarrierSquare
#check terminalStage6CarrierSquare_on_edge
#check terminalStage6CarrierSquare_zero
#check terminalStage6CarrierSquare_one
#check terminalStage6TreeClock
#check terminalStage6TreeClock_zero
#check terminalStage6TreeClock_one
#check terminalStage6SyncedTreeCellPrism
#check terminalStage6SyncedTreeCellPrism_zero
#check terminalStage6SyncedTreeCellPrism_one
#check TerminalStage6Seams
#check terminalStage6AllPieces
#check terminalStage6AllPieces_agree
#check terminalStage6AllPieces_zero
#check terminalStage6AllPieces_one
#check terminalStage6SecondHomotopy_of_seams
#check terminalStage6FinalEquiv_of_seams

#print axioms terminalStage6NonTreeEdge_injective
#print axioms terminalStage6CarrierSquare_zero
#print axioms terminalStage6CarrierSquare_one
#print axioms terminalStage6FinalEquiv_of_seams

end MobiusTopology
