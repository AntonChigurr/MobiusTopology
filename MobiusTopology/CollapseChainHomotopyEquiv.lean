import MobiusTopology.CertifiedMobiusCollapseChain
import Mathlib.Topology.Homotopy.Equiv

/-!
# Stage 6 — From the certified collapse chain to a homotopy equivalence

This file turns the previously verified `StrongDeformationCertificate`
into Mathlib's actual `ContinuousMap.HomotopyEquiv`.  It then composes
homotopy equivalences along the certified Möbius collapse chain.

Important distinctions:
* A finite chain of strong deformation retracts gives a homotopy equivalence.
* This does NOT yet identify the terminal graph with a wedge of circles.
* This does NOT yet apply Alexander duality to the original cut complex.

No user axioms, `sorry`, `admit`, or `native_decide`.
-/

namespace MobiusTopology

universe u v

/-- A strong deformation retract supplies an honest Mathlib homotopy
equivalence.  The forward map is the retraction and the inverse map
is the inclusion.  The homotopy of the certificate gives one inverse
law, and the strict retract identity gives the other. -/
noncomputable def StrongDeformationCertificate.toHomotopyEquiv
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : StrongDeformationCertificate X Y) :
    ContinuousMap.HomotopyEquiv X Y := by
  let i : C(Y, X) := ⟨S.inclusion, S.inclusion_continuous⟩
  let r : C(X, Y) := ⟨S.retraction, S.retraction_continuous⟩
  have hLeft :
      (i.comp r).Homotopic (ContinuousMap.id X) := by
    let H : (ContinuousMap.id X).Homotopy (i.comp r) :=
      { toFun := S.homotopy
        continuous_toFun := S.homotopy_continuous
        map_zero_left := by
          intro x
          exact S.homotopy_at_zero x
        map_one_left := by
          intro x
          exact S.homotopy_at_one x }
    exact ⟨H.symm⟩
  have hRight :
      (r.comp i).Homotopic (ContinuousMap.id Y) := by
    have h : r.comp i = ContinuousMap.id Y := by
      ext y
      exact S.retract_left_inverse y
    simpa only [h] using
      (ContinuousMap.Homotopic.refl (ContinuousMap.id Y))
  exact
    { toFun := r
      invFun := i
      left_inv := hLeft
      right_inv := hRight }

/-- Existence of a Mathlib homotopy equivalence between the concrete
barycentric realizations of two complexes. -/
def HasRealizationHomotopyEquiv
    (n : ℕ) (K L : CutComplex n) : Prop :=
  Nonempty (ContinuousMap.HomotopyEquiv
    (RealizedComplex n K) (RealizedComplex n L))

/-- Turn an already-certified strong deformation step into a genuine
homotopy equivalence, without dropping any of its hypotheses. -/
theorem strongDeformationStep_hasHomotopyEquiv
    (n : ℕ) (K L : CutComplex n)
    (h : HasStrongDeformationStep n K L) :
    HasRealizationHomotopyEquiv n K L := by
  obtain ⟨S⟩ := h
  exact ⟨S.toHomotopyEquiv⟩

/-- Compose homotopy equivalences along an *arbitrary actual finite*
chain of strong-deformation steps.  Transitivity uses Mathlib's
`ContinuousMap.HomotopyEquiv.trans`. -/
theorem topologicalChain_hasHomotopyEquiv
    (n : ℕ) (K L : CutComplex n)
    (h : Relation.ReflTransGen (HasStrongDeformationStep n) K L) :
    HasRealizationHomotopyEquiv n K L := by
  induction h with
  | refl =>
      exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  | tail _ hstep ih =>
      obtain ⟨e⟩ := ih
      obtain ⟨f⟩ :=
        strongDeformationStep_hasHomotopyEquiv n _ _ hstep
      exact ⟨e.trans f⟩

/-- The certified combinatorial chain can equivalently be used
directly to obtain a Mathlib homotopy equivalence. -/
theorem certifiedChain_hasHomotopyEquiv
    (n : ℕ) (K L : CutComplex n)
    (h : Relation.ReflTransGen (CertifiedGeometricStep n) K L) :
    HasRealizationHomotopyEquiv n K L := by
  exact topologicalChain_hasHomotopyEquiv n K L
    (certifiedGeometricChain_isTopologicalChain n K L h)

/-- The complete Möbius-ladder dual collapse, now stated as the
existence of an actual `ContinuousMap.HomotopyEquiv`, not merely a
chain of elementary collapses or an equality of Euler characteristics. -/
theorem fifthStage_dual_graph_realizations_homotopyEquivalent
    (n : ℕ) (hn : n ≥ 4) :
    HasRealizationHomotopyEquiv n
      (mobiusDualComplex n)
      (fourthSpokeAfter n hn Finset.univ) := by
  exact certifiedChain_hasHomotopyEquiv n _ _
    (fifthStage_chain_certified n hn)

/-- A chosen Mathlib homotopy equivalence between the actual geometric
realization of the Alexander dual and that of the terminal graph. -/
noncomputable def fifthStage_dual_graph_realization_homotopyEquiv
    (n : ℕ) (hn : n ≥ 4) :
    ContinuousMap.HomotopyEquiv
      (RealizedComplex n (mobiusDualComplex n))
      (RealizedComplex n (fourthSpokeAfter n hn Finset.univ)) :=
  Classical.choice
    (fifthStage_dual_graph_realizations_homotopyEquivalent n hn)

#check StrongDeformationCertificate.toHomotopyEquiv
#check topologicalChain_hasHomotopyEquiv
#check fifthStage_dual_graph_realizations_homotopyEquivalent
#check fifthStage_dual_graph_realization_homotopyEquiv

#print axioms StrongDeformationCertificate.toHomotopyEquiv
#print axioms topologicalChain_hasHomotopyEquiv
#print axioms fifthStage_dual_graph_realizations_homotopyEquivalent
#print axioms fifthStage_dual_graph_realization_homotopyEquiv

end MobiusTopology
