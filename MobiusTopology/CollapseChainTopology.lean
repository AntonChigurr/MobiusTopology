import MobiusTopology.TriangleTetrahedronRetraction

/-!
# Collapse-chain topology: typed one-step geometric certificates

Two cases are implemented by the imported modules:
* free edge and its triangular coface;
* free triangle and its tetrahedral coface.

Here we package the two proved cases into a common relation, prove that
it refines the *actual* combinatorial `OneStepCollapse` relation, and
transport any chain of certified steps to a chain of topological strong
retractions.

Important: this does NOT claim that every step of the previously
constructed `fifthStage_dual_to_graph_chain` is automatically certified.
A separate dimension/classification theorem and a stepwise lift of that
particular chain are still required. Nor does a chain of certificates
alone assert a wedge-of-spheres homotopy equivalence.
-/

namespace MobiusTopology

/-- A free pair represented by a distinct three-vertex triangle. -/
def IsEdgeTriangleShape
    (n : ℕ) (σ τ : Finset (Vertex n)) : Prop :=
  ∃ a b c : Vertex n,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    σ = {a, b} ∧ τ = {a, b, c}

/-- A free pair represented by a distinct four-vertex tetrahedron. -/
def IsTriangleTetraShape
    (n : ℕ) (σ τ : Finset (Vertex n)) : Prop :=
  ∃ a b c d : Vertex n,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧
    b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    σ = {a, b, c} ∧ τ = {a, b, c, d}

/-- One of the two explicitly realized types of elementary collapse.
The target equality refers to the actual `collapsedComplex`, not a
separately constructed surrogate complex. -/
def CertifiedGeometricStep
    (n : ℕ) (K L : CutComplex n) : Prop :=
  ∃ (σ τ : Finset (Vertex n))
      (hp : IsElementaryCollapsePair n K σ τ),
    L = collapsedComplex n K σ τ hp ∧
    (IsEdgeTriangleShape n σ τ ∨ IsTriangleTetraShape n σ τ)

/-- An edge--triangle free pair is a certified geometric step. -/
theorem certifiedGeometricStep_edgeTriangle
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hσ : σ = {a, b}) (hτ : τ = {a, b, c}) :
    CertifiedGeometricStep n K (collapsedComplex n K σ τ hp) := by
  refine ⟨σ, τ, hp, rfl, Or.inl ?_⟩
  exact ⟨a, b, c, hab, hac, hbc, hσ, hτ⟩

/-- A triangle--tetrahedron free pair is a certified geometric step. -/
theorem certifiedGeometricStep_triangleTetra
    (n : ℕ) (K : CutComplex n)
    (σ τ : Finset (Vertex n))
    (hp : IsElementaryCollapsePair n K σ τ)
    (a b c d : Vertex n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hσ : σ = {a, b, c}) (hτ : τ = {a, b, c, d}) :
    CertifiedGeometricStep n K (collapsedComplex n K σ τ hp) := by
  refine ⟨σ, τ, hp, rfl, Or.inr ?_⟩
  exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hσ, hτ⟩

/-- A geometric step is a genuinely valid combinatorial collapse. -/
theorem certifiedGeometricStep_isOneStep
    (n : ℕ) (K L : CutComplex n)
    (h : CertifiedGeometricStep n K L) :
    OneStepCollapse n K L := by
  obtain ⟨σ, τ, hp, hL, _⟩ := h
  exact ⟨σ, τ, hp, hL.symm⟩

/-- The existence of a concrete strong deformation certificate. -/
def HasStrongDeformationStep
    (n : ℕ) (K L : CutComplex n) : Prop :=
  Nonempty (StrongDeformationCertificate
    (RealizedComplex n K) (RealizedComplex n L))

/-- Every step covered by either explicit shape has a fully typed
continuous strong deformation certificate.  This is unconditional
*given membership in the certified relation*: no additional continuity
or topological hypotheses are introduced. -/
theorem certifiedGeometricStep_hasStrongDeformation
    (n : ℕ) (K L : CutComplex n)
    (h : CertifiedGeometricStep n K L) :
    HasStrongDeformationStep n K L := by
  obtain ⟨σ, τ, hp, hL, hShape⟩ := h
  subst L
  rcases hShape with hEdge | hTetra
  · obtain ⟨a, b, c, hab, hac, hbc, hσ, hτ⟩ := hEdge
    exact ⟨edgeTriangleStrongDeformation n K σ τ hp
      a b c hab hac hbc hσ hτ⟩
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hσ, hτ⟩ := hTetra
    exact ⟨triangleTetraStrongDeformation n K σ τ hp
      a b c d hab hac had hbc hbd hcd hσ hτ⟩

/-- Explicit continuous inclusion, retraction, and left-inverse
properties provided by the certificate at any certified step. -/
theorem certifiedGeometricStep_retracts
    (n : ℕ) (K L : CutComplex n)
    (h : CertifiedGeometricStep n K L) :
    ∃ (i : RealizedComplex n L → RealizedComplex n K)
      (r : RealizedComplex n K → RealizedComplex n L),
      Continuous i ∧ Continuous r ∧ (∀ y, r (i y) = y) := by
  obtain ⟨s⟩ := certifiedGeometricStep_hasStrongDeformation n K L h
  exact ⟨s.inclusion, s.retraction,
    s.inclusion_continuous, s.retraction_continuous,
    s.retract_left_inverse⟩

/-- Lifting a *chain of shape-certified collapses* to an actual chain
of one-step combinatorial collapses. -/
theorem certifiedGeometricChain_isCollapseChain
    (n : ℕ) (K L : CutComplex n)
    (h : Relation.ReflTransGen (CertifiedGeometricStep n) K L) :
    Relation.ReflTransGen (OneStepCollapse n) K L := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih
        (certifiedGeometricStep_isOneStep n _ _ hstep)

/-- A chain of shape-certified collapses determines a finite zigzag
of genuine topological strong deformation retracts.  This is a
transitive-closure statement, not (yet) a single composed certificate. -/
theorem certifiedGeometricChain_isTopologicalChain
    (n : ℕ) (K L : CutComplex n)
    (h : Relation.ReflTransGen (CertifiedGeometricStep n) K L) :
    Relation.ReflTransGen (HasStrongDeformationStep n) K L := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih
        (certifiedGeometricStep_hasStrongDeformation n _ _ hstep)

#print axioms certifiedGeometricStep_hasStrongDeformation
#print axioms certifiedGeometricChain_isCollapseChain
#print axioms certifiedGeometricChain_isTopologicalChain

end MobiusTopology
