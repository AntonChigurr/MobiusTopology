import MobiusTopology.TerminalBouquetBijectivityCriteria

/-!
# Stage 6 — Non-vacuous affine geometry of terminal graph edges

This file supplies concrete geometric lemmas needed for the later
coverage and separation proofs of the bouquet-to-quotient map.

In particular, it proves that a barycentric vector supported on two
specified vertices is uniquely determined by its coordinate at the
second vertex, and that distinct open edges in the terminal geometric
realization cannot meet at an interior point.

These statements are about the *actual* `barycentricEdge` used in the
terminal realization.  They do not assume or assert either of the
still-unproved `TerminalCollapsedLoopCover` and
`TerminalCollapsedLoopSeparation` propositions.
-/

namespace MobiusTopology

/-- A vector supported on `{a,b}` vanishes away from those vertices. -/
theorem terminal_supported_pair_zero
    (n : ℕ) (w : Vertex n → ℝ)
    (a b v : Vertex n)
    (hs : barycentricSupport n w ⊆ {a, b})
    (ha : v ≠ a) (hb : v ≠ b) : w v = 0 := by
  by_contra hne
  have hv : v ∈ barycentricSupport n w :=
    (mem_barycentricSupport_iff n w v).2 hne
  have hp : v ∈ ({a, b} : Finset (Vertex n)) := hs hv
  simp [ha, hb] at hp

/-- The entire mass of a barycentric vector supported on a pair
is concentrated at its two vertices. -/
theorem terminal_supported_pair_sum
    (n : ℕ) (w : Vertex n → ℝ)
    (a b : Vertex n) (hab : a ≠ b)
    (hs : barycentricSupport n w ⊆ {a, b}) :
    (∑ v, w v) = w a + w b := by
  classical
  calc
    (∑ v, w v) =
        ∑ v, ((if v = a then w a else 0) +
          (if v = b then w b else 0)) := by
            apply Finset.sum_congr rfl
            intro v _
            by_cases ha : v = a
            · subst v
              simp [hab]
            · by_cases hb : v = b
              · subst v
                simp [ha]
              · have hz := terminal_supported_pair_zero n w a b v hs ha hb
                simp [ha, hb, hz]
    _ = w a + w b := by simp [Finset.sum_add_distrib]

/-- RECONSTRUCTION: every barycentric vector supported on a distinct
pair is the standard affine edge parametrization. -/
theorem terminal_supported_pair_eq_edge
    (n : ℕ) (w : Vertex n → ℝ)
    (hw : IsBarycentric n w)
    (a b : Vertex n) (hab : a ≠ b)
    (hs : barycentricSupport n w ⊆ {a, b}) :
    w = barycentricEdge n a b (w b) := by
  have hmass : w a + w b = 1 := by
    calc
      w a + w b = (∑ v, w v) :=
        (terminal_supported_pair_sum n w a b hab hs).symm
      _ = 1 := hw.2
  funext v
  by_cases ha : v = a
  · subst v
    simp [barycentricEdge]
    linarith
  · by_cases hb : v = b
    · subst v
      simp [barycentricEdge, hab.symm]
    · have hz := terminal_supported_pair_zero n w a b v hs ha hb
      simp [barycentricEdge, ha, hb, hz]

/-- The coordinate at the second vertex is a legal closed-interval
parameter for the reconstruction above. -/
theorem terminal_supported_pair_parameter_mem
    (n : ℕ) (w : Vertex n → ℝ)
    (hw : IsBarycentric n w)
    (a b : Vertex n) (hab : a ≠ b)
    (hs : barycentricSupport n w ⊆ {a, b}) :
    w b ∈ Set.Icc (0 : ℝ) 1 := by
  have hmass : w a + w b = 1 := by
    have hsum := terminal_supported_pair_sum n w a b hab hs
    linarith [hw.2]
  exact ⟨hw.1 b, by linarith [hw.1 a]⟩

/-- Every point of the *actual terminal realization* supported on a
specified graph edge lies on the verified continuous geometric edge path.
This is a local covering result, not an assumption about the entire graph. -/
theorem terminal_point_on_supported_edge
    (n : ℕ) (hn : n ≥ 4)
    (w : terminalRealization n hn)
    (a b : Vertex n)
    (hab : (fifthStageGraph n hn).Adj a b)
    (hs : barycentricSupport n w.1 ⊆ {a, b}) :
    ∃ t : Set.Icc (0 : ℝ) 1,
      terminalEdgePath n hn a b hab t = w := by
  let t : Set.Icc (0 : ℝ) 1 :=
    ⟨w.1 b,
      terminal_supported_pair_parameter_mem n w.1 w.property.1
        a b hab.1 hs⟩
  refine ⟨t, ?_⟩
  apply Subtype.ext
  change barycentricEdge n a b (w.1 b) = w.1
  exact (terminal_supported_pair_eq_edge n w.1 w.property.1
    a b hab.1 hs).symm

/-- Evaluation at the second endpoint recovers an affine parameter. -/
theorem barycentricEdge_second_coordinate
    (n : ℕ) (a b : Vertex n) (hab : a ≠ b)
    (t : ℝ) : barycentricEdge n a b t b = t := by
  simp [barycentricEdge, hab.symm]

/-- The parametrization of a genuine geometric edge is injective. -/
theorem barycentricEdge_parameter_injective
    (n : ℕ) (a b : Vertex n) (hab : a ≠ b) :
    Function.Injective (barycentricEdge n a b) := by
  intro t s h
  have heq := congrArg (fun w : Vertex n → ℝ => w b) h
  simpa [barycentricEdge_second_coordinate n a b hab] using heq

/-- At a strictly interior parameter both endpoint coordinates are
nonzero, and every other coordinate vanishes. -/
theorem barycentricEdge_interior_support
    (n : ℕ) (a b : Vertex n) (hab : a ≠ b)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    barycentricSupport n (barycentricEdge n a b t) = {a, b} := by
  classical
  apply Finset.Subset.antisymm
  · exact barycentricEdge_support_subset n a b t
  · intro v hv
    have hv' : v = a ∨ v = b := by simpa using hv
    rcases hv' with hva | hvb
    · rw [hva]
      apply (mem_barycentricSupport_iff n
        (barycentricEdge n a b t) a).2
      have hcoord :
          barycentricEdge n a b t a = 1 - t := by
        simp [barycentricEdge]
      rw [hcoord]
      exact ne_of_gt (sub_pos.mpr ht1)
    · rw [hvb]
      apply (mem_barycentricSupport_iff n
        (barycentricEdge n a b t) b).2
      rw [barycentricEdge_second_coordinate n a b hab t]
      exact ne_of_gt ht0



/-- Two open edge interiors can meet only if their unordered endpoint
pairs agree. This is a genuine geometric separation lemma. -/
theorem barycentricEdge_interior_same_endpoints
    (n : ℕ)
    (a b c d : Vertex n)
    (hab : a ≠ b) (hcd : c ≠ d)
    (t s : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hs0 : 0 < s) (hs1 : s < 1)
    (heq : barycentricEdge n a b t = barycentricEdge n c d s) :
    ({a, b} : Finset (Vertex n)) = {c, d} := by
  calc
    ({a, b} : Finset (Vertex n)) =
        barycentricSupport n (barycentricEdge n a b t) :=
      (barycentricEdge_interior_support n a b hab t ht0 ht1).symm
    _ = barycentricSupport n (barycentricEdge n c d s) := by rw [heq]
    _ = {c, d} :=
      barycentricEdge_interior_support n c d hcd s hs0 hs1

#check terminal_point_on_supported_edge
#check terminal_supported_pair_eq_edge
#check terminal_supported_pair_parameter_mem
#check barycentricEdge_parameter_injective
#check barycentricEdge_interior_same_endpoints

#print axioms terminal_point_on_supported_edge
#print axioms terminal_supported_pair_eq_edge
#print axioms barycentricEdge_parameter_injective
#print axioms barycentricEdge_interior_same_endpoints

end MobiusTopology
