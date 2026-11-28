import MobiusTopology.StageC_C6_1_Final
import MobiusTopology.StageC_C6_2_Final
import MobiusTopology.StageC_C6_4_Final

/-! # Homotopy type of the 3-cut complex of a Möbius ladder

The final equivalence composes the geometric reduction, the cone quotient
homotopy equivalence, and the homeomorphism with the finite wedge of spheres.
The only mathematical input parameter is `n ≥ 4`.
-/

namespace MobiusTopology
namespace StageC

/-- Explicit homotopy equivalence from the original 3-cut complex to the
wedge of `2*n*n-8*n+1` standard spheres of dimension `2*n-4`. -/
noncomputable def mobiusCut3HomotopyEquiv (n : ℕ) (hn : 4 ≤ n) :
    ContinuousMap.HomotopyEquiv
      (RealizedComplex n (mobiusCutComplex n hn))
      (C644Wedge (2*n*n-8*n+1) (2*n-4)) :=
  ((c61_final_equiv n hn).trans
    (c62_final (correctedConeNormalForm n hn))).trans
    (c64_final n hn).toHomotopyEquiv

/-- Proposition-valued form of the main theorem. -/
theorem mobiusCut3_homotopy_type (n : ℕ) (hn : 4 ≤ n) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (RealizedComplex n (mobiusCutComplex n hn))
      (C644Wedge (2*n*n-8*n+1) (2*n-4))) :=
  ⟨mobiusCut3HomotopyEquiv n hn⟩

/-- Concrete specialization at the smallest admissible parameter. -/
theorem mobiusCut3_n4 :
    Nonempty (ContinuousMap.HomotopyEquiv
      (RealizedComplex 4 (mobiusCutComplex 4 (by decide)))
      (C644Wedge 1 4)) := by
  exact mobiusCut3_homotopy_type 4 (by decide)

#print axioms c61_final_equiv
#print axioms c62_final
#print axioms c64_final
#print axioms mobiusCut3HomotopyEquiv
#print axioms mobiusCut3_homotopy_type
#print axioms mobiusCut3_n4

end StageC
end MobiusTopology
