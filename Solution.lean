import MobiusTopology.StageC_C7_FinalTheorem

/-! # Solution to the independent Möbius ladder challenge -/

open MobiusTopology MobiusTopology.StageC

/-- The geometric realization of the 3-cut complex of the Möbius ladder
on `2*n` vertices has the homotopy type of the indicated finite wedge
of standard spheres. -/
theorem MobiusTopology.StageC.principia_mobius_cut3 (n : ℕ) (hn : 4 ≤ n) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (RealizedComplex n (mobiusCutComplex n hn))
      (C644Wedge (2*n*n-8*n+1) (2*n-4))) := by
  exact mobiusCut3_homotopy_type n hn

#print axioms MobiusTopology.StageC.principia_mobius_cut3
