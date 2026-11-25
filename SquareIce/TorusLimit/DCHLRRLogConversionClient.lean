import SquareIce.TorusLimit.DCHLRRLogConversion

/-!
# Concrete two-torus checks for the DCHLRR logarithm conversion

These clients compute an actual unit torus distance, evaluate a nonzero height
increment for the native checkerboard configuration, and evaluate the complete
uniform zero-winding average.  They also record precisely why the printed
unshifted logarithm cannot be adopted literally at bounded distance.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- The exact size-two instance is the `k = 0` positive-even instance after
kernel reduction, supplied locally to avoid any generated-instance collision. -/
private noncomputable local instance twoTorusZeroWindingNonempty :
    Nonempty (ZeroWindingEnvironment 2) := by
  simpa using zeroWindingEnvironment_nonempty 0

/-- The canonical origin on the two-torus. -/
def twoTorusOrigin : Vertex 2 := (0, 0)

/-- A genuinely different nearest neighbour on the two-torus. -/
def twoTorusEast : Vertex 2 := (1, 0)

/-- This is a unit shortest torus `L¹` displacement, computed by ordinary
kernel evaluation, not by a planar-distance assumption. -/
theorem twoTorusDistance_origin_east :
    torusL1Distance 2 twoTorusOrigin twoTorusEast = 1 := by
  decide

/-- The native checkerboard has squared increment exactly one on this pair. -/
theorem twoTorusChecker_unitSquare :
    torusHeightSecondFunction 2 (checkerEnvironment 2) twoTorusOrigin twoTorusEast = 1 := by
  exact torusHeightSecondFunction_eq_one_of_distance_eq_one
    (checkerEnvironment 2) (by simpa using checker_zeroWinding 1)
    twoTorusOrigin twoTorusEast twoTorusDistance_origin_east

/-- The complete actual zero-winding two-torus average is nonzero and exact. -/
theorem twoTorusUnitAverage :
    torusHeightSecondAverage 2 twoTorusOrigin twoTorusEast = 1 := by
  exact torusHeightSecondAverage_eq_one_of_distance_eq_one
    2 twoTorusOrigin twoTorusEast twoTorusDistance_origin_east

/-- The source's printed unshifted upper logarithm is therefore not a valid
native all-pairs proposition on the two-torus. -/
theorem twoTorusUnshiftedInput_impossible :
    ¬ UnshiftedTorusDCHLRRInput 2 := by
  exact not_unshiftedTorusDCHLRRInput_of_unit_pair
    2 twoTorusOrigin twoTorusEast twoTorusDistance_origin_east

/-- A separate non-unit numerical instance of the logarithm comparison. -/
theorem regularizedLog_three_le :
    Real.log (1 + (3 : ℕ)) ≤ 2 * Real.log 3 := by
  exact log_one_add_le_two_mul_log_of_two_le (by decide)

end
end SquareIce.TorusLimit
