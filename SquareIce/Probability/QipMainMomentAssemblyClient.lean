/-
Numerical and interface client for `QipMainMomentAssembly`.  The numerical
identities check the half-interval factors only; they are not the missing
probabilistic physical-scale or covariance inputs.
-/
import SquareIce.Probability.QipMainMomentAssembly

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk

/-- Exact logarithm/square-root normalization at the half-interval boundary. -/
theorem sqrt_log_four_client :
    Real.sqrt (Real.log 4) = Real.sqrt 2 * Real.sqrt (Real.log 2) := by
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]

/-- With `C=2`, `t=4`, and `s=2`, the lower half-interval integrand has the
claimed exact factor.  This is scalar algebra, not a moment estimate. -/
theorem half_interval_factor_client :
    (2 : ℝ)⁻¹ / (2 * Real.sqrt 2) * (4 * Real.sqrt (Real.log 4)) =
      Real.sqrt (Real.log 2) := by
  rw [sqrt_log_four_client]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hs2]
  all_goals norm_num

-- Check the principal on the genuine full-plane moment, with all statistical
-- premises still explicit.  No model is asserted to satisfy these premises.
example (D : StationaryModel) (start : Lattice) {C T₀ : ℝ}
    (hC : 1 < C)
    (hTime : TimeLogBoundsFrom (fullPlaneAnnealedSecondMoment D start) C T₀) :
    MainMomentStatement (fullPlaneAnnealedSecondMoment D start) :=
  mainMomentStatement_fullPlane_of_timeLogBounds D start hC hTime

end SquareIce.FullPlaneWalk.QuenchedJ1
