import SquareIce.Analysis.Resolvent.FiniteResolvent
import SquareIce.InfiniteVolume.LocalOperators

/-!
# Green--Kubo formula on a stationary full-plane local-observable space

For a stationary law on environments we express the second derivative of the
tilted resolvent in terms of the drift. In `DirichletEnergy` we verify
invertibility at every positive mass.
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace SquareIce
namespace InfiniteVolume
namespace StationaryModel

variable (D : StationaryModel)

/-- Green–Kubo identity for the stationary law at positive real mass. -/
theorem greenKubo_stationary_fullPlane (lambda : ℝ) (hlambda : 0 < lambda)
    (hu : IsUnit (algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) - D.G)) :
    (lambda : ℂ) ^ 2 * ∑ i : Axis, (-deriv (deriv fun t =>
      FiniteGreenKubo.multiCharacteristic
        (FiniteGreenKubo.operatorExpectation D.expectation D.one)
        (lambda : ℂ) D.G D.B D.C (Function.update 0 i t)) 0) =
      2 + 2 * ∑ i : Axis, D.correlation (D.phi i)
        (Ring.inverse (algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) - D.G)
          (D.phi i)) := by
  exact FiniteGreenKubo.greenKubo_finite_coordinates_real
    D.expectation lambda D.G D.B D.C D.one D.phi D.correlation
    hlambda hu D.G_one D.expectation_G D.B_sub_C_one
    D.mean_B_sub_C_correlation D.mass_two

end StationaryModel
end InfiniteVolume
end SquareIce
