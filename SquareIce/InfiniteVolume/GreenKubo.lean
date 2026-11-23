import SquareIce.Analysis.FiniteResolvent
import SquareIce.InfiniteVolume.LocalOperators

/-!
# Green--Kubo formula on a stationary full-plane local-observable space

This is an infinite-volume Hilbert-space result for an *input* stationary
full-plane probability law.  The input law is not constructed here.  The only
remaining analytic hypothesis is invertibility of `λ - G`; no semigroup or
probabilistic characteristic-function identification is claimed.

The theorem is not the square-ice main theorem and does not construct the
relevant full-plane square-ice Gibbs measure.
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace SquareIce
namespace InfiniteVolume
namespace StationaryModel

variable (D : StationaryModel)

/-- Full-plane local-observable Green--Kubo formula at positive real mass.
`B` and `C` are the actual forward and backward jump operators; conservation,
stationarity, translation compensation, drift and mass two have all been
constructed from their actions on the actual ice environments. -/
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

/-- All non-analytic premises for the preceding theorem, collected separately
for reuse.  The residual analytic premise is literally the displayed `IsUnit`
statement; it is not quantified away or asserted from an interface. -/
structure GreenKuboPremises (lambda : ℝ) : Prop where
  positive_mass : 0 < lambda
  resolvent_isUnit : IsUnit (algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) - D.G)

theorem greenKubo_stationary_fullPlane_of_premises {lambda : ℝ}
    (h : D.GreenKuboPremises lambda) :
    (lambda : ℂ) ^ 2 * ∑ i : Axis, (-deriv (deriv fun t =>
      FiniteGreenKubo.multiCharacteristic
        (FiniteGreenKubo.operatorExpectation D.expectation D.one)
        (lambda : ℂ) D.G D.B D.C (Function.update 0 i t)) 0) =
      2 + 2 * ∑ i : Axis, D.correlation (D.phi i)
        (Ring.inverse (algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) - D.G)
          (D.phi i)) :=
  D.greenKubo_stationary_fullPlane lambda h.positive_mass h.resolvent_isUnit

end StationaryModel
end InfiniteVolume
end SquareIce
