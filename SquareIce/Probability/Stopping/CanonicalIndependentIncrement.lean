import SquareIce.Probability.Poisson.ConditionalResidualIncrement
import SquareIce.Probability.Poisson.ResidualFuture

/-!
# The literal one-interval increment law from the proved residual law

The deconditioning layer consumes the full post-straddle iid exponential
product.  Future/count definitions are identified pointwise, rather than by
assuming a stationary Poisson process before proving it.  Finite-family
independence and the continuous-time martingale are separate goals.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace SquareIce.FixedTimePoisson.IncrementDeconditioning

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.PostStraddleCount
open SquareIce.PoissonRestart

/-- The residual family of the exact count dictionary is the same as the
residual family of the renewal-law proof. -/
lemma postStraddleGap_eq_futureGap {Ω : Type*} (T : ℕ → Ω → ℝ) (s : ℝ) (k : ℕ) :
    postStraddleGap (fun i ω ↦ T i ω) s k =
      futureGap (fun i ω ↦ T i ω) s k := by
  funext i ω
  cases i <;> rfl

/-- **The literal rate-two stationary one-interval law.** A common Poisson law
holds across all positive-mass straddle strata and deconditions without
assuming the desired independent-increment statement. -/
theorem hasLaw_canonical_count_sub_of_actual_residual_law
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) :
    HasLaw (fun g : RateTwoClockSpace ↦ count canonicalGap t g - count canonicalGap s g)
      (poissonMeasure ((2 : ℝ≥0) * (t - s))) rateTwoGapLaw := by
  apply hasLaw_rateTwo_count_sub_of_independent_residual_marginals hs hst
  · intro k i
    rw [postStraddleGap_eq_futureGap]
    exact hasLaw_futureGap_cond_straddle (by norm_num) hs
      (fun i ↦ measurable_pi_apply i) hasLaw_rateTwoGap iIndepFun_rateTwoGap k i
  · intro k
    rw [postStraddleGap_eq_futureGap]
    exact iIndepFun_actual_rateTwo_futureGap_cond_straddle hs k

end SquareIce.FixedTimePoisson.IncrementDeconditioning
