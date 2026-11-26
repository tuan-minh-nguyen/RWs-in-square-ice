import SquareIce.Probability.RaySpinkaEquation47GeometryM5
import SquareIce.Probability.RaySpinkaEquation47ConditionalKernelM5

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.Equation47M5

open SquareIce.RaySpinka

noncomputable section

/-- The exact one-step interface for equation (4.7): two families of
history-conditioned Corollary 4.2 annulus bounds imply the conditional MGF
bound of the actual dyadic scale decrement.  No stochastic recurrence is
assumed; all geometry and both annulus inputs remain visible. -/
theorem hasCondMGFBound_dyadic_loss_of_annulus_estimates
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {Q : @Measure Ω mΩ} [IsProbabilityMeasure Q]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {h h' : Ω → ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {oldPrime newPrime new : Ω → Finset (ℤ × ℤ)} {s : Ω → ℕ} {C c lam : ℝ}
    (hN : Measurable[mΩ] (fun ω =>
      (dyadicRadiusDecrement (oldPrime ω) (newPrime ω) v : ℝ)))
    (hC : 1 ≤ C) (hc : 0 < c) (hlam : 0 < lam) (hlc : lam < c / 4)
    (hnew : ∀ ω, new ω ⊆ oldPrime ω)
    (hnewPrime : ∀ ω, newPrime ω ⊆ new ω)
    (hs : ∀ ω, enclosedDyadicExponent (oldPrime ω) v = s ω)
    (firstOutermost : ∀ ω (γ : CertifiedLevelLoop (h ω) v 6),
      γ.enclosed ⊆ oldPrime ω → γ.enclosed ⊆ new ω)
    (secondOutermost : ∀ ω (γ : CertifiedLevelLoop (h' ω) v 6),
      γ.enclosed ⊆ new ω → γ.enclosed ⊆ newPrime ω)
    (hfirst : ∀ t : ℕ, ∀ᵐ ω ∂(Q.trim hm),
      (condExpKernel (mΩ := mΩ) Q m ω).real
          {ω' | ¬ DyadicSixLoop (h ω') v (s ω' - t) (s ω')} ≤
        C * Real.exp (-c * t))
    (hsecond : ∀ t : ℕ, ∀ᵐ ω ∂(Q.trim hm),
      (condExpKernel (mΩ := mΩ) Q m ω).real
          {ω' | ¬ DyadicSixLoop (h' ω') v (s ω' - 2 * t) (s ω' - t)} ≤
        C * Real.exp (-c * t)) :
    HasCondMGFBound m hm
      (fun ω => (dyadicRadiusDecrement (oldPrime ω) (newPrime ω) v : ℝ)) lam
      (1 + (2 * (2 * C) * Real.exp c) * lam / (c / 4 - lam)) Q := by
  apply hasCondMGFBound_of_nat_odd_threshold hm hN (C := 2 * C) (c := c)
    (by linarith) hc hlam hlc
  rw [ae_all_iff]
  intro t
  exact condExpKernel_large_dyadic_loss_le_two_mul_exp hm hnew hnewPrime hs
    firstOutermost secondOutermost (hfirst t) (hsecond t)

end

end SquareIce.RaySpinka.Equation47M5
