import SquareIce.Probability.RaySpinkaEquation47BridgeM5
import SquareIce.Probability.RaySpinkaEquation47UniformTailM5

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.Equation47M5

open SquareIce.RaySpinka

noncomputable section

/-- General equation-(4.7) decrement estimate from actual dyadic domains and
history-conditioned Corollary 4.2 inputs.  There is no stochastic recurrence
hypothesis: each MGF bound is proved from the two geometric annulus estimates.
The domains, heights, histories, aspect-ratio bound `q`, and horizon `m` are all
arbitrary subject to the displayed admissibility conditions. -/
theorem measureReal_dyadic_loss_le_exp_of_annulus_estimates
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {Q : @Measure Ω mΩ} [IsProbabilityMeasure Q]
    {ℱ : Filtration ℕ mΩ} {h h' : ℕ → Ω → ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {oldPrime newPrime new : ℕ → Ω → Finset (ℤ × ℤ)} {s : ℕ → Ω → ℕ}
    {C c lam q r : ℝ} {m : ℕ}
    (hΔ : ∀ i, StronglyMeasurable[ℱ (i + 1)] (fun ω =>
      (dyadicRadiusDecrement (oldPrime i ω) (newPrime i ω) v : ℝ)))
    (hC : 1 ≤ C) (hc : 0 < c) (hlam : 0 < lam) (hlc : lam < c / 4)
    (hnew : ∀ i ω, new i ω ⊆ oldPrime i ω)
    (hnewPrime : ∀ i ω, newPrime i ω ⊆ new i ω)
    (hs : ∀ i ω, enclosedDyadicExponent (oldPrime i ω) v = s i ω)
    (firstOutermost : ∀ i ω (γ : CertifiedLevelLoop (h i ω) v 6),
      γ.enclosed ⊆ oldPrime i ω → γ.enclosed ⊆ new i ω)
    (secondOutermost : ∀ i ω (γ : CertifiedLevelLoop (h' i ω) v 6),
      γ.enclosed ⊆ new i ω → γ.enclosed ⊆ newPrime i ω)
    (hfirst : ∀ i t : ℕ, ∀ᵐ ω ∂(Q.trim (ℱ.le i)),
      (condExpKernel (mΩ := mΩ) Q (ℱ i) ω).real
          {ω' | ¬ DyadicSixLoop (h i ω') v (s i ω' - t) (s i ω')} ≤
        C * Real.exp (-c * t))
    (hsecond : ∀ i t : ℕ, ∀ᵐ ω ∂(Q.trim (ℱ.le i)),
      (condExpKernel (mΩ := mΩ) Q (ℱ i) ω).real
          {ω' | ¬ DyadicSixLoop (h' i ω') v (s i ω' - 2 * t) (s i ω' - t)} ≤
        C * Real.exp (-c * t))
    (hm : (m : ℝ) ≤ q * r) :
    Q.real {ω | r ≤ ∑ i ∈ Finset.range m,
        (dyadicRadiusDecrement (oldPrime i ω) (newPrime i ω) v : ℝ)} ≤
      Real.exp (-(lam - q * Real.log
        (1 + (2 * (2 * C) * Real.exp c) * lam / (c / 4 - lam))) * r) := by
  let K : ℝ := 1 + (2 * (2 * C) * Real.exp c) * lam / (c / 4 - lam)
  have hcond : ∀ i, HasCondMGFBound (ℱ i) (ℱ.le i)
      (fun ω => (dyadicRadiusDecrement (oldPrime i ω) (newPrime i ω) v : ℝ)) lam K Q := by
    intro i
    exact hasCondMGFBound_dyadic_loss_of_annulus_estimates (ℱ.le i)
      (((hΔ i).mono (ℱ.le (i + 1))).measurable) hC hc hlam hlc
      (hnew i) (hnewPrime i) (hs i) (firstOutermost i) (secondOutermost i)
      (hfirst i) (hsecond i)
  have hden : 0 < c / 4 - lam := by linarith
  have hnum : 0 ≤ (2 * (2 * C) * Real.exp c) * lam := by positivity
  have hfrac : 0 ≤ (2 * (2 * C) * Real.exp c) * lam / (c / 4 - lam) :=
    div_nonneg hnum hden.le
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith
  exact measureReal_sum_loss_le_exp_of_nat_le hΔ hcond hK hlam hm

end

end SquareIce.RaySpinka.Equation47M5
