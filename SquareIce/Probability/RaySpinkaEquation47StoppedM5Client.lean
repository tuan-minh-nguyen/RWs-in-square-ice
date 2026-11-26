import SquareIce.Probability.RaySpinkaEquation47StoppedM5

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.Equation47M5

noncomputable section

/-- A nontrivial client: specialize the uniform loss estimate to two genuine increments. -/
theorem measureReal_two_loss_le_exp_mul_sq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Δ : ℕ → Ω → ℕ} {lam K r : ℝ}
    (hΔ : ∀ i, StronglyMeasurable[ℱ (i + 1)] (fun ω => (Δ i ω : ℝ)))
    (hcond : ∀ i, HasCondMGFBound (ℱ i) (ℱ.le i)
      (fun ω => (Δ i ω : ℝ)) lam K μ)
    (hlam : 0 < lam) :
    μ.real {ω | r ≤ (Δ 0 ω : ℝ) + (Δ 1 ω : ℝ)} ≤
      Real.exp (-lam * r) * K ^ 2 := by
  have h := measureReal_sum_loss_le_exp_mul_pow hΔ hcond r hlam 2
  simpa [Finset.sum_range_succ, pow_two] using h



end

end SquareIce.RaySpinka.Equation47M5
