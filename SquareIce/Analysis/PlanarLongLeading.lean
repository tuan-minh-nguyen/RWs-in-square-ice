import SquareIce.Analysis.PlanarLongRegularization
import SquareIce.Analysis.PlanarLongIntermediateScales

/-! # Uniform leading constants in the long comparison -/

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open InfiniteVolume PhaseAugmented
open O2AveragingWeights O2ExplicitAveraging O2ActualBandLowFrequency O2DyadicSummation
open NonperiodicWalkEnergy RealRadiusCutoffSpectral
open SquareIce.Components SquareIce.TorusLimit
open ComponentBandBridge.RealRadiusCutoff ComponentBandBridge.RealPlanarRadiusCutoff
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open O2NativeCelwideFixedRatioProbability
open SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- We select the leading constants before the logarithmic range constants.
The intermediate lower cutoff may remove up to half the log interval. -/
theorem exists_uniform_planar_leading_bounds
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (P : ActualUniformDKKLMCircuitInput D)
    (a : ℕ) (ha : 1 ≤ a) (hpower : 8 ≤ (a : ℝ) * S.beta) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (x b : ℕ) {c₁ : ℝ}, 0 < c₁ →
      ∃ s₀ M : ℝ, 0 < s₀ ∧ 0 < M ∧
        ∀ {n m l : ℕ} {s L h : ℝ}, s₀ ≤ s → 1 ≤ Real.log s → 0 < L →
          c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log ((2 : ℝ) ^ n) →
          n ≤ m → m ≤ l → L / s ^ b / 2 ≤ (2 : ℝ) ^ m →
          (2 : ℝ) ^ l / L < 2 * s ^ x → M * Real.log s ≤ h →
          h / 2 ≤ Real.log ((2 : ℝ) ^ l / 2 ^ n) → Real.log ((2 : ℝ) ^ l / 2 ^ n) ≤ h →
          let u := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
            weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
          c * h ≤ transverseEnergy D u / 2 ∧ transverseEnergy D u / 2 ≤ C * h := by
  let R (j : ℕ) := ⌊averagingRadius a j⌋₊
  let K (j : ℕ) := covarianceBox (R j)
  let η (j : ℕ) := weights (R j)
  obtain ⟨N, hN⟩ := eventually_averagingRadius_ge_one a
  have hr (j : ℕ) (hj : N ≤ j) : 1 ≤ R j := (floor_radius_bounds (hN j hj)).1
  have hw (j : ℕ) (hj : N ≤ j) (z : Lattice) (_ : z ∈ K j) : 0 ≤ η j z :=
    weights_nonneg _ (hr j hj) z
  have hsum (j : ℕ) (hj : N ≤ j) : ∑ z ∈ K j, η j z = 1 := sum_weights _ (hr j hj)
  have hsupport (j : ℕ) (_ : N ≤ j) (z : Lattice) (hz : z ∈ K j) :
      z ∈ centeredFaceBox 0 ⌊(2 : ℝ) ^ j / ((j : ℝ) + 1) ^ a⌋₊ := by
    simpa [K, R, covarianceBox, centeredFaceBox, averagingRadius_eq] using hz
  obtain ⟨c, C, H, hc, hC, hH, n₀, hV⟩ := exists_transverseEnergy_planarAverages_log_comparison
    S E hcross hS P a ha hpower K η N hw hsum hsupport
  refine ⟨c / 4, C, by positivity, hC, ?_⟩
  intro x b c₁ hc₁
  obtain ⟨s₀, hs₀, hi⟩ := exists_planar_long_dyadic_threshold hc₁ n₀
  let A := Real.log 4 + (x : ℝ) + b
  have h₄ := Real.log_pos (show (1 : ℝ) < 4 by norm_num)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hH₀ := zero_lt_one.trans_le hH
  refine ⟨s₀, 4 * (H + A), hs₀, by positivity, ?_⟩
  intro n m l s L h hs hlog hL hlo hnm hml hm hratio hlen hh₀ hh₁ u
  have hs' := hs₀.trans_le hs
  have hlog₀ := zero_le_one.trans hlog
  have htail : Real.log ((2 : ℝ) ^ l / 2 ^ m) ≤ A * Real.log s := by
    have hq : (2 : ℝ) ^ l / 2 ^ m ≤ 4 * s ^ x * s ^ b := by
      rw [div_le_iff₀ (by positivity)]
      calc
        _ ≤ 2 * s ^ x * L := (div_lt_iff₀ hL).mp hratio |>.le
        _ = 4 * s ^ x * s ^ b * (L / s ^ b / 2) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
    refine (Real.log_le_log (by positivity) hq).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    dsimp only [A]
    linarith only [le_mul_of_one_le_right h₄.le hlog]
  have h₀ : H ≤ h / 4 := by
    linarith only [hlen, le_mul_of_one_le_right hH₀.le hlog, mul_nonneg hA.le hlog₀]
  let t := Real.log ((2 : ℝ) ^ m / 2 ^ n)
  have ht : h / 4 ≤ t := by
    have he : Real.log ((2 : ℝ) ^ l / 2 ^ n) = Real.log ((2 : ℝ) ^ l / 2 ^ m) + t := by
      dsimp only [t]
      rw [← Real.log_mul (by positivity) (by positivity), div_mul_div_cancel₀ (by positivity)]
    linarith only [he, hh₀, htail, hlen, mul_nonneg hH₀.le hlog₀]
  have ht' : t ≤ h := (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hml)
      (by positivity))).trans hh₁
  have ht₀ := h₀.trans ht
  obtain ⟨hl, hu⟩ := hV n (hi hs hlo) m hnm t ht₀
    (half_le_self (hH₀.le.trans ht₀)) le_rfl
  exact ⟨(show c / 4 * h = c * (h / 4) by ring).le.trans
    ((mul_le_mul_of_nonneg_left ht hc.le).trans hl), hu.trans (mul_le_mul_of_nonneg_left ht' hC.le)⟩

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
