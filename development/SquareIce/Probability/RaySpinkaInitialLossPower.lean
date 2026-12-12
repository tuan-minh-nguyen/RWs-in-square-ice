import SquareIce.Probability.RaySpinkaProtectedStop
import SquareIce.Probability.RaySpinkaProtectedEvents
import SquareIce.Probability.RaySpinkaEquation47StoppedM5
import SquareIce.Probability.RaySpinkaProtectedPowerArithmetic

set_option warningAsError true

/-! The one-sided signed initial exploration contributes one additional
scale-loss increment. The power exponent is unchanged. This extends the
existing protected probability estimate, not the stochastic construction
needed to supply its two tail hypotheses. -/
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real
namespace SquareIce.RaySpinka.ProtectedIteration
noncomputable section

/-- One additional MGF factor in the scale-exit term. -/
def initialLossPowerConstant (theta M b epsilon K : ℝ) : ℝ :=
  M * Real.exp ((theta / 2) * K) +
    Real.exp ((-Real.log (1-b)) + ((-Real.log (1-b))*epsilon/2)*K)

/-- Same exponent as the accepted two-tail estimate, with one extra initial
loss and m subsequent paired steps. -/
theorem measureReal_le_initialLossPower_of_two_tails
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    [IsProbabilityMeasure μ] {A scaleExit nonSuccess : Set Ω}
    {rho theta M b epsilon ell K : ℝ}
    (hsub : A ⊆ scaleExit ∪ nonSuccess)
    (hscaleExit : μ.real scaleExit ≤
      Real.exp (-theta * ell) * M ^ (protectedHorizon epsilon ell + 1))
    (hnonSuccess : μ.real nonSuccess ≤
      (1 - b) ^ ((protectedHorizon epsilon ell) / 2))
    (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (htheta : 0 < theta) (hM : 1 ≤ M)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hepsilon : 0 < epsilon) (hepsM : epsilon * Real.log M ≤ theta / 2)
    (hell : 0 ≤ ell)
    (hscale : -Real.log rho / Real.log 2 ≤ ell + K) :
    μ.real A ≤ initialLossPowerConstant theta M b epsilon K *
      rho ^ (protectedPowerAlpha theta b epsilon) := by
  let m := protectedHorizon epsilon ell
  let a₁ := theta / 2
  let kappa := -Real.log (1 - b)
  let a₂ := kappa * epsilon / 2
  let p₁ := a₁ / Real.log 2
  let p₂ := a₂ / Real.log 2
  have ha₁ : 0 < a₁ := by dsimp [a₁]; positivity
  have hq0 : 0 < 1 - b := by linarith
  have hkappa : 0 < kappa := by
    dsimp [kappa]
    exact neg_pos.mpr (Real.log_neg hq0 (by linarith))
  have ha₂ : 0 < a₂ := by dsimp [a₂]; positivity
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hεell : 0 ≤ epsilon * ell := mul_nonneg hepsilon.le hell
  have hmle : (m : ℝ) ≤ epsilon * ell := by
    dsimp [m, protectedHorizon]
    exact Nat.floor_le hεell
  have hmgt : epsilon * ell < (m : ℝ) + 1 := by
    dsimp [m, protectedHorizon]
    exact Nat.lt_floor_add_one _
  have hMpow : M ^ m = Real.exp ((m : ℝ) * Real.log M) := by
    calc
      M ^ m = (Real.exp (Real.log M)) ^ m := by rw [Real.exp_log hM0]
      _ = Real.exp ((m : ℝ) * Real.log M) := (Real.exp_nat_mul _ _).symm
  have hexit₁ : Real.exp (-theta * ell) * M ^ m ≤ Real.exp (-a₁ * ell) := by
    rw [hMpow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmlog : (m : ℝ) * Real.log M ≤ (epsilon * ell) * Real.log M :=
      mul_le_mul_of_nonneg_right hmle hlogM
    dsimp [a₁]
    nlinarith [hepsM]
  have hexit : μ.real scaleExit ≤ (M * Real.exp (a₁ * K)) * rho ^ p₁ := by
    calc
      _ ≤ Real.exp (-theta*ell) * M^(m+1) := hscaleExit
      _ = M * (Real.exp (-theta*ell) * M^m) := by rw [pow_succ]; ring
      _ ≤ M * Real.exp (-a₁*ell) := mul_le_mul_of_nonneg_left hexit₁ hM0.le
      _ ≤ M * (Real.exp (a₁*K) * rho^p₁) :=
        mul_le_mul_of_nonneg_left (exp_neg_mul_le_exp_const_mul_rpow hrho ha₁ hscale) hM0.le
      _ = _ := by ring
  have hmdiv : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
    have hnat : m ≤ 2 * (m / 2) + 1 := by omega
    exact_mod_cast hnat
  have hk : epsilon * ell - 2 ≤ 2 * ((m / 2 : ℕ) : ℝ) := by
    nlinarith [hmgt, hmdiv]
  have hqpow : (1 - b) ^ (m / 2) =
      Real.exp (((m / 2 : ℕ) : ℝ) * Real.log (1 - b)) := by
    calc
      (1 - b) ^ (m / 2) = (Real.exp (Real.log (1 - b))) ^ (m / 2) := by
        rw [Real.exp_log hq0]
      _ = Real.exp (((m / 2 : ℕ) : ℝ) * Real.log (1 - b)) :=
        (Real.exp_nat_mul _ _).symm
  have hnon₁ : (1 - b) ^ (m / 2) ≤
      Real.exp kappa * Real.exp (-a₂ * ell) := by
    rw [hqpow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk' := mul_le_mul_of_nonneg_left hk hkappa.le
    dsimp [a₂, kappa] at hk' ⊢
    nlinarith [hk']
  have hnon₂ : Real.exp kappa * Real.exp (-a₂ * ell) ≤
      Real.exp (kappa + a₂ * K) * rho ^ p₂ := by
    calc
      Real.exp kappa * Real.exp (-a₂ * ell) ≤
          Real.exp kappa * (Real.exp (a₂ * K) * rho ^ p₂) :=
        mul_le_mul_of_nonneg_left
          (exp_neg_mul_le_exp_const_mul_rpow hrho ha₂ hscale) (Real.exp_pos _).le
      _ = Real.exp (kappa + a₂ * K) * rho ^ p₂ := by rw [Real.exp_add]; ring
  have hnon : μ.real nonSuccess ≤ Real.exp (kappa + a₂ * K) * rho ^ p₂ :=
    hnonSuccess.trans (hnon₁.trans hnon₂)
  have hA : μ.real A ≤ μ.real scaleExit + μ.real nonSuccess := by
    calc
      μ.real A ≤ μ.real (scaleExit ∪ nonSuccess) :=
        measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ μ.real scaleExit + μ.real nonSuccess := measureReal_union_le _ _
  have hp₁ : rho ^ p₁ ≤ rho ^ (protectedPowerAlpha theta b epsilon) := by
    apply Real.rpow_le_rpow_of_exponent_ge hrho hrho1
    exact min_le_left _ _
  have hp₂ : rho ^ p₂ ≤ rho ^ (protectedPowerAlpha theta b epsilon) := by
    apply Real.rpow_le_rpow_of_exponent_ge hrho hrho1
    exact min_le_right _ _
  calc
    μ.real A ≤ μ.real scaleExit + μ.real nonSuccess := hA
    _ ≤ (M * Real.exp (a₁ * K)) * rho ^ p₁ + Real.exp (kappa + a₂ * K) * rho ^ p₂ :=
      add_le_add hexit hnon
    _ ≤ (M * Real.exp (a₁ * K)) * rho ^ (protectedPowerAlpha theta b epsilon) +
        Real.exp (kappa + a₂ * K) * rho ^ (protectedPowerAlpha theta b epsilon) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hp₁ (mul_nonneg hM0.le (Real.exp_pos _).le)
      · exact mul_le_mul_of_nonneg_left hp₂ (Real.exp_pos _).le
    _ = initialLossPowerConstant theta M b epsilon K *
        rho ^ (protectedPowerAlpha theta b epsilon) := by
      dsimp [initialLossPowerConstant, a₁, a₂, kappa]
      ring

end
end SquareIce.RaySpinka.ProtectedIteration
