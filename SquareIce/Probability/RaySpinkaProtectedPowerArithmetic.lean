import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option warningAsError true

/-!
# The protected scale/non-success power

The final horizon optimization for `eq:mixing.finite.agreement`.  The inputs
are the two uncombined tail estimates.  The horizon, conversion of logarithmic
scale to `rho = r/t`, balance of the two exponents, and final event union are
proved explicitly.  There is no whole-region probability premise.
-/

open scoped BigOperators ENNReal
open MeasureTheory Set Real

namespace SquareIce.RaySpinka.ProtectedIteration

noncomputable section

/-- The exact horizon used below: `m = floor (epsilon * ell)`. -/
noncomputable def protectedHorizon (epsilon ell : ℝ) : ℕ := Nat.floor (epsilon * ell)

/-- The common exponent chosen by the scale-exit and two-attempt terms. -/
noncomputable def protectedPowerAlpha (theta b epsilon : ℝ) : ℝ :=
  min ((theta / 2) / Real.log 2)
    (((-Real.log (1 - b)) * epsilon / 2) / Real.log 2)

/-- An explicit constant, with the floor and logarithmic-scale losses retained. -/
noncomputable def protectedPowerConstant (theta b epsilon K : ℝ) : ℝ :=
  Real.exp ((theta / 2) * K) +
    Real.exp ((-Real.log (1 - b)) + ((-Real.log (1 - b)) * epsilon / 2) * K)

lemma exp_neg_mul_le_exp_const_mul_rpow {rho a ell K : ℝ}
    (hrho : 0 < rho) (ha : 0 < a)
    (hscale : -Real.log rho / Real.log 2 ≤ ell + K) :
    Real.exp (-a * ell) ≤ Real.exp (a * K) * rho ^ (a / Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hscale ha.le
  rw [Real.rpow_def_of_pos hrho, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  ring_nf at hmul ⊢
  nlinarith [hmul]

/-- Choose a fixed horizon `epsilon` small enough for the scale-exit cap. -/
lemma exists_protectedHorizon_epsilon {theta M : ℝ}
    (htheta : 0 < theta) (hM : 1 ≤ M) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon * Real.log M ≤ theta / 2 := by
  let epsilon := theta / (2 * (1 + Real.log M))
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM
  have hden : 0 < 2 * (1 + Real.log M) := by positivity
  refine ⟨epsilon, div_pos htheta hden, ?_⟩
  have hlogle : Real.log M ≤ 1 + Real.log M := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlogle (div_nonneg htheta.le hden.le)
  dsimp [epsilon] at hmul ⊢
  rw [div_mul_eq_mul_div, mul_div_assoc] at hmul
  calc
    theta / (2 * (1 + Real.log M)) * Real.log M =
        (theta * Real.log M) / (2 * (1 + Real.log M)) := by ring
    _ ≤ theta / 2 := by
      apply (div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)).mpr
      nlinarith [hmul]

/-- We allow a fixed number of initial steps before the two-step success
estimate starts. Each initial step contributes one factor `M` to the
scale-exit bound. The power exponent is independent of this number. -/
theorem measureReal_le_protectedPower_after_initial_steps
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    [IsProbabilityMeasure μ] {A scaleExit nonSuccess : Set Ω}
    {rho theta M b epsilon ell K : ℝ} {initialSteps : ℕ}
    (hsub : A ⊆ scaleExit ∪ nonSuccess)
    (hscaleExit : μ.real scaleExit ≤
      Real.exp (-theta * ell) * M ^ (protectedHorizon epsilon ell + initialSteps))
    (hnonSuccess : μ.real nonSuccess ≤
      (1 - b) ^ ((protectedHorizon epsilon ell) / 2))
    (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (htheta : 0 < theta) (hM : 1 ≤ M)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hepsilon : 0 < epsilon) (hepsM : epsilon * Real.log M ≤ theta / 2)
    (hell : 0 ≤ ell)
    (hscale : -Real.log rho / Real.log 2 ≤ ell + K) :
    μ.real A ≤ (M ^ initialSteps * Real.exp ((theta / 2) * K) +
      Real.exp ((-Real.log (1 - b)) + ((-Real.log (1 - b)) * epsilon / 2) * K)) *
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
  have hexit₂ : Real.exp (-a₁ * ell) ≤
      Real.exp (a₁ * K) * rho ^ p₁ := by
    exact exp_neg_mul_le_exp_const_mul_rpow hrho ha₁ hscale
  have hfactor : 0 ≤ M ^ initialSteps := pow_nonneg hM0.le _
  have hexit : μ.real scaleExit ≤
      (M ^ initialSteps * Real.exp (a₁ * K)) * rho ^ p₁ := by
    calc
      _ ≤ Real.exp (-theta * ell) * M ^ (m + initialSteps) := hscaleExit
      _ = M ^ initialSteps * (Real.exp (-theta * ell) * M ^ m) := by
        rw [pow_add]
        ring
      _ ≤ M ^ initialSteps * (Real.exp (a₁ * K) * rho ^ p₁) :=
        mul_le_mul_of_nonneg_left (hexit₁.trans hexit₂) hfactor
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
    _ ≤ (M ^ initialSteps * Real.exp (a₁ * K)) * rho ^ p₁ +
        Real.exp (kappa + a₂ * K) * rho ^ p₂ :=
      add_le_add hexit hnon
    _ ≤ (M ^ initialSteps * Real.exp (a₁ * K)) *
        rho ^ (protectedPowerAlpha theta b epsilon) +
        Real.exp (kappa + a₂ * K) * rho ^ (protectedPowerAlpha theta b epsilon) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hp₁ (mul_nonneg hfactor (Real.exp_pos _).le)
      · exact mul_le_mul_of_nonneg_left hp₂ (Real.exp_pos _).le
    _ = _ := by
      dsimp [a₁, a₂, kappa]
      ring

/-- Combine the two genuine protected tail estimates and obtain a power of the
ratio. No measurability of `A` is needed for measure monotonicity here. -/
theorem measureReal_le_protectedPower_of_two_tails
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    [IsProbabilityMeasure μ] {A scaleExit nonSuccess : Set Ω}
    {rho theta M b epsilon ell K : ℝ}
    (hsub : A ⊆ scaleExit ∪ nonSuccess)
    (hscaleExit : μ.real scaleExit ≤
      Real.exp (-theta * ell) * M ^ (protectedHorizon epsilon ell))
    (hnonSuccess : μ.real nonSuccess ≤
      (1 - b) ^ ((protectedHorizon epsilon ell) / 2))
    (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (htheta : 0 < theta) (hM : 1 ≤ M)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hepsilon : 0 < epsilon) (hepsM : epsilon * Real.log M ≤ theta / 2)
    (hell : 0 ≤ ell)
    (hscale : -Real.log rho / Real.log 2 ≤ ell + K) :
    μ.real A ≤ protectedPowerConstant theta b epsilon K *
      rho ^ (protectedPowerAlpha theta b epsilon) := by
  simpa only [pow_zero, one_mul, protectedPowerConstant] using
    measureReal_le_protectedPower_after_initial_steps (initialSteps := 0) hsub
      (by simpa only [Nat.add_zero] using hscaleExit) hnonSuccess hrho hrho1 htheta hM
      hb0 hb1 hepsilon hepsM hell hscale

/-- The chosen common exponent is strictly positive. -/
lemma protectedPowerAlpha_pos {theta b epsilon : ℝ}
    (htheta : 0 < theta) (hb0 : 0 < b) (hb1 : b < 1)
    (hepsilon : 0 < epsilon) : 0 < protectedPowerAlpha theta b epsilon := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0 : 0 < 1 - b := by linarith
  have hkappa : 0 < -Real.log (1 - b) :=
    neg_pos.mpr (Real.log_neg hq0 (by linarith))
  apply lt_min
  · exact div_pos (by positivity) hlog2
  · exact div_pos (by positivity) hlog2

end
end SquareIce.RaySpinka.ProtectedIteration
