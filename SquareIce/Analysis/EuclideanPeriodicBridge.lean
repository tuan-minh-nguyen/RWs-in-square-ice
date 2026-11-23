import SquareIce.Analysis.DiscreteMikhlin2
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

open scoped BigOperators Topology Real ComplexConjugate FourierTransform SchwartzMap
open Filter MeasureTheory Set Complex ContinuousMap
open TopologicalSpace

namespace DiscreteMikhlin

noncomputable section

/-- Integer periodization of a continuous Euclidean function, bundled as a
continuous map before evaluation.  The local summability hypotheses of the
theorems below imply that this is the pointwise sum of all integer translates. -/
def periodization (f : C(ℝ, ℂ)) : ℝ → ℂ :=
  fun x => (∑' n : ℤ, f.comp (ContinuousMap.addRight (n • (1 : ℝ)))) x

theorem periodic_periodization (f : C(ℝ, ℂ)) :
    Function.Periodic (periodization f) 1 := by
  change Function.Periodic
    (⇑(∑' n : ℤ, f.comp (ContinuousMap.addRight (n • (1 : ℝ))))) 1
  exact f.periodic_tsum_comp_add_zsmul 1

/-- Uniform summability of the norms of the translates on every compact set,
the exact hypothesis used by Mathlib's Poisson-summation coefficient theorem. -/
def LocallySummableIntegerTranslates (f : C(ℝ, ℂ)) : Prop :=
  ∀ K : Compacts ℝ,
    Summable fun n : ℤ => ‖(f.comp (ContinuousMap.addRight n)).restrict K‖

theorem periodization_apply (f : C(ℝ, ℂ))
    (hf : LocallySummableIntegerTranslates f) (x : ℝ) :
    periodization f x = ∑' n : ℤ, f (x + n) := by
  simpa only [periodization, zsmul_one, ContinuousMap.comp_apply,
    ContinuousMap.coe_addRight] using
    (ContinuousMap.tsum_apply (summable_of_locally_summable_norm hf) x).symm

/-- The root `periodicKernel` of the full integer periodization is exactly the
Euclidean Fourier transform sampled at the same integer.  There is no extra
factor of `2π` or of the period length. -/
theorem periodicKernel_periodization (f : C(ℝ, ℂ))
    (hf : LocallySummableIntegerTranslates f) (n : ℤ) :
    periodicKernel (periodization f) n = 𝓕 (f : ℝ → ℂ) n := by
  have hcoeff := Real.fourierCoeff_tsum_comp_add hf n
  rw [fourierCoeff_eq_intervalIntegral _ n 0] at hcoeff
  rw [periodicKernel, fourierCoeffOn_eq_integral]
  norm_num at hcoeff ⊢
  simpa only [periodization, Function.Periodic.lift_coe, zsmul_one,
    smul_eq_mul] using hcoeff

/-- Power decay stronger than `|x|⁻¹` gives the local translate summability
needed for periodization. -/
theorem locallySummableIntegerTranslates_of_isBigO
    {f : C(ℝ, ℂ)} {b : ℝ} (hb : 1 < b)
    (hf : (f : ℝ → ℂ) =O[cocompact ℝ] fun x : ℝ => |x| ^ (-b)) :
    LocallySummableIntegerTranslates f := by
  intro K
  exact summable_of_isBigO (Real.summable_abs_int_rpow hb)
    ((isBigO_norm_restrict_cocompact f (zero_lt_one.trans hb) hf K).comp_tendsto
      Int.tendsto_coe_cofinite)

/-- A decay-only version of the exact coefficient identity. -/
theorem periodicKernel_periodization_of_isBigO
    {f : C(ℝ, ℂ)} {b : ℝ} (hb : 1 < b)
    (hf : (f : ℝ → ℂ) =O[cocompact ℝ] fun x : ℝ => |x| ^ (-b)) (n : ℤ) :
    periodicKernel (periodization f) n = 𝓕 (f : ℝ → ℂ) n :=
  periodicKernel_periodization f (locallySummableIntegerTranslates_of_isBigO hb hf) n

/-- Continuous-map coercion of a Schwartz function. -/
def schwartzContinuousMap (f : 𝓢(ℝ, ℂ)) : C(ℝ, ℂ) :=
  ⟨f, f.continuous⟩

/-- Continuous-map coercion of the Euclidean inverse Fourier transform of a
Schwartz symbol. -/
def schwartzFourierInvContinuousMap (f : 𝓢(ℝ, ℂ)) : C(ℝ, ℂ) :=
  schwartzContinuousMap (𝓕⁻ f)

theorem coe_schwartzFourierInvContinuousMap (f : 𝓢(ℝ, ℂ)) :
    (schwartzFourierInvContinuousMap f : ℝ → ℂ) = 𝓕⁻ (f : ℝ → ℂ) := by
  exact SchwartzMap.fourierInv_coe f

/-- Every Schwartz function has the required locally summable translates. -/
theorem locallySummableIntegerTranslates_schwartz (f : 𝓢(ℝ, ℂ)) :
    LocallySummableIntegerTranslates (schwartzContinuousMap f) := by
  apply locallySummableIntegerTranslates_of_isBigO one_lt_two
  exact f.isBigO_cocompact_rpow (-2)

/-- For a Schwartz Euclidean symbol `m`, periodizing its Euclidean inverse
Fourier realization gives a periodic function whose root discrete kernel at
`n` is exactly `m n`, with the same sign and no normalization factor. -/
theorem periodicKernel_periodization_fourierInv_schwartz (f : 𝓢(ℝ, ℂ)) (n : ℤ) :
    periodicKernel (periodization (schwartzFourierInvContinuousMap f)) n = f n := by
  change periodicKernel (periodization (schwartzContinuousMap (𝓕⁻ f))) n = f n
  rw [periodicKernel_periodization _
    (locallySummableIntegerTranslates_schwartz (𝓕⁻ f))]
  change 𝓕 (schwartzFourierInvContinuousMap f : ℝ → ℂ) n = f n
  rw [coe_schwartzFourierInvContinuousMap]
  exact congrFun (f.continuous.fourier_fourierInv_eq f.integrable (𝓕 f).integrable) n

/-- Integer samples of a Schwartz function are summable. -/
theorem summable_schwartz_int (f : 𝓢(ℝ, ℂ)) : Summable (fun n : ℤ => f n) := by
  exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

/-- The resulting genuine lattice kernel is absolutely summable, not merely a
formal sequence of Fourier coefficients. -/
theorem summable_periodicKernel_periodization_fourierInv_schwartz (f : 𝓢(ℝ, ℂ)) :
    Summable (periodicKernel (periodization (schwartzFourierInvContinuousMap f))) := by
  change Summable (periodicKernel (periodization (schwartzContinuousMap (𝓕⁻ f))))
  have heq : periodicKernel (periodization (schwartzContinuousMap (𝓕⁻ f))) =
      fun n : ℤ => f n := by
    funext n
    exact periodicKernel_periodization_fourierInv_schwartz f n
  rw [heq]
  exact summable_schwartz_int f

/-- The self-dual Euclidean Gaussian, with normalization `exp (-π x²)`. -/
def gaussianOne : C(ℝ, ℂ) where
  toFun x := Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)
  continuous_toFun := by fun_prop

/-- The concrete Gaussian periodized symbol. -/
def gaussianPeriodizedSymbol : ℝ → ℂ := periodization gaussianOne

theorem gaussianPeriodizedSymbol_apply (x : ℝ) :
    gaussianPeriodizedSymbol x = ∑' n : ℤ,
      Complex.exp (-(Real.pi : ℂ) * ((x + n : ℝ) : ℂ) ^ 2) := by
  rw [gaussianPeriodizedSymbol, periodization_apply gaussianOne]
  · rfl
  · apply locallySummableIntegerTranslates_of_isBigO one_lt_two
    exact (isLittleO_exp_neg_mul_sq_cocompact
      (a := (Real.pi : ℂ)) (by exact_mod_cast Real.pi_pos) (-2)).isBigO

/-- A completely explicit nontrivial instance: every Fourier coefficient of the
periodized self-dual Gaussian is the Gaussian evaluated at the same integer. -/
theorem periodicKernel_gaussianPeriodizedSymbol (n : ℤ) :
    periodicKernel gaussianPeriodizedSymbol n =
      Complex.exp (-(Real.pi : ℂ) * (n : ℂ) ^ 2) := by
  rw [gaussianPeriodizedSymbol, periodicKernel_periodization_of_isBigO one_lt_two]
  · have h := congrFun (fourier_gaussian_pi (b := (1 : ℂ)) (by norm_num)) n
    simpa [gaussianOne] using h
  · exact (isLittleO_exp_neg_mul_sq_cocompact
      (a := (Real.pi : ℂ)) (by exact_mod_cast Real.pi_pos) (-2)).isBigO

/-- The explicit example is nonzero at the zeroth frequency. -/
@[simp] theorem periodicKernel_gaussianPeriodizedSymbol_zero :
    periodicKernel gaussianPeriodizedSymbol 0 = 1 := by
  rw [periodicKernel_gaussianPeriodizedSymbol]
  norm_num

/-- Compatibility with scalar multiplication on the first argument of a
one-dimensional Fourier coefficient. -/
theorem periodicKernel_mul_const_left (c : ℂ) (m : ℝ → ℂ) (n : ℤ) :
    periodicKernel (fun x => c * m x) n = c * periodicKernel m n := by
  exact fourierCoeffOn.const_mul m c n (show (0 : ℝ) < 1 by norm_num)

/-- A separable symbol on the two-torus obtained by periodizing in each
coordinate independently. -/
def separablePeriodization (f g : C(ℝ, ℂ)) : ℝ → ℝ → ℂ :=
  fun x y => periodization f x * periodization g y

/-- Exact two-index bridge for a separable Euclidean kernel.  The `Fin 2`
index is not silently replaced by a Euclidean norm: coordinate `0` is paired
with the outer/root `x` integral and coordinate `1` with the inner `y`
integral. -/
theorem periodicKernel2_separablePeriodization (f g : C(ℝ, ℂ))
    (hf : LocallySummableIntegerTranslates f)
    (hg : LocallySummableIntegerTranslates g) (n : Fin 2 → ℤ) :
    periodicKernel2 (separablePeriodization f g) n =
      𝓕 (f : ℝ → ℂ) (n 0) * 𝓕 (g : ℝ → ℂ) (n 1) := by
  unfold periodicKernel2
  change (∫ x in (0 : ℝ)..1, periodicPhase (n 0) x *
    periodicKernel (fun y => periodization f x * periodization g y) (n 1)) = _
  simp only [periodicKernel_mul_const_left, periodicKernel_periodization g hg]
  rw [show (fun x => periodicPhase (n 0) x *
      (periodization f x * 𝓕 (g : ℝ → ℂ) (n 1))) =
      (fun x => (periodicPhase (n 0) x * periodization f x) *
        𝓕 (g : ℝ → ℂ) (n 1)) by
    funext x
    ring]
  rw [intervalIntegral.integral_mul_const]
  simp only [periodicPhase_eq_fourier]
  rw [← periodicKernel_eq_integral, periodicKernel_periodization f hf]

/-- The two-index inverse-Fourier corollary for two Schwartz symbols.  Both
coordinates use the same unscaled `2π`-normalized Euclidean transform as the
one-dimensional theorem. -/
theorem periodicKernel2_separablePeriodization_fourierInv_schwartz
    (f g : 𝓢(ℝ, ℂ)) (n : Fin 2 → ℤ) :
    periodicKernel2 (separablePeriodization (schwartzFourierInvContinuousMap f)
      (schwartzFourierInvContinuousMap g)) n = f (n 0) * g (n 1) := by
  have hf := locallySummableIntegerTranslates_schwartz (𝓕⁻ f)
  have hg := locallySummableIntegerTranslates_schwartz (𝓕⁻ g)
  change periodicKernel2 (separablePeriodization
    (schwartzContinuousMap (𝓕⁻ f)) (schwartzContinuousMap (𝓕⁻ g))) n = _
  rw [periodicKernel2_separablePeriodization _ _ hf hg]
  change (𝓕 (schwartzFourierInvContinuousMap f : ℝ → ℂ) (n 0)) *
    (𝓕 (schwartzFourierInvContinuousMap g : ℝ → ℂ) (n 1)) = _
  rw [coe_schwartzFourierInvContinuousMap, coe_schwartzFourierInvContinuousMap]
  rw [congrFun (f.continuous.fourier_fourierInv_eq f.integrable (𝓕 f).integrable) (n 0)]
  rw [congrFun (g.continuous.fourier_fourierInv_eq g.integrable (𝓕 g).integrable) (n 1)]

/-- Pointwise formula for the separable periodization. -/
theorem separablePeriodization_apply (f g : C(ℝ, ℂ))
    (hf : LocallySummableIntegerTranslates f)
    (hg : LocallySummableIntegerTranslates g) (x y : ℝ) :
    separablePeriodization f g x y =
      (∑' j : ℤ, f (x + j)) * (∑' k : ℤ, g (y + k)) := by
  rw [separablePeriodization, periodization_apply f hf, periodization_apply g hg]


end

end DiscreteMikhlin
