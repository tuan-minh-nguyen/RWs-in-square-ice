import SquareIce.Analysis.FejerCircle
import SquareIce.Analysis.DiscreteMikhlin

/-!
# Constructive Fejér approximation for regular periodic symbols

This module contains the line/circle dictionary for the ordinary symmetric
Fejér means.  The public Fejér-kernel proof in `FejerCircle` is used only for
continuous symbols.  No statement about the discontinuous reciprocal sawtooth
is made here.
-/

open scoped BigOperators Topology Real ComplexConjugate
open Filter MeasureTheory Set
open Complex

namespace SquareIce.Analysis.RegularFejer

noncomputable section

private def periodicContinuousMap {m : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hmc : Continuous m) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨hm.lift, Continuous.quotient_lift hmc (by
    intro a b hab
    obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp (Quotient.sound hab)
    exact (hm.zsmul k _).symm.trans (congr_arg m (add_eq_of_eq_neg_add hk)))⟩

private lemma fourierCoeff_periodicContinuousMap {m : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hmc : Continuous m) (n : ℤ) :
    fourierCoeff (periodicContinuousMap hm hmc) n =
      DiscreteMikhlin.periodicKernel m n := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add, periodicContinuousMap, smul_eq_mul]
  norm_num [DiscreteMikhlin.periodicKernel_eq_integral]
  apply intervalIntegral.integral_congr
  intro x hx
  rfl

/-- The triangular weight at frequency `n` in the `N`th symmetric Fejér mean.
The natural subtraction makes it zero outside `[-N,N]`. -/
def fejerWeight (N : ℕ) (n : ℤ) : ℂ :=
  (((N + 1 - n.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ))

/-- The finite trigonometric polynomial with coefficients `fejerWeight N n * K n`. -/
def fejerLinePolynomial (K : ℤ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ AddCircle.fourierIndices N,
    fejerWeight N n * K n * fourier n (x : AddCircle (1 : ℝ))

/-- The constructive line-symbol sequence attached to a one-periodic symbol. -/
def regularFejerSymbol (m : ℝ → ℂ) (N : ℕ) : ℝ → ℂ :=
  fejerLinePolynomial (DiscreteMikhlin.periodicKernel m) N

private lemma regularFejerSymbol_eq_fejerMean {m : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hmc : Continuous m) (N : ℕ) (x : ℝ) :
    regularFejerSymbol m N x =
      AddCircle.fejerMean (periodicContinuousMap hm hmc) N (x : AddCircle (1 : ℝ)) := by
  rw [AddCircle.fejerMean_eq_weighted_fourier_sum]
  unfold regularFejerSymbol fejerLinePolynomial fejerWeight
  apply Finset.sum_congr rfl
  intro n hn
  rw [fourierCoeff_periodicContinuousMap]

private lemma periodic_regularFejerSymbol (m : ℝ → ℂ) (N : ℕ) :
    Function.Periodic (regularFejerSymbol m N) 1 := by
  intro x
  unfold regularFejerSymbol fejerLinePolynomial
  simp

private lemma hasDerivAt_fourier_coe (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => fourier n (y : AddCircle (1 : ℝ)))
      ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
        fourier n (x : AddCircle (1 : ℝ))) x := by
  have hlin : HasDerivAt
      (fun y : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * (y : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) x := by
    simpa using (hasDerivAt_id x).ofReal_comp.const_mul
      (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))
  have h := hlin.cexp
  simp only [fourier_coe_apply]
  convert h using 1 <;> norm_num <;> ring

private lemma hasDerivAt_fejerLinePolynomial (K : ℤ → ℂ) (N : ℕ) (x : ℝ) :
    HasDerivAt (fejerLinePolynomial K N)
      (∑ n ∈ AddCircle.fourierIndices N,
        fejerWeight N n * K n *
          ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
            fourier n (x : AddCircle (1 : ℝ)))) x := by
  unfold fejerLinePolynomial
  have h := HasDerivAt.sum (u := AddCircle.fourierIndices N)
    (fun n hn => (hasDerivAt_fourier_coe n x).const_mul
      (fejerWeight N n * K n))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [] with y
  simp


private lemma hasDerivAt_fejerLinePolynomial_compact (K : ℤ → ℂ) (N : ℕ) (x : ℝ) :
    HasDerivAt (fejerLinePolynomial K N)
      (fejerLinePolynomial
        (fun n => (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * K n) N x) x := by
  have heq :
      fejerLinePolynomial
        (fun n => (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * K n) N x =
      ∑ n ∈ AddCircle.fourierIndices N,
        fejerWeight N n * K n *
          ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
            fourier n (x : AddCircle (1 : ℝ))) := by
    unfold fejerLinePolynomial
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [heq]
  exact hasDerivAt_fejerLinePolynomial K N x

private lemma periodicKernel_second_derivative_zero
    {m₁ m₂ : ℝ → ℂ} (hm₁ : Function.Periodic m₁ 1)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x) (hm₂ : Continuous m₂) :
    DiscreteMikhlin.periodicKernel m₂ 0 = 0 := by
  rw [DiscreteMikhlin.periodicKernel_eq_integral]
  simp only [neg_zero, fourier_zero, one_mul]
  have hint : (∫ x in (0 : ℝ)..1, m₂ x) = m₁ 1 - m₁ 0 :=
    intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := 1) m₁
      (funext fun x => (hder₁ x).deriv)
      (fun x _ => (hder₁ x).differentiableAt) hm₂.continuousOn
  have hend : m₁ 1 = m₁ 0 := by simpa using hm₁ 0
  rw [hend, sub_self] at hint
  simpa using hint

private lemma periodic_second {m₁ m₂ : ℝ → ℂ}
    (hm₁ : Function.Periodic m₁ 1) (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x) :
    Function.Periodic m₂ 1 := by
  have hd : Differentiable ℝ m₁ := fun x => (hder₁ x).differentiableAt
  have hp := DiscreteMikhlin.periodic_deriv hm₁ hd
  have heq : deriv m₁ = m₂ := funext fun x => (hder₁ x).deriv
  rwa [heq] at hp

private lemma second_frequency_multiplication
    {m m₁ m₂ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) (n : ℤ) :
    (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
        ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
          DiscreteMikhlin.periodicKernel m n) =
      DiscreteMikhlin.periodicKernel m₂ n := by
  by_cases hn : n = 0
  · subst n
    simp [periodicKernel_second_derivative_zero hm₁ hder₁ hm₂]
  · rw [DiscreteMikhlin.fourierCoeffOn_eq_second_derivative
      hm hm₁ hder hder₁ hm₂ hn]
    have ha : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ 2 ≠ 0 := by
      simp [hn, Real.pi_ne_zero]
    field_simp
    ring
    rfl

private lemma hasDerivAt_second_regularFejerSymbol
    {m m₁ m₂ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) (N : ℕ) (x : ℝ) :
    HasDerivAt
      (fejerLinePolynomial
        (fun n => (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
          DiscreteMikhlin.periodicKernel m n) N)
      (regularFejerSymbol m₂ N x) x := by
  have h := hasDerivAt_fejerLinePolynomial_compact
    (fun n => (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
      DiscreteMikhlin.periodicKernel m n) N x
  have heq :
      fejerLinePolynomial
        (fun n => (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
          ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
            DiscreteMikhlin.periodicKernel m n)) N x =
      regularFejerSymbol m₂ N x := by
    unfold regularFejerSymbol fejerLinePolynomial
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only
    rw [second_frequency_multiplication hm hm₁ hder hder₁ hm₂]
  rw [← heq]
  exact h

private lemma continuous_regularFejerSymbol (m : ℝ → ℂ) (N : ℕ) : Continuous (regularFejerSymbol m N) := by
  exact continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_fejerLinePolynomial_compact
      (DiscreteMikhlin.periodicKernel m) N x).continuousAt

/-- The second derivative of the constructed Fejér polynomial is literally the
same construction applied to the continuous second derivative, including mode
zero. -/
theorem hasDerivAt_deriv_regularFejerSymbol
    {m m₁ m₂ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) (N : ℕ) (x : ℝ) :
    HasDerivAt (deriv (regularFejerSymbol m N)) (regularFejerSymbol m₂ N x) x := by
  have hfun : deriv (regularFejerSymbol m N) =
      fejerLinePolynomial
        (fun n => (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
          DiscreteMikhlin.periodicKernel m n) N := by
    funext y
    exact (hasDerivAt_fejerLinePolynomial_compact
      (DiscreteMikhlin.periodicKernel m) N y).deriv
  rw [hfun]
  exact hasDerivAt_second_regularFejerSymbol hm hm₁ hder hder₁ hm₂ N x

private lemma fourierCoeff_fejerMean {m : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hmc : Continuous m) (N : ℕ) (n : ℤ) :
    fourierCoeff
        (fun x : AddCircle (1 : ℝ) =>
          AddCircle.fejerMean (periodicContinuousMap hm hmc) N x) n =
      fejerWeight N n * fourierCoeff (periodicContinuousMap hm hmc) n := by
  classical
  have hfun :
      (fun x : AddCircle (1 : ℝ) =>
        AddCircle.fejerMean (periodicContinuousMap hm hmc) N x) =
      ∑ k ∈ AddCircle.fourierIndices N, fun x =>
        fejerWeight N k * fourierCoeff (periodicContinuousMap hm hmc) k *
          fourier k x := by
    funext x
    simpa only [Finset.sum_apply, fejerWeight] using
      AddCircle.fejerMean_eq_weighted_fourier_sum
        (periodicContinuousMap hm hmc) N x
  rw [hfun, fourierCoeff.sum]
  · simp only [Finset.sum_apply]
    simp_rw [fourierCoeff.const_mul, fourierCoeff_fourier]
    by_cases hn : n.natAbs ≤ N
    · have hmem := (AddCircle.mem_fourierIndices_iff_natAbs_le N n).mpr hn
      simp [Pi.single_apply, hmem]
    · have hmem : n ∉ AddCircle.fourierIndices N := by
        simpa [AddCircle.mem_fourierIndices_iff_natAbs_le] using hn
      have hsub : N + 1 - n.natAbs = 0 := by omega
      simp [Pi.single_apply, hmem, fejerWeight, hsub]
  · intro k hk
    have hcont : Continuous (fun x : AddCircle (1 : ℝ) =>
        fejerWeight N k * fourierCoeff (periodicContinuousMap hm hmc) k *
          fourier k x) := by fun_prop
    rw [← integrableOn_univ]
    exact hcont.locallyIntegrable.integrableOn_isCompact isCompact_univ

/-- Every Fourier coefficient of the constructive line Fejér symbol is exactly
its original coefficient multiplied by the triangular Fejér weight. -/
theorem periodicKernel_regularFejerSymbol
    {m : ℝ → ℂ} (hm : Function.Periodic m 1) (hmc : Continuous m) (N : ℕ) (n : ℤ) :
    DiscreteMikhlin.periodicKernel (regularFejerSymbol m N) n =
      fejerWeight N n * DiscreteMikhlin.periodicKernel m n := by
  let hper := periodic_regularFejerSymbol m N
  let hcont := continuous_regularFejerSymbol m N
  calc
    DiscreteMikhlin.periodicKernel (regularFejerSymbol m N) n =
        fourierCoeff (periodicContinuousMap hper hcont) n :=
      (fourierCoeff_periodicContinuousMap hper hcont n).symm
    _ = fourierCoeff
        (fun x : AddCircle (1 : ℝ) =>
          AddCircle.fejerMean (periodicContinuousMap hm hmc) N x) n := by
      congr 1
      funext x
      refine Quotient.inductionOn' x ?_
      intro y
      exact regularFejerSymbol_eq_fejerMean hm hmc N y
    _ = fejerWeight N n * fourierCoeff (periodicContinuousMap hm hmc) n :=
      fourierCoeff_fejerMean hm hmc N n
    _ = fejerWeight N n * DiscreteMikhlin.periodicKernel m n := by
      rw [fourierCoeff_periodicContinuousMap]


theorem tendstoUniformly_regularFejerSymbol {m : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hmc : Continuous m) :
    TendstoUniformly (fun N (x : ℝ) => regularFejerSymbol m N x) m atTop := by
  have h := AddCircle.tendstoUniformly_fejerMean (periodicContinuousMap hm hmc)
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with N hN
  intro x
  have hx := hN (x : AddCircle (1 : ℝ))
  change dist (m x)
    (AddCircle.fejerMean (periodicContinuousMap hm hmc) N (x : AddCircle (1 : ℝ))) < ε at hx
  rwa [← regularFejerSymbol_eq_fejerMean hm hmc N x] at hx

/-- The interval `L¹` error between two line symbols. -/
def secondDerivativeL1Error (f g : ℝ → ℂ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ‖f x - g x‖

/-- Uniform Fejér approximation of the continuous second derivative gives zero
`L¹(0,1)` error for the second derivatives of the constructed line symbols. -/
theorem tendsto_secondDerivativeL1Error_regularFejerSymbol
    {m₁ m₂ : ℝ → ℂ} (hm₁ : Function.Periodic m₁ 1)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x) (hm₂ : Continuous m₂) :
    Tendsto (fun N => secondDerivativeL1Error (regularFejerSymbol m₂ N) m₂)
      atTop (𝓝 0) := by
  let hm₂per : Function.Periodic m₂ 1 := periodic_second hm₁ hder₁
  have hu := tendstoUniformly_regularFejerSymbol hm₂per hm₂
  rw [Metric.tendstoUniformly_iff] at hu
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huε := hu (ε / 2) (half_pos hε)
  rcases eventually_atTop.1 huε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hnonneg : 0 ≤ secondDerivativeL1Error (regularFejerSymbol m₂ n) m₂ := by
    unfold secondDerivativeL1Error
    exact intervalIntegral.integral_nonneg zero_le_one
      (fun x hx => norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hc : Continuous (fun x => ‖regularFejerSymbol m₂ n x - m₂ x‖) :=
    ((continuous_regularFejerSymbol m₂ n).sub hm₂).norm
  have hbound : secondDerivativeL1Error (regularFejerSymbol m₂ n) m₂ ≤ ε / 2 := by
    unfold secondDerivativeL1Error
    calc
      (∫ x in (0 : ℝ)..1, ‖regularFejerSymbol m₂ n x - m₂ x‖) ≤
          ∫ _x in (0 : ℝ)..1, ε / 2 := by
        apply intervalIntegral.integral_mono_on zero_le_one
          (hc.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
        intro x hx
        have h := hN n hn x
        simpa only [dist_eq_norm, norm_sub_rev] using h.le
      _ = ε / 2 := by simp
  linarith


/-- The finite summable raw coefficient sequence of the `N`th Fejér mean. -/
def regularFejerKernel (m : ℝ → ℂ) (N : ℕ) (n : ℤ) : ℂ :=
  fejerWeight N n * DiscreteMikhlin.periodicKernel m n

private lemma fejerWeight_eq_zero_of_not_mem {N : ℕ} {n : ℤ}
    (hn : n ∉ AddCircle.fourierIndices N) : fejerWeight N n = 0 := by
  have hnat : ¬n.natAbs ≤ N := by
    intro h
    exact hn ((AddCircle.mem_fourierIndices_iff_natAbs_le N n).mpr h)
  have hsub : N + 1 - n.natAbs = 0 := by omega
  simp [fejerWeight, hsub]

/-- The Fejér mean preserves the zero Fourier coefficient exactly. -/
theorem regularFejerKernel_zero (m : ℝ → ℂ) (N : ℕ) :
    regularFejerKernel m N 0 = DiscreteMikhlin.periodicKernel m 0 := by
  have hN : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
  simp [regularFejerKernel, fejerWeight, hN]

/-- Every constructive Fejér kernel has support in the explicit finite symmetric
frequency window and hence is summable. -/
theorem summable_regularFejerKernel (m : ℝ → ℂ) (N : ℕ) :
    Summable (regularFejerKernel m N) := by
  apply summable_of_ne_finset_zero (s := AddCircle.fourierIndices N)
  intro n hn
  simp [regularFejerKernel, fejerWeight_eq_zero_of_not_mem hn]

/-- The normalized second-difference multiplier at one frequency. -/
def quadraticFrequency (n : ℤ) : ℝ :=
  ((2 * Real.pi * |(n : ℝ)|) ^ 2)⁻¹

/-- The complete nonzero quadratic tail, excluding the zero mode rather than
assigning it a finite-placeholder value. -/
def quadraticTail : ℝ :=
  ∑' n : {n : ℤ // n ≠ 0}, quadraticFrequency n

private lemma summable_quadraticFrequency : Summable quadraticFrequency := by
  have hs := (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left
    (1 / (2 * Real.pi) ^ 2)
  apply hs.congr
  intro n
  simp [quadraticFrequency, mul_pow, sq_abs, mul_inv, one_div]
  ring

private lemma summable_quadraticFrequency_ne_zero :
    Summable (fun n : {n : ℤ // n ≠ 0} => quadraticFrequency n) :=
  summable_quadraticFrequency.comp_injective Subtype.val_injective

private lemma tsum_quadraticFrequency_eq_quadraticTail :
    (∑' n : ℤ, quadraticFrequency n) = quadraticTail := by
  unfold quadraticTail
  calc
    (∑' n : ℤ, quadraticFrequency n) =
        ∑' n : ℤ, {n : ℤ | n ≠ 0}.indicator quadraticFrequency n := by
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · subst n
        simp [Set.indicator, quadraticFrequency]
      · simp [Set.indicator, hn]
    _ = ∑' n : {n : ℤ // n ≠ 0}, quadraticFrequency n :=
      (tsum_subtype {n : ℤ | n ≠ 0} quadraticFrequency).symm

private lemma quadraticTail_nonneg : 0 ≤ quadraticTail := by
  unfold quadraticTail
  apply tsum_nonneg
  intro n
  unfold quadraticFrequency
  positivity


private lemma periodic_fejerLinePolynomial (K : ℤ → ℂ) (N : ℕ) :
    Function.Periodic (fejerLinePolynomial K N) 1 := by
  intro x
  unfold fejerLinePolynomial
  simp

private lemma periodicKernel_sub_of_continuous {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    DiscreteMikhlin.periodicKernel (f - g) n =
      DiscreteMikhlin.periodicKernel f n - DiscreteMikhlin.periodicKernel g n := by
  simp_rw [DiscreteMikhlin.periodicKernel_eq_integral, Pi.sub_apply, mul_sub]
  apply intervalIntegral.integral_sub
  · exact (show Continuous (fun x : ℝ =>
      fourier (-n) (x : AddCircle (1 : ℝ)) * f x) by fun_prop).intervalIntegrable 0 1
  · exact (show Continuous (fun x : ℝ =>
      fourier (-n) (x : AddCircle (1 : ℝ)) * g x) by fun_prop).intervalIntegrable 0 1

private lemma norm_regularFejerKernel_sub_le
    {m m₁ m₂ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) (N : ℕ) (n : ℤ) :
    ‖regularFejerKernel m N n - DiscreteMikhlin.periodicKernel m n‖ ≤
      secondDerivativeL1Error (regularFejerSymbol m₂ N) m₂ * quadraticFrequency n := by
  by_cases hn : n = 0
  · subst n
    simp [regularFejerKernel_zero, quadraticFrequency]
  · have hmc : Continuous m := continuous_iff_continuousAt.mpr
      (fun x => (hder x).continuousAt)
    have hfirst : ∀ x, HasDerivAt (regularFejerSymbol m N - m)
        ((fejerLinePolynomial
          (fun k => (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) *
            DiscreteMikhlin.periodicKernel m k) N - m₁) x) x := by
      intro x
      exact (hasDerivAt_fejerLinePolynomial_compact
        (DiscreteMikhlin.periodicKernel m) N x).sub (hder x)
    have hsecond : ∀ x, HasDerivAt
        (fejerLinePolynomial
          (fun k => (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) *
            DiscreteMikhlin.periodicKernel m k) N - m₁)
        ((regularFejerSymbol m₂ N - m₂) x) x := by
      intro x
      exact (hasDerivAt_second_regularFejerSymbol
        hm hm₁ hder hder₁ hm₂ N x).sub (hder₁ x)
    have hbound := DiscreteMikhlin.norm_periodicKernel_le
      (m := regularFejerSymbol m N - m)
      (m₁ := fejerLinePolynomial
        (fun k => (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) *
          DiscreteMikhlin.periodicKernel m k) N - m₁)
      (m₂ := regularFejerSymbol m₂ N - m₂)
      ((periodic_regularFejerSymbol m N).sub hm)
      ((periodic_fejerLinePolynomial _ N).sub hm₁)
      hfirst hsecond ((continuous_regularFejerSymbol m₂ N).sub hm₂) hn
    change ‖regularFejerKernel m N n - DiscreteMikhlin.periodicKernel m n‖ ≤ _
    rw [show regularFejerKernel m N n =
        DiscreteMikhlin.periodicKernel (regularFejerSymbol m N) n from
      (periodicKernel_regularFejerSymbol hm hmc N n).symm]
    rw [← periodicKernel_sub_of_continuous
      (continuous_regularFejerSymbol m N) hmc]
    simpa only [secondDerivativeL1Error, quadraticFrequency, Pi.sub_apply,
      div_eq_mul_inv] using hbound

/-- **Exact regular Fejér raw-kernel majorant.**  The zero mode cancels
identically; every nonzero mode is bounded by the actual `L¹(0,1)` norm of the
second-derivative error times the native quadratic multiplier. -/
theorem tsum_norm_regularFejerKernel_sub_le
    {m m₁ m₂ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) (N : ℕ) :
    (∑' n : ℤ, ‖regularFejerKernel m N n - DiscreteMikhlin.periodicKernel m n‖) ≤
      secondDerivativeL1Error (regularFejerSymbol m₂ N) m₂ * quadraticTail := by
  have hK : Summable (DiscreteMikhlin.periodicKernel m) :=
    DiscreteMikhlin.summable_periodicKernel hm hm₁ hder hder₁ hm₂
  have hnorm : Summable (fun n : ℤ =>
      ‖regularFejerKernel m N n - DiscreteMikhlin.periodicKernel m n‖) :=
    ((summable_regularFejerKernel m N).sub hK).norm
  have hmajor : Summable (fun n : ℤ =>
      secondDerivativeL1Error (regularFejerSymbol m₂ N) m₂ * quadraticFrequency n) :=
    summable_quadraticFrequency.mul_left _
  calc
    (∑' n : ℤ, ‖regularFejerKernel m N n - DiscreteMikhlin.periodicKernel m n‖) ≤
        ∑' n : ℤ, secondDerivativeL1Error (regularFejerSymbol m₂ N) m₂ *
          quadraticFrequency n :=
      hnorm.tsum_le_tsum
        (norm_regularFejerKernel_sub_le hm hm₁ hder hder₁ hm₂ N) hmajor
    _ = secondDerivativeL1Error (regularFejerSymbol m₂ N) m₂ *
        (∑' n : ℤ, quadraticFrequency n) := tsum_mul_left
    _ = secondDerivativeL1Error (regularFejerSymbol m₂ N) m₂ * quadraticTail := by
      rw [tsum_quadraticFrequency_eq_quadraticTail]

/-- The genuine `ℓ¹(ℤ)` Fejér kernel error tends to zero for any globally
second-differentiable symbol with periodic value and first derivative and
continuous second derivative. -/
theorem tendsto_tsum_norm_regularFejerKernel_sub
    {m m₁ m₂ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) :
    Tendsto (fun N : ℕ =>
      ∑' n : ℤ, ‖regularFejerKernel m N n - DiscreteMikhlin.periodicKernel m n‖)
      atTop (𝓝 0) := by
  apply squeeze_zero
    (fun N => tsum_nonneg (fun n => norm_nonneg _))
    (tsum_norm_regularFejerKernel_sub_le hm hm₁ hder hder₁ hm₂)
  have hD := (tendsto_secondDerivativeL1Error_regularFejerSymbol
    hm₁ hder₁ hm₂).mul_const quadraticTail
  simpa using hD

end

end SquareIce.Analysis.RegularFejer
