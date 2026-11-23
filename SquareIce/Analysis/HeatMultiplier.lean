import Mathlib

/-!
# Self-contained checked heat-kernel inputs for `lem:mult`

This file concatenates the five development modules in dependency order.
The actual return integral and all summability hypotheses remain explicit.
It proves the heat-kernel layer only; the separate Bessel instantiation and
Mikhlin/transference steps are documented in `README.md`. -/

/-! ## Source module: `MassiveHeat.lean` -/

set_option maxHeartbeats 800000

/-!
# Deterministic heat-kernel inputs for `lem:mult`

This file proves three analytical inputs used in the proof of the massive
multiplier/convolution lemma:

* the exact total variation of a summable symmetric sequence which is
  nonincreasing on the nonnegative integers;
* the Laplace time integrals for the `(1+s)^(-1/2)` and `(1+s)⁻¹`
  heat-difference envelopes, including the sharp `μ^(-1/2)` scaling;
* the Gaussian return-amplitude bound for the actual one-dimensional
  continuous-time simple random walk symbol `exp (-2s(1-cos θ))`.

No multiplier `L^p` theorem, Bessel unimodality theorem, transference theorem,
or identification with a stationary square-ice measure is asserted here.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveHeat

noncomputable section

/-- Positive-side successive differences of a summable sequence telescope to
its value at zero. -/
theorem hasSum_nat_differences {f : ℤ → ℝ} (hf : Summable f) :
    HasSum (fun n : ℕ => f (n : ℤ) - f ((n : ℤ) + 1)) (f 0) := by
  have hpos : Summable (fun n : ℕ => f (n : ℤ)) := by
    simpa only [Function.comp_def] using
      hf.comp_injective (f := f) Nat.cast_injective
  have hshift : Summable (fun n : ℕ => f ((n : ℤ) + 1)) := by
    have h := (summable_nat_add_iff 1 (f := fun n : ℕ => f (n : ℤ))).2 hpos
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hg : Summable (fun n : ℕ => f (n : ℤ) - f ((n : ℤ) + 1)) := hpos.sub hshift
  apply (hg.hasSum_iff_tendsto_nat).2
  apply Tendsto.congr (f₁ := fun n : ℕ => f 0 - f (n : ℤ))
  · intro n
    symm
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
      (Finset.sum_range_sub' (fun n : ℕ => f (n : ℤ)) n)
  · simpa using
      (tendsto_const_nhds.sub hpos.tendsto_atTop_zero :
        Tendsto (fun n : ℕ => f 0 - f (n : ℤ)) atTop (𝓝 (f 0 - 0)))

/-- If a summable real sequence is even and nonincreasing on `ℕ`, then its
adjacent forward differences are absolutely summable and their total variation
is exactly twice the central value.  The two halves of `ℤ` telescope
independently; no finite-support or nonnegative-mass assumption is needed. -/
theorem hasSum_abs_adjacent_differences {f : ℤ → ℝ}
    (hf : Summable f) (heven : ∀ k : ℤ, f (-k) = f k)
    (hmono : ∀ n : ℕ, f ((n : ℤ) + 1) ≤ f (n : ℤ)) :
    HasSum (fun k : ℤ => |f (k + 1) - f k|) (2 * f 0) := by
  have hdiff := hasSum_nat_differences hf
  have hpos : HasSum (fun n : ℕ => |f ((n : ℤ) + 1) - f (n : ℤ)|) (f 0) := by
    apply hdiff.congr_fun
    intro n
    simpa only [neg_sub] using abs_of_nonpos (sub_nonpos.mpr (hmono n))
  have hneg : HasSum
      (fun n : ℕ => |f (-((n : ℤ) + 1) + 1) - f (-((n : ℤ) + 1))|) (f 0) := by
    apply hdiff.congr_fun
    intro n
    have harg : -((n : ℤ) + 1) + 1 = -(n : ℤ) := by ring
    rw [harg, heven (n : ℤ), heven ((n : ℤ) + 1)]
    exact abs_of_nonneg (sub_nonneg.mpr (hmono n))
  have h := HasSum.of_nat_of_neg_add_one
    (f := fun k : ℤ => |f (k + 1) - f k|) hpos hneg
  simpa only [two_mul] using h

/-- Summable total variation, in a form convenient for an `ℓ¹` estimate. -/
theorem summable_abs_adjacent_differences {f : ℤ → ℝ}
    (hf : Summable f) (heven : ∀ k : ℤ, f (-k) = f k)
    (hmono : ∀ n : ℕ, f ((n : ℤ) + 1) ≤ f (n : ℤ)) :
    Summable (fun k : ℤ => |f (k + 1) - f k|) :=
  (hasSum_abs_adjacent_differences hf heven hmono).summable

/-- The exact `ℓ¹` translation-difference formula. -/
theorem tsum_abs_adjacent_differences {f : ℤ → ℝ}
    (hf : Summable f) (heven : ∀ k : ℤ, f (-k) = f k)
    (hmono : ∀ n : ℕ, f ((n : ℤ) + 1) ≤ f (n : ℤ)) :
    (∑' k : ℤ, |f (k + 1) - f k|) = 2 * f 0 :=
  (hasSum_abs_adjacent_differences hf heven hmono).tsum_eq

/-- The damped first-difference heat envelope. -/
def firstDifferenceWeight (μ s : ℝ) : ℝ :=
  Real.exp (-(μ * s)) * (1 + s) ^ (-1 / 2 : ℝ)

/-- The damped second-difference heat envelope. -/
def secondDifferenceWeight (μ s : ℝ) : ℝ :=
  Real.exp (-(μ * s)) * (1 + s)⁻¹

/-- First-difference envelope integrability, with no small-mass restriction. -/
theorem integrable_firstDifferenceWeight {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (firstDifferenceWeight μ) (Ioi 0) := by
  have hg : IntegrableOn (fun s : ℝ => s ^ (-1 / 2 : ℝ) * Real.exp (-(μ * s)))
      (Ioi 0) := by
    simpa using
      (integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := (-1 / 2 : ℝ)) (p := (1 : ℝ)) (b := μ)
        (by norm_num : -1 < (-1 / 2 : ℝ)) zero_lt_one hμ)
  unfold firstDifferenceWeight
  apply hg.mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    have hcont : Continuous (fun s : ℝ => Real.exp (-(μ * s))) := by fun_prop
    have hpow : ContinuousOn (fun s : ℝ => (1 + s) ^ (-1 / 2 : ℝ)) (Ioi 0) := by
      apply ContinuousOn.rpow_const (by fun_prop)
      intro s hs
      left
      change 0 < s at hs
      positivity
    exact hcont.continuousOn.mul hpow
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    have hs0 : 0 < s := hs
    have hbase : (1 + s) ^ (-1 / 2 : ℝ) ≤ s ^ (-1 / 2 : ℝ) :=
      (Real.rpow_le_rpow_iff_of_neg (by positivity) hs0 (by norm_num)).2 (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hbase (Real.exp_nonneg _)
    exact mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (by positivity) _)

/-- The exact Gamma-integral bound behind
`∫ e^(-μs)(1+s)^(-1/2) ds ≲ μ^(-1/2)`. -/
theorem integral_firstDifferenceWeight_le {μ : ℝ} (hμ : 0 < μ) :
    (∫ s in Ioi 0, firstDifferenceWeight μ s) ≤
      (1 / μ) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
  have hg : IntegrableOn (fun s : ℝ => s ^ (-1 / 2 : ℝ) * Real.exp (-(μ * s)))
      (Ioi 0) := by
    simpa using
      (integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := (-1 / 2 : ℝ)) (p := (1 : ℝ)) (b := μ)
        (by norm_num : -1 < (-1 / 2 : ℝ)) zero_lt_one hμ)
  unfold firstDifferenceWeight
  calc
    (∫ s in Ioi 0, Real.exp (-(μ * s)) * (1 + s) ^ (-1 / 2 : ℝ)) ≤
        ∫ s in Ioi 0, s ^ (-1 / 2 : ℝ) * Real.exp (-(μ * s)) := by
      apply MeasureTheory.integral_mono_of_nonneg
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        change 0 < s at hs
        exact mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (by positivity) _)
      · exact hg
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        change 0 < s at hs
        have hbase : (1 + s) ^ (-1 / 2 : ℝ) ≤ s ^ (-1 / 2 : ℝ) :=
          (Real.rpow_le_rpow_iff_of_neg (by positivity) hs (by norm_num)).2 (by linarith)
        simpa only [mul_comm] using
          mul_le_mul_of_nonneg_left hbase (Real.exp_nonneg (-(μ * s)))
    _ = (1 / μ) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
      have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi
        (a := (1 / 2 : ℝ)) (r := μ) one_half_pos hμ
      norm_num at hgamma ⊢
      exact hgamma

/-- Equivalent square-root form, with `Γ(1/2)=√π`. -/
theorem integral_firstDifferenceWeight_le_sqrt {μ : ℝ} (hμ : 0 < μ) :
    (∫ s in Ioi 0, firstDifferenceWeight μ s) ≤ √(Real.pi / μ) := by
  have h := integral_firstDifferenceWeight_le hμ
  rw [Real.Gamma_one_half_eq] at h
  convert h using 1
  rw [Real.sqrt_eq_rpow, Real.div_rpow (by positivity) (by positivity), one_div μ]
  change (Real.pi ^ (1 / 2 : ℝ)) / μ ^ (1 / 2 : ℝ) =
    (μ⁻¹) ^ (1 / 2 : ℝ) * √Real.pi
  rw [Real.inv_rpow (by positivity), Real.sqrt_eq_rpow]
  simp only [div_eq_inv_mul, mul_comm]

/-- The second-difference envelope is integrable for every positive mass. -/
theorem integrable_secondDifferenceWeight {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (secondDifferenceWeight μ) (Ioi 0) := by
  have hexp : IntegrableOn (fun s : ℝ => Real.exp (-(μ * s))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -μ) (by linarith) 0
  unfold secondDifferenceWeight
  apply hexp.mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    have hcont : Continuous (fun s : ℝ => Real.exp (-(μ * s))) := by fun_prop
    have hinv : ContinuousOn (fun s : ℝ => (1 + s)⁻¹) (Ioi 0) := by
      apply ContinuousOn.inv₀ (by fun_prop)
      intro s hs
      change 0 < s at hs
      positivity
    exact hcont.continuousOn.mul hinv
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 + s))
          (Real.exp_nonneg (-(μ * s)))
    exact mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr (by positivity))

/-- A convenient finite upper bound for the logarithmically divergent
zero-mass limit. -/
theorem integral_secondDifferenceWeight_le {μ : ℝ} (hμ : 0 < μ) :
    (∫ s in Ioi 0, secondDifferenceWeight μ s) ≤ μ⁻¹ := by
  have hexp : IntegrableOn (fun s : ℝ => Real.exp (-(μ * s))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -μ) (by linarith) 0
  unfold secondDifferenceWeight
  calc
    (∫ s in Ioi 0, Real.exp (-(μ * s)) * (1 + s)⁻¹) ≤
        ∫ s in Ioi 0, Real.exp (-(μ * s)) := by
      apply MeasureTheory.integral_mono_of_nonneg
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        change 0 < s at hs
        exact mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr (by positivity))
      · exact hexp
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        change 0 < s at hs
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 + s))
          (Real.exp_nonneg (-(μ * s)))
    _ = μ⁻¹ := by
      rw [show (fun s : ℝ => Real.exp (-(μ * s))) = (fun s => Real.exp ((-μ) * s)) by
        funext s; congr 1; ring]
      rw [integral_exp_mul_Ioi (a := -μ) (by linarith) 0]
      simp

end
end MassiveHeat
end SquareIce

/-! ## Source module: `ReturnAmplitude.lean` -/

/-!
# Return amplitude of the one-dimensional lattice heat kernel

The symbol of the continuous-time simple random walk in the normalization of
`lem:mult` is `exp (-2s(1-cos θ))`.  We prove directly from Jordan's cosine
inequality and the Gaussian integral that its normalized return amplitude is at
most `2 / √(1+s)`.  This does not assume or assert a Bessel-series
identification or a unimodality theorem.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveHeat

noncomputable section

/-- The one-dimensional walk symbol at time `s`. -/
def returnIntegrand (s θ : ℝ) : ℝ :=
  Real.exp (-(2 * s) * (1 - Real.cos θ))

/-- The normalized integral equal to `p_s^(1)(0)` after the standard Fourier
inversion identification. -/
def returnAmplitude (s : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, returnIntegrand s θ

lemma returnIntegrand_continuous (s : ℝ) : Continuous (returnIntegrand s) := by
  unfold returnIntegrand
  fun_prop

lemma returnIntegrand_nonneg (s θ : ℝ) : 0 ≤ returnIntegrand s θ :=
  Real.exp_nonneg _

lemma returnIntegrand_le_one {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) :
    returnIntegrand s θ ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity : 0 ≤ 2 * s))
    (sub_nonneg.mpr (Real.cos_le_one θ))

lemma returnAmplitude_zero : returnAmplitude 0 = 1 := by
  simp [returnAmplitude, returnIntegrand, intervalIntegral.integral_const]
  field_simp [Real.pi_ne_zero]
  ring

lemma returnAmplitude_nonneg (s : ℝ) : 0 ≤ returnAmplitude s := by
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg_of_forall (by linarith [Real.pi_pos])
    (returnIntegrand_nonneg s)

lemma returnAmplitude_le_one {s : ℝ} (hs : 0 ≤ s) : returnAmplitude s ≤ 1 := by
  have hint : (∫ θ in (-Real.pi)..Real.pi, returnIntegrand s θ) ≤
      ∫ _θ in (-Real.pi)..Real.pi, (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    · exact (returnIntegrand_continuous s).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
    · intro θ _hθ
      exact returnIntegrand_le_one hs θ
  rw [returnAmplitude]
  calc
    (2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..Real.pi, returnIntegrand s θ) ≤
        (2 * Real.pi)⁻¹ * (∫ _θ in (-Real.pi)..Real.pi, (1 : ℝ)) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 1 := by
      simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul, mul_one]
      field_simp [Real.pi_ne_zero]
      ring

/-- Jordan's inequality turns the periodic symbol into a Gaussian on the
fundamental interval. -/
lemma returnIntegrand_le_gaussian {s : ℝ} (hs : 0 ≤ s) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    returnIntegrand s θ ≤ Real.exp (-((4 * s) / Real.pi ^ 2) * θ ^ 2) := by
  have habs : |θ| ≤ Real.pi := (abs_le).2 ⟨hθ.1, hθ.2⟩
  have hcos : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by
    linarith [Real.cos_le_one_sub_mul_cos_sq habs]
  have hmul := mul_le_mul_of_nonpos_left hcos
    (neg_nonpos.mpr (by positivity : 0 ≤ 2 * s))
  apply Real.exp_le_exp.mpr
  calc
    -(2 * s) * (1 - Real.cos θ) ≤ -(2 * s) * (2 / Real.pi ^ 2 * θ ^ 2) := hmul
    _ = -((4 * s) / Real.pi ^ 2) * θ ^ 2 := by ring

lemma returnIntegral_le_gaussian {s : ℝ} (hs : 0 < s) :
    (∫ θ in (-Real.pi)..Real.pi, returnIntegrand s θ) ≤
      √(Real.pi / ((4 * s) / Real.pi ^ 2)) := by
  have hb : 0 < (4 * s) / Real.pi ^ 2 := by positivity
  let g : ℝ → ℝ := fun θ => Real.exp (-((4 * s) / Real.pi ^ 2) * θ ^ 2)
  have hg : Integrable g := integrable_exp_neg_mul_sq hb
  calc
    (∫ θ in (-Real.pi)..Real.pi, returnIntegrand s θ) ≤
        ∫ θ in (-Real.pi)..Real.pi, g θ := by
      apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      · exact (returnIntegrand_continuous s).intervalIntegrable _ _
      · exact hg.intervalIntegrable
      · intro θ hθ
        exact returnIntegrand_le_gaussian hs.le hθ
    _ = ∫ θ in Set.Ioc (-Real.pi) Real.pi, g θ :=
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
    _ ≤ ∫ θ : ℝ, g θ := by
      apply MeasureTheory.setIntegral_le_integral hg
      exact Eventually.of_forall (fun θ => Real.exp_nonneg _)
    _ = √(Real.pi / ((4 * s) / Real.pi ^ 2)) := integral_gaussian _

/-- A deliberately simple explicit constant for the Gaussian tail estimate. -/
lemma gaussian_return_le_four_inv_sqrt {s : ℝ} (hs : 0 < s) :
    √(Real.pi / ((4 * s) / Real.pi ^ 2)) ≤ 4 / √s := by
  have hb : 0 < (4 * s) / Real.pi ^ 2 := by positivity
  have hpi3 : Real.pi ^ 3 ≤ (64 : ℝ) := by
    have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 3
    norm_num at h ⊢
    exact h
  have hratio : Real.pi / ((4 * s) / Real.pi ^ 2) ≤ 16 / s := by
    apply (div_le_iff₀ hb).2
    have heq : 16 / s * ((4 * s) / Real.pi ^ 2) = 64 / Real.pi ^ 2 := by
      field_simp [hs.ne', Real.pi_ne_zero]
      ring
    rw [heq]
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).2
    nlinarith
  calc
    √(Real.pi / ((4 * s) / Real.pi ^ 2)) ≤ √(16 / s) := Real.sqrt_le_sqrt hratio
    _ = 4 / √s := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 16)]
      congr 1
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma returnAmplitude_le_inv_sqrt {s : ℝ} (hs : 0 < s) :
    returnAmplitude s ≤ 1 / √s := by
  have hint := returnIntegral_le_gaussian hs
  have hnorm : returnAmplitude s ≤
      (2 * Real.pi)⁻¹ * √(Real.pi / ((4 * s) / Real.pi ^ 2)) :=
    mul_le_mul_of_nonneg_left hint (by positivity)
  have hnext := mul_le_mul_of_nonneg_left (gaussian_return_le_four_inv_sqrt hs)
    (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)
  have hc : (2 * Real.pi)⁻¹ * 4 ≤ 1 := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).2 (by linarith [Real.pi_gt_three])
  apply hnorm.trans (hnext.trans _)
  rw [show (2 * Real.pi)⁻¹ * (4 / √s) = ((2 * Real.pi)⁻¹ * 4) / √s by ring]
  exact div_le_div_of_nonneg_right hc (Real.sqrt_nonneg s)

/-- The desired uniform small-time/large-time return bound, including `s=0`. -/
theorem returnAmplitude_le_two_div_sqrt_one_add {s : ℝ} (hs : 0 ≤ s) :
    returnAmplitude s ≤ 2 / √(1 + s) := by
  have hspos : 0 < 1 + s := by linarith
  have hsqrtpos : 0 < √(1 + s) := Real.sqrt_pos.2 hspos
  by_cases hs1 : s ≤ 1
  · apply (returnAmplitude_le_one hs).trans
    apply (le_div_iff₀ hsqrtpos).2
    have hroot : √(1 + s) ≤ 2 :=
      (Real.sqrt_le_left (by norm_num)).2 (by linarith)
    simpa using hroot
  · have hsge : 1 ≤ s := le_of_not_ge hs1
    have hspos' : 0 < s := zero_lt_one.trans_le hsge
    apply (returnAmplitude_le_inv_sqrt hspos').trans
    have hroot4 : √(1 + s) ≤ √(4 * s) := Real.sqrt_le_sqrt (by linarith)
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hroot : √(1 + s) ≤ 2 * √s := by
      calc
        √(1 + s) ≤ √(4 * s) := hroot4
        _ = 2 * √s := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
    exact (div_le_div_iff₀ (Real.sqrt_pos.2 hspos') hsqrtpos).2 (by simpa using hroot)

end
end MassiveHeat
end SquareIce

/-! ## Source module: `DiscreteConvolution.lean` -/

set_option maxHeartbeats 800000

/-!
# Discrete convolution and translation differences

We work with unbundled summable real sequences on an additive commutative
group.  This avoids assigning the value zero to a non-summable `ℓ¹` norm: all
important estimates carry explicit summability conclusions.  The main results
are the `ℓ¹` Young inequality and the exact identity
`D_b D_a (H * H) = (D_a H) * (D_b H)`.
-/

open scoped BigOperators Topology Real
open Filter

namespace SquareIce
namespace MassiveHeat

noncomputable section

universe u
variable {G : Type u} [AddCommGroup G]

/-- The shear used to pass from the Cauchy product to convolution. -/
def shear : G × G ≃ G × G where
  toFun q := (q.1, q.1 + q.2)
  invFun q := (q.1, q.2 - q.1)
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp

/-- Reflection about `x/2`, its own inverse. -/
def reflect (x : G) : G ≃ G where
  toFun y := x - y
  invFun y := x - y
  left_inv y := by simp
  right_inv y := by simp

/-- Discrete convolution, meaningful at every point under the summability
conclusions below. -/
def discreteConv (f g : G → ℝ) (x : G) : ℝ :=
  ∑' y : G, f y * g (x - y)

/-- Forward translation. -/
def translate (a : G) (f : G → ℝ) (x : G) : ℝ := f (x + a)

/-- Forward translation minus the identity. -/
def difference (a : G) (f : G → ℝ) (x : G) : ℝ := f (x + a) - f x

lemma summable_translate {f : G → ℝ} (hf : Summable f) (a : G) :
    Summable (translate a f) := by
  have h := (Equiv.addRight a).summable_iff (f := f)
  apply h.mpr hf |>.congr
  intro x
  rfl

lemma summable_difference {f : G → ℝ} (hf : Summable f) (a : G) :
    Summable (difference a f) := by
  exact (summable_translate hf a).sub hf

lemma summable_convolution_product {f g : G → ℝ} (hf : Summable f) (hg : Summable g) :
    Summable (fun q : G × G => f q.1 * g (q.2 - q.1)) := by
  have hprod : Summable (fun q : G × G => f q.1 * g q.2) :=
    summable_mul_of_summable_norm hf.norm hg.norm
  apply (shear.summable_iff (f := fun q : G × G => f q.1 * g (q.2 - q.1))).mp
  change Summable (fun q : G × G => f q.1 * g (q.1 + q.2 - q.1))
  simpa only [add_sub_cancel_left] using hprod

lemma summable_convolution_abs_product {f g : G → ℝ}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun q : G × G => |f q.1 * g (q.2 - q.1)|) := by
  have hprod : Summable (fun q : G × G => |f q.1 * g q.2|) := by
    simpa only [Real.norm_eq_abs] using hf.norm.mul_norm hg.norm
  apply (shear.summable_iff (f := fun q : G × G => |f q.1 * g (q.2 - q.1)|)).mp
  change Summable (fun q : G × G => |f q.1 * g (q.1 + q.2 - q.1)|)
  simpa only [add_sub_cancel_left] using hprod

lemma summable_discreteConv_terms {f g : G → ℝ}
    (hf : Summable f) (hg : Summable g) (x : G) :
    Summable (fun y => f y * g (x - y)) := by
  have h := (summable_convolution_product hf hg).prod_symm.prod_factor x
  exact h

lemma summable_discreteConv_abs_terms {f g : G → ℝ}
    (hf : Summable f) (hg : Summable g) (x : G) :
    Summable (fun y => |f y * g (x - y)|) := by
  have h := (summable_convolution_abs_product hf hg).prod_symm.prod_factor x
  exact h

lemma summable_discreteConv {f g : G → ℝ} (hf : Summable f) (hg : Summable g) :
    Summable (discreteConv f g) := by
  have hterms : Summable (fun x : G => ∑' y : G, f y * g (x - y)) := by
    have hs : Summable (fun q : G × G => f q.1 * g (q.2 - q.1)) :=
      summable_convolution_product hf hg
    have hinner : Summable (fun x : G => ∑' y : G, f y * g (x - y)) := hs.prod_symm.prod
    exact hinner
  exact hterms

lemma discreteConv_comm (f g : G → ℝ) (x : G) :
    discreteConv f g x = discreteConv g f x := by
  unfold discreteConv
  calc
    (∑' y : G, f y * g (x - y)) = ∑' y : G, g (x - y) * f (x - (x - y)) := by
      apply tsum_congr
      intro y
      rw [sub_sub_cancel, mul_comm]
    _ = ∑' y : G, g y * f (x - y) := by
      have h := (reflect x).tsum_eq (fun y : G => g y * f (x - y))
      change (∑' y : G, g (x - y) * f (x - (x - y))) = ∑' y : G, g y * f (x - y) at h
      exact h

/-- Absolute summability and the `ℓ¹` Young inequality. -/
theorem summable_abs_discreteConv_and_tsum_le {f g : G → ℝ}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun x => |discreteConv f g x|) ∧
      (∑' x : G, |discreteConv f g x|) ≤
        (∑' x : G, |f x|) * ∑' x : G, |g x| := by
  have hs := summable_convolution_abs_product hf hg
  have hpoint (x : G) : |discreteConv f g x| ≤ ∑' y : G, |f y * g (x - y)| := by
    have hsx := summable_discreteConv_abs_terms hf hg x
    have hnorm : Summable (fun y => ‖f y * g (x - y)‖) := by
      simpa only [Real.norm_eq_abs] using hsx
    have h := norm_tsum_le_tsum_norm hnorm
    simpa only [discreteConv, Real.norm_eq_abs] using h
  have hinner : Summable (fun x : G => ∑' y : G, |f y * g (x - y)|) := hs.prod_symm.prod
  have habs : Summable (fun x => |discreteConv f g x|) :=
    hinner.of_nonneg_of_le (fun x => abs_nonneg _) hpoint
  refine ⟨habs, ?_⟩
  have hle : (∑' x : G, |discreteConv f g x|) ≤
      ∑' x : G, ∑' y : G, |f y * g (x - y)| := habs.tsum_le_tsum hpoint hinner
  apply hle.trans_eq
  have hswap : (∑' x : G, ∑' y : G, |f y * g (x - y)|) =
      ∑' q : G × G, |f q.2 * g (q.1 - q.2)| := by
    simpa using hs.prod_symm.tsum_prod.symm
  rw [hswap]
  have hcomm : (∑' q : G × G, |f q.2 * g (q.1 - q.2)|) =
      ∑' q : G × G, |f q.1 * g (q.2 - q.1)| := by
    exact (Equiv.prodComm G G).tsum_eq (fun q : G × G => |f q.1 * g (q.2 - q.1)|)
  rw [hcomm]
  have hback : (∑' q : G × G, |f q.1 * g (q.2 - q.1)|) =
      ∑' q : G × G, |f q.1 * g q.2| := by
    have h := shear.tsum_eq (fun q : G × G => |f q.1 * g (q.2 - q.1)|)
    change (∑' q : G × G, |f q.1 * g (q.1 + q.2 - q.1)|) =
      ∑' q : G × G, |f q.1 * g (q.2 - q.1)| at h
    simpa only [add_sub_cancel_left] using h.symm
  rw [hback]
  have hf' : Summable (fun x => ‖(|f x| : ℝ)‖) := by simpa using hf.norm
  have hg' : Summable (fun x => ‖(|g x| : ℝ)‖) := by simpa using hg.norm
  have hmul := tsum_mul_tsum_of_summable_norm hf' hg'
  simp_rw [abs_mul]
  exact hmul.symm

lemma difference_discreteConv_right {f g : G → ℝ}
    (hf : Summable f) (hg : Summable g) (a x : G) :
    difference a (discreteConv f g) x = discreteConv f (difference a g) x := by
  have h₁ := summable_discreteConv_terms hf hg (x + a)
  have h₂ := summable_discreteConv_terms hf hg x
  simp only [difference, discreteConv]
  rw [← h₁.tsum_sub h₂]
  apply tsum_congr
  intro y
  rw [show x + a - y = x - y + a by abel]
  ring

lemma difference_discreteConv_left {f g : G → ℝ}
    (hf : Summable f) (hg : Summable g) (a x : G) :
    difference a (discreteConv f g) x = discreteConv (difference a f) g x := by
  calc
    difference a (discreteConv f g) x = difference a (discreteConv g f) x := by
      simp only [difference, discreteConv_comm f g]
    _ = discreteConv g (difference a f) x := difference_discreteConv_right hg hf a x
    _ = discreteConv (difference a f) g x := discreteConv_comm _ _ _

/-- Opposite nearest-neighbour differences have the same absolute `ℓ¹` sum.
The proof is just the translation reindexing `x=y+a`; no evenness hypothesis is
needed on the sequence. -/
theorem tsum_abs_difference_neg (f : G → ℝ) (a : G) :
    (∑' x : G, |difference (-a) f x|) = ∑' x : G, |difference a f x| := by
  have h := (Equiv.addRight a).tsum_eq (fun x : G => |difference (-a) f x|)
  change (∑' y : G, |difference (-a) f (y + a)|) = ∑' x : G, |difference (-a) f x| at h
  have hpoint (y : G) : |difference (-a) f (y + a)| = |difference a f y| := by
    unfold difference
    rw [show y + a + -a = y by abel]
    exact abs_sub_comm _ _
  calc
    (∑' x : G, |difference (-a) f x|) = ∑' y : G, |difference (-a) f (y + a)| := h.symm
    _ = ∑' y : G, |difference a f y| := tsum_congr hpoint

/-- The heat-semigroup algebra at the level of sequences, with no norm
inequality hidden in the statement. -/
theorem difference_difference_discreteConv {H : G → ℝ}
    (hH : Summable H) (a b x : G) :
    difference b (difference a (discreteConv H H)) x =
      discreteConv (difference a H) (difference b H) x := by
  change difference a (discreteConv H H) (x + b) - difference a (discreteConv H H) x = _
  rw [difference_discreteConv_left hH hH a (x + b),
    difference_discreteConv_left hH hH a x]
  exact difference_discreteConv_right (summable_difference hH a) hH b x

/-- If a kernel splits as `P=H*H`, two differences have `ℓ¹` norm bounded by
the product of the corresponding one-difference norms. -/
theorem tsum_abs_double_difference_conv_le {P H : G → ℝ}
    (hP : P = discreteConv H H) (hH : Summable H) (a b : G) :
    Summable (fun x => |difference b (difference a P) x|) ∧
      (∑' x : G, |difference b (difference a P) x|) ≤
        (∑' x : G, |difference a H x|) * ∑' x : G, |difference b H x| := by
  subst P
  have hda := summable_difference hH a
  have hdb := summable_difference hH b
  have hid (x : G) : difference b (difference a (discreteConv H H)) x =
      discreteConv (difference a H) (difference b H) x :=
    difference_difference_discreteConv hH a b x
  simp_rw [hid]
  exact summable_abs_discreteConv_and_tsum_le hda hdb

end
end MassiveHeat
end SquareIce

/-! ## Source module: `ProductHeat.lean` -/

/-!
# Product-kernel differences on `ℤ²`

The two-dimensional walk in `lem:mult` has kernel
`p_s(x₁,x₂)=p_s^(1)(x₁)p_s^(1)(x₂)`.  We prove the corresponding exact
`ℓ¹` product formulas.  Combined with the one-dimensional telescoping and
return-amplitude modules, this gives the forward nearest-neighbour bound
`4 / √(1+s)` without changing the kernel or assuming a finite torus.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveHeat

noncomputable section

/-- Product of one-dimensional absolute differences and masses is summable,
and its sum factors. -/
lemma tsum_prod_abs_sub_mul {f g : ℤ → ℝ}
    (hf : Summable (fun k => |f (k + 1) - f k|)) (hg : Summable g) :
    Summable (fun z : ℤ × ℤ => |f (z.1 + 1) * g z.2 - f z.1 * g z.2|) ∧
      (∑' z : ℤ × ℤ, |f (z.1 + 1) * g z.2 - f z.1 * g z.2|) =
        (∑' k : ℤ, |f (k + 1) - f k|) * ∑' k : ℤ, |g k| := by
  let F : ℤ → ℝ := fun k => |f (k + 1) - f k|
  let G : ℤ → ℝ := fun k => |g k|
  have hG : Summable G := hg.abs
  have hs : Summable (fun z : ℤ × ℤ => F z.1 * G z.2) := by
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (abs_nonneg _) (abs_nonneg _))).2
    constructor
    · intro x
      exact hG.mul_left (F x)
    · have h := hf.mul_right (∑' y : ℤ, G y)
      simpa only [tsum_mul_left] using h
  have heq : (fun z : ℤ × ℤ => |f (z.1 + 1) * g z.2 - f z.1 * g z.2|) =
      (fun z => F z.1 * G z.2) := by
    funext z
    dsimp only [F, G]
    rw [← sub_mul, abs_mul]
  rw [heq]
  refine ⟨hs, ?_⟩
  calc
    (∑' z : ℤ × ℤ, F z.1 * G z.2) = ∑' x : ℤ, ∑' y : ℤ, F x * G y := hs.tsum_prod
    _ = ∑' x : ℤ, F x * (∑' y : ℤ, G y) := by
      apply tsum_congr
      intro x
      rw [tsum_mul_left]
    _ = (∑' x : ℤ, F x) * ∑' y : ℤ, G y := tsum_mul_right

/-- The companion product factorization for the second coordinate. -/
lemma tsum_prod_abs_mul_sub {f g : ℤ → ℝ}
    (hf : Summable f) (hg : Summable (fun k => |g (k + 1) - g k|)) :
    Summable (fun z : ℤ × ℤ => |f z.1 * g (z.2 + 1) - f z.1 * g z.2|) ∧
      (∑' z : ℤ × ℤ, |f z.1 * g (z.2 + 1) - f z.1 * g z.2|) =
        (∑' k : ℤ, |f k|) * ∑' k : ℤ, |g (k + 1) - g k| := by
  let F : ℤ → ℝ := fun k => |f k|
  let G : ℤ → ℝ := fun k => |g (k + 1) - g k|
  have hF : Summable F := hf.abs
  have hs : Summable (fun z : ℤ × ℤ => F z.1 * G z.2) := by
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (abs_nonneg _) (abs_nonneg _))).2
    constructor
    · intro x
      exact hg.mul_left (F x)
    · have h := hF.mul_right (∑' y : ℤ, G y)
      simpa only [tsum_mul_left] using h
  have heq : (fun z : ℤ × ℤ => |f z.1 * g (z.2 + 1) - f z.1 * g z.2|) =
      (fun z => F z.1 * G z.2) := by
    funext z
    dsimp only [F, G]
    rw [← mul_sub, abs_mul]
  rw [heq]
  refine ⟨hs, ?_⟩
  calc
    (∑' z : ℤ × ℤ, F z.1 * G z.2) = ∑' x : ℤ, ∑' y : ℤ, F x * G y := hs.tsum_prod
    _ = ∑' x : ℤ, F x * (∑' y : ℤ, G y) := by
      apply tsum_congr
      intro x
      rw [tsum_mul_left]
    _ = (∑' x : ℤ, F x) * ∑' y : ℤ, G y := tsum_mul_right

/-- Forward first-coordinate difference of a product of two unimodal mass-one
kernels. -/
theorem tsum_product_diff_fst {f g : ℤ → ℝ}
    (hf : Summable f) (hg : Summable g)
    (hfe : ∀ k : ℤ, f (-k) = f k)
    (hfm : ∀ n : ℕ, f ((n : ℤ) + 1) ≤ f (n : ℤ))
    (hg0 : ∀ k, 0 ≤ g k) (hgmass : ∑' k : ℤ, g k = 1) :
    (∑' z : ℤ × ℤ, |f (z.1 + 1) * g z.2 - f z.1 * g z.2|) = 2 * f 0 := by
  have hFd := summable_abs_adjacent_differences hf hfe hfm
  have hprod := (tsum_prod_abs_sub_mul hFd hg).2
  have hGmass : (∑' k : ℤ, |g k|) = 1 := by
    rw [← hgmass]
    apply tsum_congr
    intro k
    exact abs_of_nonneg (hg0 k)
  rw [hprod, hGmass, mul_one, tsum_abs_adjacent_differences hf hfe hfm]

/-- Forward second-coordinate difference of a product of two unimodal mass-one
kernels. -/
theorem tsum_product_diff_snd {f g : ℤ → ℝ}
    (hf : Summable f) (hg : Summable g)
    (hge : ∀ k : ℤ, g (-k) = g k)
    (hgm : ∀ n : ℕ, g ((n : ℤ) + 1) ≤ g (n : ℤ))
    (hf0 : ∀ k, 0 ≤ f k) (hfmass : ∑' k : ℤ, f k = 1) :
    (∑' z : ℤ × ℤ, |f z.1 * g (z.2 + 1) - f z.1 * g z.2|) = 2 * g 0 := by
  have hGd := summable_abs_adjacent_differences hg hge hgm
  have hprod := (tsum_prod_abs_mul_sub hf hGd).2
  have hFmass : (∑' k : ℤ, |f k|) = 1 := by
    rw [← hfmass]
    apply tsum_congr
    intro k
    exact abs_of_nonneg (hf0 k)
  rw [hprod, hFmass, one_mul, tsum_abs_adjacent_differences hg hge hgm]

/-- Same one-dimensional heat kernel in both coordinates: both forward
nearest-neighbour differences have total variation `2*p_s^(1)(0)`. -/
theorem tsum_product_diffs_same {p : ℤ → ℝ}
    (hp : Summable p) (hpe : ∀ k : ℤ, p (-k) = p k)
    (hpm : ∀ n : ℕ, p ((n : ℤ) + 1) ≤ p (n : ℤ))
    (hp0 : ∀ k, 0 ≤ p k) (hpmass : ∑' k : ℤ, p k = 1) :
    (∑' z : ℤ × ℤ, |p (z.1 + 1) * p z.2 - p z.1 * p z.2|) = 2 * p 0 ∧
      (∑' z : ℤ × ℤ, |p z.1 * p (z.2 + 1) - p z.1 * p z.2|) = 2 * p 0 :=
  ⟨tsum_product_diff_fst hp hp hpe hpm hp0 hpmass,
    tsum_product_diff_snd hp hp hpe hpm hp0 hpmass⟩

/-- If the central value is identified with the Fourier return amplitude, the
product-kernel forward differences have the actual heat rate. -/
theorem tsum_product_diffs_same_le_four {s : ℝ} (hs : 0 ≤ s) {p : ℤ → ℝ}
    (hp : Summable p) (hpe : ∀ k : ℤ, p (-k) = p k)
    (hpm : ∀ n : ℕ, p ((n : ℤ) + 1) ≤ p (n : ℤ))
    (hp0 : ∀ k, 0 ≤ p k) (hpmass : ∑' k : ℤ, p k = 1)
    (hcenter : p 0 = returnAmplitude s) :
    (∑' z : ℤ × ℤ, |p (z.1 + 1) * p z.2 - p z.1 * p z.2|) ≤ 4 / √(1 + s) ∧
      (∑' z : ℤ × ℤ, |p z.1 * p (z.2 + 1) - p z.1 * p z.2|) ≤ 4 / √(1 + s) := by
  obtain ⟨hfst, hsnd⟩ := tsum_product_diffs_same hp hpe hpm hp0 hpmass
  rw [hfst, hsnd, hcenter]
  have h := mul_le_mul_of_nonneg_left (returnAmplitude_le_two_div_sqrt_one_add hs)
    (by norm_num : (0 : ℝ) ≤ 2)
  rw [show 2 * (2 / √(1 + s)) = 4 / √(1 + s) by ring] at h
  exact ⟨h, h⟩

end
end MassiveHeat
end SquareIce

/-! ## Source module: `DoubleHeat.lean` -/

/-!
# First and second differences of the two-dimensional heat kernel

`CardinalDirection` is exactly the set `𝒰={e₁,-e₁,e₂,-e₂}` used in
`lem:mult`.  For any one-dimensional kernel which is summable, even,
nonincreasing on `ℕ`, nonnegative, normalized, and whose central value is the
proved Fourier return amplitude, all four product-kernel first differences
have the explicit `4/√(1+s)` bound.  If a second kernel `P` is the discrete
convolution square of the half-time product kernel, all sixteen second
differences have the explicit `32/(1+s)` bound.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveHeat

noncomputable section

/-- The four nearest neighbours used by the massive multiplier lemma. -/
inductive CardinalDirection where
  | east
  | west
  | north
  | south
  deriving DecidableEq

/-- Embedding of `CardinalDirection` into `ℤ²`. -/
def directionVector : CardinalDirection → ℤ × ℤ
  | .east => (1, 0)
  | .west => (-1, 0)
  | .north => (0, 1)
  | .south => (0, -1)

/-- Product of two copies of a one-dimensional kernel. -/
def productKernel (p : ℤ → ℝ) (z : ℤ × ℤ) : ℝ := p z.1 * p z.2

lemma summable_productKernel {p : ℤ → ℝ} (hp : Summable p) :
    Summable (productKernel p) := by
  exact summable_mul_of_summable_norm hp.norm hp.norm

/-- Exact first-difference formula in any of the four nearest-neighbour
 directions. -/
theorem tsum_abs_product_difference_direction {p : ℤ → ℝ}
    (hp : Summable p) (hpe : ∀ k : ℤ, p (-k) = p k)
    (hpm : ∀ n : ℕ, p ((n : ℤ) + 1) ≤ p (n : ℤ))
    (hp0 : ∀ k, 0 ≤ p k) (hpmass : ∑' k : ℤ, p k = 1)
    (a : CardinalDirection) :
    (∑' z : ℤ × ℤ, |difference (directionVector a) (productKernel p) z|) = 2 * p 0 := by
  cases a with
  | east =>
      simpa only [directionVector, difference, productKernel, Prod.fst_add, Prod.snd_add,
        add_zero, zero_add] using tsum_product_diff_fst hp hp hpe hpm hp0 hpmass
  | north =>
      simpa only [directionVector, difference, productKernel, Prod.fst_add, Prod.snd_add,
        add_zero, zero_add] using tsum_product_diff_snd hp hp hpe hpm hp0 hpmass
  | west =>
      simp only [directionVector]
      rw [show ((-1 : ℤ), (0 : ℤ)) = -((1 : ℤ), (0 : ℤ)) by ext <;> norm_num]
      rw [tsum_abs_difference_neg]
      simpa only [difference, productKernel, Prod.fst_add, Prod.snd_add, add_zero, zero_add] using
        tsum_product_diff_fst hp hp hpe hpm hp0 hpmass
  | south =>
      simp only [directionVector]
      rw [show ((0 : ℤ), (-1 : ℤ)) = -((0 : ℤ), (1 : ℤ)) by ext <;> norm_num]
      rw [tsum_abs_difference_neg]
      simpa only [difference, productKernel, Prod.fst_add, Prod.snd_add, add_zero, zero_add] using
        tsum_product_diff_snd hp hp hpe hpm hp0 hpmass

/-- All four first differences satisfy the actual heat decay estimate. -/
theorem tsum_abs_product_difference_direction_le {s : ℝ} (hs : 0 ≤ s) {p : ℤ → ℝ}
    (hp : Summable p) (hpe : ∀ k : ℤ, p (-k) = p k)
    (hpm : ∀ n : ℕ, p ((n : ℤ) + 1) ≤ p (n : ℤ))
    (hp0 : ∀ k, 0 ≤ p k) (hpmass : ∑' k : ℤ, p k = 1)
    (hcenter : p 0 = returnAmplitude s) (a : CardinalDirection) :
    (∑' z : ℤ × ℤ, |difference (directionVector a) (productKernel p) z|) ≤
      4 / √(1 + s) := by
  rw [tsum_abs_product_difference_direction hp hpe hpm hp0 hpmass a, hcenter]
  have h := mul_le_mul_of_nonneg_left (returnAmplitude_le_two_div_sqrt_one_add hs)
    (by norm_num : (0 : ℝ) ≤ 2)
  rw [show 2 * (2 / √(1 + s)) = 4 / √(1 + s) by ring] at h
  exact h

/-- Complete second-difference heat estimate.  The convolution-square premise
is the exact remaining semigroup identity, rather than an assumed tail bound. -/
theorem summable_and_tsum_abs_double_product_difference_le {s : ℝ} (hs : 0 ≤ s)
    {P : (ℤ × ℤ) → ℝ} {p : ℤ → ℝ}
    (hP : P = discreteConv (productKernel p) (productKernel p))
    (hp : Summable p) (hpe : ∀ k : ℤ, p (-k) = p k)
    (hpm : ∀ n : ℕ, p ((n : ℤ) + 1) ≤ p (n : ℤ))
    (hp0 : ∀ k, 0 ≤ p k) (hpmass : ∑' k : ℤ, p k = 1)
    (hcenter : p 0 = returnAmplitude (s / 2))
    (a b : CardinalDirection) :
    Summable (fun z => |difference (directionVector b)
        (difference (directionVector a) P) z|) ∧
      (∑' z : ℤ × ℤ, |difference (directionVector b)
        (difference (directionVector a) P) z|) ≤ 32 / (1 + s) := by
  have hprod := summable_productKernel hp
  obtain ⟨hsum, hyoung⟩ := tsum_abs_double_difference_conv_le hP hprod
    (directionVector a) (directionVector b)
  refine ⟨hsum, hyoung.trans ?_⟩
  have hs2 : 0 ≤ s / 2 := by positivity
  have ha := tsum_abs_product_difference_direction_le hs2 hp hpe hpm hp0 hpmass hcenter a
  have hb := tsum_abs_product_difference_direction_le hs2 hp hpe hpm hp0 hpmass hcenter b
  have hmul :
      (∑' z : ℤ × ℤ, |difference (directionVector a) (productKernel p) z|) *
          ∑' z : ℤ × ℤ, |difference (directionVector b) (productKernel p) z| ≤
        (4 / √(1 + s / 2)) * (4 / √(1 + s / 2)) := by
    exact mul_le_mul ha hb (tsum_nonneg (fun z => abs_nonneg _)) (by positivity)
  apply hmul.trans
  have hr : 0 < 1 + s / 2 := by positivity
  have hsr : 0 < √(1 + s / 2) := Real.sqrt_pos.2 hr
  have hroot : √(1 + s / 2) * √(1 + s / 2) = 1 + s / 2 := Real.mul_self_sqrt hr.le
  calc
    (4 / √(1 + s / 2)) * (4 / √(1 + s / 2)) =
        16 / (√(1 + s / 2) * √(1 + s / 2)) := by ring
    _ = 16 / (1 + s / 2) := by rw [hroot]
    _ ≤ 32 / (1 + s) := by
      apply (div_le_div_iff₀ hr (by positivity : 0 < 1 + s)).2
      nlinarith

end
end MassiveHeat
end SquareIce
