/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.PhysicalFairScaleTransport

set_option autoImplicit false

/-!
# Asymptotic normalization from `qident`, `qadd`, and scale comparisons

The pointwise transport estimate has denominator `V r`.  Thus it implies the
normalization limit only after the growth of its numerator is compared with
that denominator.  This file supplies that step at the literal dyadic radii.
If `sCell² = O(log r)` and `c*log r ≤ V r`, then the `sCell^(7/4)` term in
`qident` contributes `O((log r)^(-1/8))` after division by `V r`.  The constant
and `qadd` terms contribute `O((log r)^(-1))`.

The radius constraints `2 ≤ r ≤ m ≤ 2*r`, the exact `qident` error, and the
`qadd` constant `Cadd*(1 + log 2)` are retained.  No `(qtnorm)` assumption is
used.  The theorem does not construct any of its statistical or changing-cell
inputs, and it proves neither an upper nor lower bound for `V` beyond those
explicitly supplied.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk.PhysicalFairScaleConvergence

open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.FullPlaneWalk.PhysicalFairScaleTransport

noncomputable section

/-- At the dyadic radii `rₙ = sqrt (2^n)`, the exact pointwise
`qident + qadd` estimate becomes asymptotic once the squared cell amplitude is
at most `Cupper*log rₙ` and the physical energy is at least `c*log rₙ`.

The first conclusion keeps the two logarithmic rates separate.  In particular,
the coefficient of `(log rₙ)^(-1/8)` retains both the original `qident`
constant `C` and the upper scale constant `Cupper`.  The second conclusion is
convergence of the actual `paperDyadicNormalizationRatio` to one. -/
theorem paperDyadicNormalizationRatio_tendsto_one_of_qident_qadd_of_log_scale
    (sCell : ℕ → ℝ) (V : ℝ → ℝ) (m : ℕ → ℝ) {C₀ C Cadd c Cupper : ℝ}
    (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C) (hCadd : 0 ≤ Cadd)
    (hc : 0 < c) (hCupper : 0 < Cupper)
    (hqadd : ∀ {R L : ℝ}, 2 ≤ R → R < L →
      0 ≤ V L - V R ∧ V L - V R ≤ Cadd * (1 + Real.log (L / R)))
    (hs : ∀ᶠ n in atTop, 1 ≤ sCell n)
    (hr : ∀ᶠ n in atTop, 2 ≤ Real.sqrt ((2 : ℝ) ^ n))
    (hrm : ∀ᶠ n in atTop, Real.sqrt ((2 : ℝ) ^ n) ≤ m n)
    (hmr : ∀ᶠ n in atTop, m n ≤ 2 * Real.sqrt ((2 : ℝ) ^ n))
    (hident : ∀ᶠ n in atTop,
      |sCell n ^ 2 - V (m n)| ≤ C₀ + C * sCell n ^ (7 / 4 : ℝ))
    (hVlower : ∀ᶠ n in atTop,
      c * Real.log (Real.sqrt ((2 : ℝ) ^ n)) ≤
        V (Real.sqrt ((2 : ℝ) ^ n)))
    (hsUpper : ∀ᶠ n in atTop,
      sCell n ^ 2 ≤ Cupper * Real.log (Real.sqrt ((2 : ℝ) ^ n))) :
    (∀ᶠ n in atTop,
      |paperDyadicNormalizationRatio sCell (transverseEnergyAmplitude V) n - 1| ≤
        ((C₀ + Cadd * (1 + Real.log 2)) / c) *
            (Real.log (Real.sqrt ((2 : ℝ) ^ n))) ^ (-1 : ℝ) +
          ((C * Cupper ^ (7 / 8 : ℝ)) / c) *
            (Real.log (Real.sqrt ((2 : ℝ) ^ n))) ^ (-(1 / 8) : ℝ)) ∧
      Tendsto (paperDyadicNormalizationRatio sCell (transverseEnergyAmplitude V))
        atTop (𝓝 1) := by
  let r : ℕ → ℝ := fun n => Real.sqrt ((2 : ℝ) ^ n)
  let ell : ℕ → ℝ := fun n => Real.log (r n)
  let rho : ℕ → ℝ := paperDyadicNormalizationRatio sCell (transverseEnergyAmplitude V)
  change ∀ᶠ n in atTop, 2 ≤ r n at hr
  change ∀ᶠ n in atTop, r n ≤ m n at hrm
  change ∀ᶠ n in atTop, m n ≤ 2 * r n at hmr
  change ∀ᶠ n in atTop, c * ell n ≤ V (r n) at hVlower
  change ∀ᶠ n in atTop, sCell n ^ 2 ≤ Cupper * ell n at hsUpper
  change (∀ᶠ n in atTop,
      |rho n - 1| ≤
        ((C₀ + Cadd * (1 + Real.log 2)) / c) * ell n ^ (-1 : ℝ) +
          ((C * Cupper ^ (7 / 8 : ℝ)) / c) * ell n ^ (-(1 / 8) : ℝ)) ∧
    Tendsto rho atTop (𝓝 1)
  have hrTop : Tendsto r atTop atTop := by
    exact Real.tendsto_sqrt_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hellTop : Tendsto ell atTop atTop := Real.tendsto_log_atTop.comp hrTop
  have hellPos : ∀ᶠ n in atTop, 0 < ell n :=
    hellTop.eventually (eventually_gt_atTop 0)
  have hVpos : ∀ᶠ n in atTop, 0 < V (r n) := by
    filter_upwards [hVlower, hellPos] with n hnV hnell
    exact (mul_pos hc hnell).trans_le hnV
  have hpoint : ∀ᶠ n in atTop,
      |rho n - 1| ≤
        (C₀ + C * sCell n ^ (7 / 4 : ℝ) + Cadd * (1 + Real.log 2)) / V (r n) := by
    filter_upwards [hs, hr, hrm, hmr, hident, hVpos]
      with n hnhs hnhr hnrm hnmr hnident hnV
    exact paperDyadicNormalizationRatio_transverseEnergyAmplitude_qident_slack_bound
      sCell V (m n) n hnhs hnhr hnrm hnmr hCadd hqadd hnident hnV
  have hsPow : ∀ᶠ n in atTop,
      sCell n ^ (7 / 4 : ℝ) ≤ Cupper ^ (7 / 8 : ℝ) * ell n ^ (7 / 8 : ℝ) := by
    filter_upwards [hs, hsUpper, hellPos] with n hnhs hnUpper hnell
    have hs0 : 0 ≤ sCell n := zero_le_one.trans hnhs
    have hsId : sCell n ^ (7 / 4 : ℝ) = (sCell n ^ 2) ^ (7 / 8 : ℝ) := by
      calc
        sCell n ^ (7 / 4 : ℝ) = sCell n ^ ((2 : ℝ) * (7 / 8 : ℝ)) := by norm_num
        _ = (sCell n ^ (2 : ℝ)) ^ (7 / 8 : ℝ) := Real.rpow_mul hs0 _ _
        _ = (sCell n ^ 2) ^ (7 / 8 : ℝ) := congrArg (fun x : ℝ => x ^ (7 / 8 : ℝ))
          (by simpa only [Nat.cast_ofNat] using Real.rpow_natCast (sCell n) 2)
    rw [hsId]
    calc
      (sCell n ^ 2) ^ (7 / 8 : ℝ) ≤ (Cupper * ell n) ^ (7 / 8 : ℝ) :=
        Real.rpow_le_rpow (sq_nonneg _) hnUpper (by norm_num)
      _ = Cupper ^ (7 / 8 : ℝ) * ell n ^ (7 / 8 : ℝ) :=
        Real.mul_rpow hCupper.le hnell.le
  have hbound : ∀ᶠ n in atTop,
      |rho n - 1| ≤
        ((C₀ + Cadd * (1 + Real.log 2)) / c) * ell n ^ (-1 : ℝ) +
          ((C * Cupper ^ (7 / 8 : ℝ)) / c) * ell n ^ (-(1 / 8) : ℝ) := by
    filter_upwards [hpoint, hsPow, hVlower, hellPos]
      with n hnpoint hnPow hnVlower hnell
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hadd : 0 ≤ Cadd * (1 + Real.log 2) :=
      mul_nonneg hCadd (add_nonneg zero_le_one hlog2)
    have hCpows : 0 ≤ C * Cupper ^ (7 / 8 : ℝ) :=
      mul_nonneg hC (Real.rpow_nonneg hCupper.le _)
    have hellPow : 0 ≤ ell n ^ (7 / 8 : ℝ) := Real.rpow_nonneg hnell.le _
    have hnum :
        C₀ + C * sCell n ^ (7 / 4 : ℝ) + Cadd * (1 + Real.log 2) ≤
          C₀ + Cadd * (1 + Real.log 2) +
            (C * Cupper ^ (7 / 8 : ℝ)) * ell n ^ (7 / 8 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hnPow hC
      nlinarith
    have htarget : 0 ≤ C₀ + Cadd * (1 + Real.log 2) +
        (C * Cupper ^ (7 / 8 : ℝ)) * ell n ^ (7 / 8 : ℝ) :=
      add_nonneg (add_nonneg hC₀ hadd) (mul_nonneg hCpows hellPow)
    calc
      |rho n - 1| ≤
          (C₀ + C * sCell n ^ (7 / 4 : ℝ) + Cadd * (1 + Real.log 2)) / V (r n) :=
        hnpoint
      _ ≤ (C₀ + Cadd * (1 + Real.log 2) +
            (C * Cupper ^ (7 / 8 : ℝ)) * ell n ^ (7 / 8 : ℝ)) / (c * ell n) :=
        div_le_div₀ htarget hnum (mul_pos hc hnell) hnVlower
      _ = ((C₀ + Cadd * (1 + Real.log 2)) / c) * ell n ^ (-1 : ℝ) +
          ((C * Cupper ^ (7 / 8 : ℝ)) / c) * ell n ^ (-(1 / 8) : ℝ) := by
        have hpow18 : ell n ^ (-(1 / 8) : ℝ) = ell n ^ (7 / 8 : ℝ) / ell n := by
          rw [show (-(1 / 8) : ℝ) = (7 / 8 : ℝ) - 1 by norm_num]
          exact Real.rpow_sub_one hnell.ne' (7 / 8 : ℝ)
        rw [Real.rpow_neg_one, hpow18]
        field_simp [hc.ne', hnell.ne']
  have hbound0 : Tendsto (fun n =>
      ((C₀ + Cadd * (1 + Real.log 2)) / c) * ell n ^ (-1 : ℝ) +
        ((C * Cupper ^ (7 / 8 : ℝ)) / c) * ell n ^ (-(1 / 8) : ℝ))
      atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n => ell n ^ (-1 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp hellTop
    have h₂ : Tendsto (fun n => ell n ^ (-(1 / 8) : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hellTop
      simpa only [Function.comp_def] using h
    simpa using (h₁.const_mul ((C₀ + Cadd * (1 + Real.log 2)) / c)).add
      (h₂.const_mul ((C * Cupper ^ (7 / 8 : ℝ)) / c))
  refine ⟨hbound, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have habs : Tendsto (fun n => |rho n - 1|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => abs_nonneg (rho n - 1)) hbound hbound0
  simpa only [Real.norm_eq_abs] using habs

end
end SquareIce.FullPlaneWalk.PhysicalFairScaleConvergence
