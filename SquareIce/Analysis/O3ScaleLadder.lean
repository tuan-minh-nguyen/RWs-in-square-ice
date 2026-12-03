/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3CycleError
import SquareIce.Analysis.O3ScaleSelection

/-!
# Deterministic scale induction for `celall` and the real rate in `qrate`

The per-cycle estimates in the manuscript give
`c * s^(3/4) ≤ s' - s`, bracket `s'^2 - s^2` between constant multiples
of `s^(7/4)`, and bracket `log (R'/R)` between `1/2 * s^(7/4)` and
`2 * s^(7/4)`.  This module telescopes those estimates, proves quantitative
unboundedness of the completed-iteration coefficients, and retains the new
coefficient normalization when a dyadic cutoff is selected.

The final theorem converts `d ≤ C * s^(-1/2)` and
`c * sqrt(log r) ≤ s` into the defect rate `d ≤ C' * (log r)^(-1/4)`
used in `qrate`.  No short- or wide-comparison estimate, cell covariance,
`celall`, or `qrate` conclusion is taken as a hypothesis here.
-/

namespace SquareIce.Analysis.CutoffComparison

open scoped BigOperators
open Filter

noncomputable section

/-- Positivity of the lower cycle increment makes the completed-iteration
coefficient sequence monotone. -/
theorem monotone_coefficient_of_cycle_steps {s : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hs : ∀ j, 0 < s j)
    (hstep : ∀ j, c * s j ^ (3 / 4 : ℝ) ≤ s (j + 1) - s j) :
    Monotone s := by
  apply monotone_nat_of_le_succ
  intro j
  have hpow : 0 ≤ s j ^ (3 / 4 : ℝ) := Real.rpow_nonneg (hs j).le _
  have hnonneg : 0 ≤ s (j + 1) - s j :=
    (mul_nonneg hc.le hpow).trans (hstep j)
  linarith

/-- A uniform initial-scale increment gives a fully quantitative lower bound.
In particular, no appeal to an unformalized asymptotic integral is needed to
prove that the completed-iteration coefficients are unbounded. -/
theorem coefficient_linear_lower_bound_of_cycle_steps {s : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hs : ∀ j, 0 < s j)
    (hstep : ∀ j, c * s j ^ (3 / 4 : ℝ) ≤ s (j + 1) - s j) (n : ℕ) :
    s 0 + (n : ℝ) * (c * s 0 ^ (3 / 4 : ℝ)) ≤ s n := by
  have hmono := monotone_coefficient_of_cycle_steps hc hs hstep
  induction n with
  | zero => simp
  | succ n ih =>
      have hpow : s 0 ^ (3 / 4 : ℝ) ≤ s n ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (hs 0).le (hmono (Nat.zero_le n)) (by norm_num)
      have hcstep : c * s 0 ^ (3 / 4 : ℝ) ≤ c * s n ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow hc.le
      have hn := hstep n
      push_cast
      nlinarith

/-- The coefficient in the completed `celall` iterations tends to infinity. -/
theorem tendsto_coefficient_atTop_of_cycle_steps {s : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hs : ∀ j, 0 < s j)
    (hstep : ∀ j, c * s j ^ (3 / 4 : ℝ) ≤ s (j + 1) - s j) :
    Tendsto s atTop atTop := by
  have hK : 0 < c * s 0 ^ (3 / 4 : ℝ) :=
    mul_pos hc (Real.rpow_pos_of_pos (hs 0) _)
  refine Filter.tendsto_atTop_atTop.2 fun B => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ((B - s 0) / (c * s 0 ^ (3 / 4 : ℝ)))
  refine ⟨N, fun n hn => ?_⟩
  have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hBn : (B - s 0) / (c * s 0 ^ (3 / 4 : ℝ)) ≤ (n : ℝ) := hN.trans hNn
  have hB : B - s 0 ≤ (n : ℝ) * (c * s 0 ^ (3 / 4 : ℝ)) :=
    (div_le_iff₀ hK).mp hBn
  have hgrow := coefficient_linear_lower_bound_of_cycle_steps hc hs hstep n
  linarith

/-- **The exact `celgrow` sandwich.**  The hypotheses are the quantitative
bounds following `celcycle`: the squared coefficient increments are bounded
by `c*` and `4 * C*`, while the logarithmic cutoff increments are bounded by
`1/2` and `2`, all times the old coefficient to the power `7/4`. -/
theorem celgrow_of_cycle_bounds {s R : ℕ → ℝ} {cstar Cstar : ℝ}
    (hc : 0 < cstar) (hC : 0 < Cstar) (hR : ∀ j, 0 < R j)
    (hsq_lower : ∀ j, cstar * s j ^ (7 / 4 : ℝ) ≤ s (j + 1) ^ 2 - s j ^ 2)
    (hsq_upper : ∀ j, s (j + 1) ^ 2 - s j ^ 2 ≤ 4 * Cstar * s j ^ (7 / 4 : ℝ))
    (hlog_lower : ∀ j,
      (1 / 2 : ℝ) * s j ^ (7 / 4 : ℝ) ≤ Real.log (R (j + 1) / R j))
    (hlog_upper : ∀ j,
      Real.log (R (j + 1) / R j) ≤ 2 * s j ^ (7 / 4 : ℝ)) (n : ℕ) :
    (s n ^ 2 - s 0 ^ 2) / (8 * Cstar) ≤ Real.log (R n / R 0) ∧
      Real.log (R n / R 0) ≤ (2 / cstar) * (s n ^ 2 - s 0 ^ 2) := by
  have hpoint_lower (j : ℕ) :
      (s (j + 1) ^ 2 - s j ^ 2) / (8 * Cstar) ≤ Real.log (R (j + 1) / R j) := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * Cstar)).2
    calc
      s (j + 1) ^ 2 - s j ^ 2 ≤ 4 * Cstar * s j ^ (7 / 4 : ℝ) := hsq_upper j
      _ = ((1 / 2 : ℝ) * s j ^ (7 / 4 : ℝ)) * (8 * Cstar) := by ring
      _ ≤ Real.log (R (j + 1) / R j) * (8 * Cstar) :=
        mul_le_mul_of_nonneg_right (hlog_lower j) (by positivity)
  have hpoint_upper (j : ℕ) :
      Real.log (R (j + 1) / R j) ≤
        (2 / cstar) * (s (j + 1) ^ 2 - s j ^ 2) := by
    rw [show (2 / cstar) * (s (j + 1) ^ 2 - s j ^ 2) =
      (2 * (s (j + 1) ^ 2 - s j ^ 2)) / cstar by ring]
    apply (le_div_iff₀ hc).2
    calc
      Real.log (R (j + 1) / R j) * cstar ≤ (2 * s j ^ (7 / 4 : ℝ)) * cstar :=
        mul_le_mul_of_nonneg_right (hlog_upper j) hc.le
      _ = 2 * (cstar * s j ^ (7 / 4 : ℝ)) := by ring
      _ ≤ 2 * (s (j + 1) ^ 2 - s j ^ 2) :=
        mul_le_mul_of_nonneg_left (hsq_lower j) (by norm_num)
  have hlogtel :
      (∑ j ∈ Finset.range n, Real.log (R (j + 1) / R j)) = Real.log (R n / R 0) := by
    calc
      (∑ j ∈ Finset.range n, Real.log (R (j + 1) / R j)) =
          ∑ j ∈ Finset.range n, (Real.log (R (j + 1)) - Real.log (R j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Real.log_div (hR (j + 1)).ne' (hR j).ne'
      _ = Real.log (R n) - Real.log (R 0) :=
        Finset.sum_range_sub (fun j => Real.log (R j)) n
      _ = Real.log (R n / R 0) := (Real.log_div (hR n).ne' (hR 0).ne').symm
  have hsqtel :
      (∑ j ∈ Finset.range n, (s (j + 1) ^ 2 - s j ^ 2)) = s n ^ 2 - s 0 ^ 2 :=
    Finset.sum_range_sub (fun j => s j ^ 2) n
  constructor
  · calc
      (s n ^ 2 - s 0 ^ 2) / (8 * Cstar) =
          ∑ j ∈ Finset.range n, (s (j + 1) ^ 2 - s j ^ 2) / (8 * Cstar) := by
        rw [← Finset.sum_div, hsqtel]
      _ ≤ ∑ j ∈ Finset.range n, Real.log (R (j + 1) / R j) :=
        Finset.sum_le_sum fun j hj => hpoint_lower j
      _ = Real.log (R n / R 0) := hlogtel
  · calc
      Real.log (R n / R 0) = ∑ j ∈ Finset.range n, Real.log (R (j + 1) / R j) :=
        hlogtel.symm
      _ ≤ ∑ j ∈ Finset.range n,
          (2 / cstar) * (s (j + 1) ^ 2 - s j ^ 2) :=
        Finset.sum_le_sum fun j hj => hpoint_upper j
      _ = (2 / cstar) * (s n ^ 2 - s 0 ^ 2) := by
        rw [← Finset.mul_sum, hsqtel]

/-- **Fresh-normalization dyadic rounding.**  Select the least-usual dyadic
band above `r' * s^κ`.  The resulting cutoff ratio, after division by the new
normalization `(s')^κ`, has exactly the bracket in `eq:cutoff.ratio.choice`.
The old normalization is not silently reused. -/
theorem exists_dyadicCutoff_normalized_ratio {r' scoef s' κ : ℝ}
    (hr' : 0 < r') (hs : 0 < scoef) (hs' : 0 < s')
    (htarget : 1 ≤ r' * scoef ^ κ) :
    ∃ n : ℕ,
      (scoef / s') ^ κ ≤ (2 : ℝ) ^ n / (r' * s' ^ κ) ∧
        (2 : ℝ) ^ n / (r' * s' ^ κ) < 2 * (scoef / s') ^ κ := by
  obtain ⟨n, hnlower, hnupper⟩ := exists_power_rounding
    (b := (2 : ℝ)) (x := r' * scoef ^ κ) (by norm_num) htarget
  have hspow : 0 < scoef ^ κ := Real.rpow_pos_of_pos hs κ
  have hs'pow : 0 < s' ^ κ := Real.rpow_pos_of_pos hs' κ
  have hden : 0 < r' * s' ^ κ := mul_pos hr' hs'pow
  refine ⟨n, ?_, ?_⟩
  · rw [Real.div_rpow hs.le hs'.le]
    apply (le_div_iff₀ hden).2
    calc
      (scoef ^ κ / s' ^ κ) * (r' * s' ^ κ) = r' * scoef ^ κ := by
        field_simp [hs'pow.ne']
      _ ≤ (2 : ℝ) ^ n := hnlower
  · rw [Real.div_rpow hs.le hs'.le]
    apply (div_lt_iff₀ hden).2
    calc
      (2 : ℝ) ^ n < 2 * (r' * scoef ^ κ) := hnupper
      _ = (2 * (scoef ^ κ / s' ^ κ)) * (r' * s' ^ κ) := by
        field_simp [hs'pow.ne']

/-- **The real defect rate in `qrate`.**  The scale lower bound in `celallb`
turns the cell defect `O(s^(-1/2))` into `O((log r)^(-1/4))`, with no loss or
change of exponent. -/
theorem defect_qrate_logQuarter_of_scale_lower {d scoef C c r : ℝ}
    (hr : 1 < r) (hc : 0 < c) (hC : 0 ≤ C)
    (hscale : c * (Real.log r) ^ (1 / 2 : ℝ) ≤ scoef)
    (hd : d ≤ C * scoef ^ (-1 / 2 : ℝ)) :
    d ≤ (C * c ^ (-1 / 2 : ℝ)) * (Real.log r) ^ (-1 / 4 : ℝ) := by
  have hlog : 0 < Real.log r := Real.log_pos hr
  have hbase : 0 < c * (Real.log r) ^ (1 / 2 : ℝ) :=
    mul_pos hc (Real.rpow_pos_of_pos hlog _)
  have hs : 0 < scoef := hbase.trans_le hscale
  have hneg : scoef ^ (-1 / 2 : ℝ) ≤
      (c * (Real.log r) ^ (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hbase hscale (by norm_num)
  have hfactor : (c * (Real.log r) ^ (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ) =
      c ^ (-1 / 2 : ℝ) * (Real.log r) ^ (-1 / 4 : ℝ) := by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hlog.le _)]
    congr 1
    rw [← Real.rpow_mul hlog.le]
    norm_num
  calc
    d ≤ C * scoef ^ (-1 / 2 : ℝ) := hd
    _ ≤ C * (c ^ (-1 / 2 : ℝ) * (Real.log r) ^ (-1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hneg.trans_eq hfactor) hC
    _ = (C * c ^ (-1 / 2 : ℝ)) * (Real.log r) ^ (-1 / 4 : ℝ) := by ring

end
end SquareIce.Analysis.CutoffComparison
