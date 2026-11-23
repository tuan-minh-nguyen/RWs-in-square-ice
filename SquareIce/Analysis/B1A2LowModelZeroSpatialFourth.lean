import SquareIce.Analysis.B1A2LowModelZeroUncutRiesz
import SquareIce.Analysis.B1A2LowModelZeroCoreDifference

/-!
# A fourth derivative of the literal local Riesz factor

The third-order phase-difference estimate has no dyadic factor in its numerator.
This file computes the next pure outer derivative.  Its formula is later used
only for the uncut channel; no cutoff correction or full CZ theorem is asserted.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

/-- Fourth pure outer derivative of the real local Riesz factor.
The expression is obtained by differentiating the three literal terms of
`b1A2LocalRieszRealDxxx`. -/
def b1A2LocalRieszRealDxxxx (μ x y : ℝ) : ℝ :=
  -8 * (2 * Real.pi) ^ 4 *
      ((Real.cos (2 * Real.pi * x) ^ 2 - Real.sin (2 * Real.pi * x) ^ 2) *
        (μ + Real.sin (2 * Real.pi * y) ^ 2) /
          b1A2LocalDenominator μ x y ^ 2) +
    32 * (2 * Real.pi) ^ 4 *
      (Real.sin (2 * Real.pi * x) ^ 2 * Real.cos (2 * Real.pi * x) ^ 2 *
        (μ + Real.sin (2 * Real.pi * y) ^ 2) /
          b1A2LocalDenominator μ x y ^ 3) -
    24 * (2 * Real.pi) ^ 4 *
      (((Real.cos (2 * Real.pi * x) ^ 2 - Real.sin (2 * Real.pi * x) ^ 2) ^ 2 -
          4 * Real.sin (2 * Real.pi * x) ^ 2 * Real.cos (2 * Real.pi * x) ^ 2) *
        (μ + Real.sin (2 * Real.pi * y) ^ 2) /
          b1A2LocalDenominator μ x y ^ 3) +
    288 * (2 * Real.pi) ^ 4 *
      (Real.sin (2 * Real.pi * x) ^ 2 * Real.cos (2 * Real.pi * x) ^ 2 *
        (Real.cos (2 * Real.pi * x) ^ 2 - Real.sin (2 * Real.pi * x) ^ 2) *
        (μ + Real.sin (2 * Real.pi * y) ^ 2) /
          b1A2LocalDenominator μ x y ^ 4) -
    384 * (2 * Real.pi) ^ 4 *
      (Real.sin (2 * Real.pi * x) ^ 4 * Real.cos (2 * Real.pi * x) ^ 4 *
        (μ + Real.sin (2 * Real.pi * y) ^ 2) /
          b1A2LocalDenominator μ x y ^ 5)

/-- Complex-valued fourth pure outer derivative. -/
def b1A2LocalRieszDxxxx (μ : ℝ) (x y : ℝ) : ℂ := b1A2LocalRieszRealDxxxx μ x y

lemma hasDerivAt_b1A2LocalRieszRealDxxxx {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => b1A2LocalRieszRealDxxx μ t y)
      (b1A2LocalRieszRealDxxxx μ x y) x := by
  have hs := hasDerivAt_sin_phase_angle x
  have hc := hasDerivAt_cos_phase_angle x
  have hB := hasDerivAt_cos_sq_sub_sin_sq_phase x
  have hN : HasDerivAt (fun _ : ℝ => μ + Real.sin (2 * Real.pi * y) ^ 2) 0 x :=
    hasDerivAt_const x _
  have hD := hasDerivAt_b1A2LocalDenominator_x μ x y
  have hD0 := (b1A2LocalDenominator_pos hμ x y).ne'
  have h₁ := (((hs.mul hc).mul hN).div (hD.pow 2) (pow_ne_zero 2 hD0)).const_mul
    (-8 * (2 * Real.pi) ^ 3)
  have h₂ := ((((hs.mul hc).mul hB).mul hN).div (hD.pow 3)
    (pow_ne_zero 3 hD0)).const_mul (-24 * (2 * Real.pi) ^ 3)
  have h₃ := ((((hs.pow 3).mul (hc.pow 3)).mul hN).div (hD.pow 4)
    (pow_ne_zero 4 hD0)).const_mul (48 * (2 * Real.pi) ^ 3)
  have h := (h₁.add h₂).add h₃
  unfold b1A2LocalRieszRealDxxx b1A2LocalRieszRealDxxxx
  convert h using 1 <;> try rfl
  case e'_8 =>
    funext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    ring
  case e'_9 =>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply,
      pow_one, Nat.cast_ofNat, Nat.reduceSub] at h ⊢
    field_simp [hD0]
    ring

/-- The computed fourth derivative is the literal fourth partial. -/
lemma partialX_b1A2LocalRieszDxxx {μ : ℝ} (hμ : 0 < μ) :
    partialX (b1A2LocalRieszDxxx μ) = b1A2LocalRieszDxxxx μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (b1A2LocalRieszDxxx μ)) := by
    rw [← partialX_b1A2LocalRieszDxx hμ, ← partialX_b1A2LocalRieszDx hμ,
      ← partialX_b1A2LocalRiesz hμ]
    exact (contDiff_partialX (contDiff_partialX (contDiff_partialX
      (contDiff_b1A2LocalRiesz hμ)))).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  exact (hasDerivAt_b1A2LocalRieszRealDxxxx hμ x y).ofReal_comp.deriv

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

/-- Quotient comparison when the numerator has one less power of `D` than
its denominator.  The quartic weight then leaves only a harmless radius. -/
private lemma quartic_abs_div_mul_of_pow {C r D a : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hD : 0 < D) (hrD : 4 * r ^ 2 ≤ D)
    (ha : |a| ≤ C * D ^ (k + 1)) :
    r ^ 4 * |a / (D ^ (k + 1) * D)| ≤ C * r ^ 2 / 4 := by
  have hB : 0 < D ^ (k + 1) := pow_pos hD _
  have hquot : |a / (D ^ (k + 1) * D)| ≤ C / D := by
    rw [abs_div, abs_of_pos (mul_pos hB hD)]
    calc
      |a| / (D ^ (k + 1) * D) ≤
          (C * D ^ (k + 1)) / (D ^ (k + 1) * D) :=
        div_le_div_of_nonneg_right ha (by positivity)
      _ = C / D := by field_simp [hD.ne', hB.ne']
  have hratio : r ^ 2 / D ≤ 1 / 4 := by
    rw [div_le_iff₀ hD]
    nlinarith
  calc
    r ^ 4 * |a / (D ^ (k + 1) * D)| ≤ r ^ 4 * (C / D) :=
      mul_le_mul_of_nonneg_left hquot (by positivity)
    _ = C * r ^ 2 * (r ^ 2 / D) := by field_simp [hD.ne']
    _ ≤ C * r ^ 2 * (1 / 4) := by gcongr
    _ = C * r ^ 2 / 4 := by ring

/-- Two spare denominator powers make the quartic weighted quotient directly
bounded by `C/16`. -/
private lemma quartic_abs_div_mul_sq_of_pow {C r D a : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hD : 0 < D) (hrD : 4 * r ^ 2 ≤ D)
    (ha : |a| ≤ C * D ^ (k + 1)) :
    r ^ 4 * |a / (D ^ (k + 1) * D ^ 2)| ≤ C / 16 := by
  have hB : 0 < D ^ (k + 1) := pow_pos hD _
  have hquot : |a / (D ^ (k + 1) * D ^ 2)| ≤ C / D ^ 2 := by
    rw [abs_div, abs_of_pos (mul_pos hB (pow_pos hD 2))]
    calc
      |a| / (D ^ (k + 1) * D ^ 2) ≤
          (C * D ^ (k + 1)) / (D ^ (k + 1) * D ^ 2) :=
        div_le_div_of_nonneg_right ha (by positivity)
      _ = C / D ^ 2 := by field_simp [hD.ne', hB.ne']
  have hratio : r ^ 2 / D ≤ 1 / 4 := by
    rw [div_le_iff₀ hD]
    nlinarith
  have hratio0 : 0 ≤ r ^ 2 / D := div_nonneg (sq_nonneg r) hD.le
  calc
    r ^ 4 * |a / (D ^ (k + 1) * D ^ 2)| ≤ r ^ 4 * (C / D ^ 2) :=
      mul_le_mul_of_nonneg_left hquot (by positivity)
    _ = C * (r ^ 2 / D) ^ 2 := by field_simp [hD.ne']
    _ ≤ C * (1 / 4) ^ 2 := by gcongr
    _ = C / 16 := by ring

/-- **Mass-uniform quartic angular estimate for the literal fourth pure-`x`
local-Riesz derivative.**  The five displayed terms in the derivative formula
have respectively one, one, two, two and two spare denominator powers. -/
theorem quartic_mul_norm_b1A2LocalRieszDxxxx_le_of_denominator
    {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hq : 0 ≤ x ^ 2 + y ^ 2) (hq1 : x ^ 2 + y ^ 2 ≤ 1)
    (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    (Real.sqrt (x ^ 2 + y ^ 2)) ^ 4 * ‖b1A2LocalRieszDxxxx μ x y‖ ≤
      60 * (2 * Real.pi) ^ 4 := by
  let p := 2 * Real.pi
  let s := Real.sin (2 * Real.pi * x)
  let c := Real.cos (2 * Real.pi * x)
  let N := μ + Real.sin (2 * Real.pi * y) ^ 2
  let B := c ^ 2 - s ^ 2
  let H := B ^ 2 - 4 * s ^ 2 * c ^ 2
  let D := b1A2LocalDenominator μ x y
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  let sd := Real.sqrt D
  have hDp : 0 < D := b1A2LocalDenominator_pos hμ x y
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have hND : N ≤ D := b1A2LocalDenominator_ge_transverse hμ x y
  have hs : |s| ≤ sd := by
    apply (Real.le_sqrt (abs_nonneg _) hDp.le).2
    rw [sq_abs]
    exact b1A2LocalDenominator_ge_sine_sq hμ x y
  have hc : |c| ≤ 1 := Real.abs_cos_le_one _
  have hB : |B| ≤ 1 := abs_cos_sq_sub_sin_sq_le_one _
  have hp : 0 < p := by dsimp [p]; positivity
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hq
  have hrD : 4 * r ^ 2 ≤ D := by rwa [hr2]
  have hr1 : r ≤ 1 := by nlinarith [sq_nonneg (r - 1)]
  have hsd : 0 ≤ sd := Real.sqrt_nonneg D
  have hDs : sd ^ 2 = D := Real.sq_sqrt hDp.le
  have hs2 : |s| ^ 2 ≤ D := by
    calc |s| ^ 2 ≤ sd ^ 2 := pow_le_pow_left₀ (abs_nonneg s) hs 2
      _ = D := hDs
  have hc2 : |c| ^ 2 ≤ 1 := by
    calc |c| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg c) hc 2
      _ = 1 := by norm_num
  have ha1 : |B * N| ≤ (1 : ℝ) * D ^ (0 + 1) := by
    simp only [Nat.zero_add, pow_one, one_mul, abs_mul, abs_of_nonneg hN0]
    simpa only [one_mul] using mul_le_mul hB hND hN0 (by norm_num)
  have ha2 : |s ^ 2 * c ^ 2 * N| ≤ (1 : ℝ) * D ^ (1 + 1) := by
    simp only [one_mul, abs_mul, abs_pow, abs_of_nonneg hN0]
    calc
      |s| ^ 2 * |c| ^ 2 * N ≤ D * 1 * D := by gcongr
      _ = D ^ (1 + 1) := by ring
  have hBsq : |B ^ 2| ≤ 1 := by
    rw [abs_pow]
    calc |B| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg B) hB 2
      _ = 1 := by norm_num
  have hsc : |4 * s ^ 2 * c ^ 2| ≤ 4 := by
    simp only [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4)]
    calc
      4 * |s| ^ 2 * |c| ^ 2 ≤ 4 * 1 * 1 := by
        gcongr
        exact (pow_le_pow_left₀ (abs_nonneg s) (Real.abs_sin_le_one _) 2).trans (by norm_num)
      _ = 4 := by norm_num
  have hH : |H| ≤ 5 := by
    calc
      |H| ≤ |B ^ 2| + |4 * s ^ 2 * c ^ 2| := abs_sub_le_add_abs _ _
      _ ≤ 1 + 4 := add_le_add hBsq hsc
      _ = 5 := by norm_num
  have ha3 : |H * N| ≤ (5 : ℝ) * D ^ (0 + 1) := by
    simp only [Nat.zero_add, pow_one, abs_mul, abs_of_nonneg hN0]
    exact mul_le_mul hH hND hN0 (by norm_num)
  have ha4 : |s ^ 2 * c ^ 2 * B * N| ≤ (1 : ℝ) * D ^ (1 + 1) := by
    simp only [one_mul, abs_mul, abs_pow, abs_of_nonneg hN0]
    calc
      |s| ^ 2 * |c| ^ 2 * |B| * N ≤ D * 1 * 1 * D := by gcongr
      _ = D ^ (1 + 1) := by ring
  have ha5 : |s ^ 4 * c ^ 4 * N| ≤ (1 : ℝ) * D ^ (2 + 1) := by
    simp only [one_mul, abs_mul, abs_pow, abs_of_nonneg hN0]
    have hs4 : |s| ^ 4 ≤ D ^ 2 := by
      calc
        |s| ^ 4 = (|s| ^ 2) ^ 2 := by ring
        _ ≤ D ^ 2 := pow_le_pow_left₀ (sq_nonneg |s|) hs2 2
    have hc4 : |c| ^ 4 ≤ 1 := by
      calc
        |c| ^ 4 ≤ (1 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg c) hc 4
        _ = 1 := by norm_num
    calc
      |s| ^ 4 * |c| ^ 4 * N ≤ D ^ 2 * 1 * D := by gcongr
      _ = D ^ (2 + 1) := by ring
  have h1 : r ^ 4 * |B * N / D ^ 2| ≤ r ^ 2 / 4 := by
    simpa only [Nat.zero_add, pow_one, pow_two, one_mul] using
      (quartic_abs_div_mul_of_pow (k := 0) (by norm_num : (0 : ℝ) ≤ 1)
        hr hDp hrD ha1)
  have h2 : r ^ 4 * |s ^ 2 * c ^ 2 * N / D ^ 3| ≤ r ^ 2 / 4 := by
    have h := quartic_abs_div_mul_of_pow (k := 1) (by norm_num : (0 : ℝ) ≤ 1)
      hr hDp hrD ha2
    convert h using 1 <;> ring
  have h3 : r ^ 4 * |H * N / D ^ 3| ≤ 5 / 16 := by
    have h := quartic_abs_div_mul_sq_of_pow (k := 0) (by norm_num : (0 : ℝ) ≤ 5)
      hr hDp hrD ha3
    convert h using 1 <;> ring
  have h4 : r ^ 4 * |s ^ 2 * c ^ 2 * B * N / D ^ 4| ≤ 1 / 16 := by
    have h := quartic_abs_div_mul_sq_of_pow (k := 1) (by norm_num : (0 : ℝ) ≤ 1)
      hr hDp hrD ha4
    convert h using 1 <;> ring
  have h5 : r ^ 4 * |s ^ 4 * c ^ 4 * N / D ^ 5| ≤ 1 / 16 := by
    have h := quartic_abs_div_mul_sq_of_pow (k := 2) (by norm_num : (0 : ℝ) ≤ 1)
      hr hDp hrD ha5
    convert h using 1 <;> ring
  change r ^ 4 * ‖b1A2LocalRieszDxxxx μ x y‖ ≤ 60 * p ^ 4
  rw [b1A2LocalRieszDxxxx, Complex.norm_real, Real.norm_eq_abs]
  change r ^ 4 * |-8 * p ^ 4 * (B * N / D ^ 2) +
    32 * p ^ 4 * (s ^ 2 * c ^ 2 * N / D ^ 3) -
    24 * p ^ 4 * (H * N / D ^ 3) +
    288 * p ^ 4 * (s ^ 2 * c ^ 2 * B * N / D ^ 4) -
    384 * p ^ 4 * (s ^ 4 * c ^ 4 * N / D ^ 5)| ≤ 60 * p ^ 4
  calc
    _ ≤ 8 * p ^ 4 * (r ^ 4 * |B * N / D ^ 2|) +
        32 * p ^ 4 * (r ^ 4 * |s ^ 2 * c ^ 2 * N / D ^ 3|) +
        24 * p ^ 4 * (r ^ 4 * |H * N / D ^ 3|) +
        288 * p ^ 4 * (r ^ 4 * |s ^ 2 * c ^ 2 * B * N / D ^ 4|) +
        384 * p ^ 4 * (r ^ 4 * |s ^ 4 * c ^ 4 * N / D ^ 5|) := by
      have htri : |-8 * p ^ 4 * (B * N / D ^ 2) +
          32 * p ^ 4 * (s ^ 2 * c ^ 2 * N / D ^ 3) -
          24 * p ^ 4 * (H * N / D ^ 3) +
          288 * p ^ 4 * (s ^ 2 * c ^ 2 * B * N / D ^ 4) -
          384 * p ^ 4 * (s ^ 4 * c ^ 4 * N / D ^ 5)| ≤
          8 * p ^ 4 * |B * N / D ^ 2| +
          32 * p ^ 4 * |s ^ 2 * c ^ 2 * N / D ^ 3| +
          24 * p ^ 4 * |H * N / D ^ 3| +
          288 * p ^ 4 * |s ^ 2 * c ^ 2 * B * N / D ^ 4| +
          384 * p ^ 4 * |s ^ 4 * c ^ 4 * N / D ^ 5| := by
        calc
          |-8 * p ^ 4 * (B * N / D ^ 2) +
              32 * p ^ 4 * (s ^ 2 * c ^ 2 * N / D ^ 3) -
              24 * p ^ 4 * (H * N / D ^ 3) +
              288 * p ^ 4 * (s ^ 2 * c ^ 2 * B * N / D ^ 4) -
              384 * p ^ 4 * (s ^ 4 * c ^ 4 * N / D ^ 5)| ≤
              |-8 * p ^ 4 * (B * N / D ^ 2) +
              32 * p ^ 4 * (s ^ 2 * c ^ 2 * N / D ^ 3) -
              24 * p ^ 4 * (H * N / D ^ 3) +
              288 * p ^ 4 * (s ^ 2 * c ^ 2 * B * N / D ^ 4)| +
              |384 * p ^ 4 * (s ^ 4 * c ^ 4 * N / D ^ 5)| :=
            abs_sub_le_add_abs _ _
          _ ≤ (|-8 * p ^ 4 * (B * N / D ^ 2) +
              32 * p ^ 4 * (s ^ 2 * c ^ 2 * N / D ^ 3) -
              24 * p ^ 4 * (H * N / D ^ 3)| +
              |288 * p ^ 4 * (s ^ 2 * c ^ 2 * B * N / D ^ 4)|) +
              |384 * p ^ 4 * (s ^ 4 * c ^ 4 * N / D ^ 5)| :=
            add_le_add (abs_add_le _ _) le_rfl
          _ ≤ ((|-8 * p ^ 4 * (B * N / D ^ 2) +
              32 * p ^ 4 * (s ^ 2 * c ^ 2 * N / D ^ 3)| +
              |24 * p ^ 4 * (H * N / D ^ 3)|) +
              |288 * p ^ 4 * (s ^ 2 * c ^ 2 * B * N / D ^ 4)|) +
              |384 * p ^ 4 * (s ^ 4 * c ^ 4 * N / D ^ 5)| :=
            add_le_add (add_le_add (abs_sub_le_add_abs _ _) le_rfl) le_rfl
          _ ≤ (((|-8 * p ^ 4 * (B * N / D ^ 2)| +
              |32 * p ^ 4 * (s ^ 2 * c ^ 2 * N / D ^ 3)|) +
              |24 * p ^ 4 * (H * N / D ^ 3)|) +
              |288 * p ^ 4 * (s ^ 2 * c ^ 2 * B * N / D ^ 4)|) +
              |384 * p ^ 4 * (s ^ 4 * c ^ 4 * N / D ^ 5)| :=
            add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
          _ = 8 * p ^ 4 * |B * N / D ^ 2| +
              32 * p ^ 4 * |s ^ 2 * c ^ 2 * N / D ^ 3| +
              24 * p ^ 4 * |H * N / D ^ 3| +
              288 * p ^ 4 * |s ^ 2 * c ^ 2 * B * N / D ^ 4| +
              384 * p ^ 4 * |s ^ 4 * c ^ 4 * N / D ^ 5| := by
            simp only [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < p ^ 4),
              abs_of_pos (by positivity : (0 : ℝ) < 8 * p ^ 4),
              abs_of_pos (by positivity : (0 : ℝ) < 32 * p ^ 4),
              abs_of_pos (by positivity : (0 : ℝ) < 24 * p ^ 4),
              abs_of_pos (by positivity : (0 : ℝ) < 288 * p ^ 4),
              abs_of_pos (by positivity : (0 : ℝ) < 384 * p ^ 4)]
            ring
      calc
        _ ≤ r ^ 4 * (8 * p ^ 4 * |B * N / D ^ 2| +
            32 * p ^ 4 * |s ^ 2 * c ^ 2 * N / D ^ 3| +
            24 * p ^ 4 * |H * N / D ^ 3| +
            288 * p ^ 4 * |s ^ 2 * c ^ 2 * B * N / D ^ 4| +
            384 * p ^ 4 * |s ^ 4 * c ^ 4 * N / D ^ 5|) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
        _ = _ := by ring
    _ ≤ 8 * p ^ 4 * (r ^ 2 / 4) + 32 * p ^ 4 * (r ^ 2 / 4) +
        24 * p ^ 4 * (5 / 16) + 288 * p ^ 4 * (1 / 16) +
        384 * p ^ 4 * (1 / 16) := by gcongr
    _ = p ^ 4 * (10 * r ^ 2 + 99 / 2) := by ring
    _ ≤ 60 * p ^ 4 := by
      have hr20 : 0 ≤ r ^ 2 := sq_nonneg r
      rw [hr2] at hr20 ⊢
      nlinarith [pow_nonneg hp.le 4]

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

/-- Fourth uncut-Riesz residual, with the cutoff difference still undifferentiated. -/
def b1A2UncutRieszXXXXDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRieszDxxxx μ x y) *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)

lemma contDiff_b1A2LocalRieszDxxx' {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDxxx μ)) := by
  rw [← partialX_b1A2LocalRieszDxx hμ, ← partialX_b1A2LocalRieszDx hμ,
    ← partialX_b1A2LocalRiesz hμ]
  exact contDiff_partialX (contDiff_partialX (contDiff_partialX
    (contDiff_b1A2LocalRiesz hμ)))

lemma contDiff_b1A2LocalRieszDxxxx {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDxxxx μ)) := by
  rw [← partialX_b1A2LocalRieszDxxx hμ]
  exact contDiff_partialX (contDiff_b1A2LocalRieszDxxx' hμ)

lemma periodic_x_b1A2LocalRieszDxxxx {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    Function.Periodic (fun x => b1A2LocalRieszDxxxx μ x y) 1 := by
  have hd : Differentiable ℝ (Function.uncurry (b1A2LocalRieszDxxx μ)) :=
    (contDiff_b1A2LocalRieszDxxx' hμ).differentiable (by simp)
  rw [← partialX_b1A2LocalRieszDxxx hμ]
  exact periodicX_partialX hd
    (periodic_x_b1A2LocalRieszDxxx hμ) y

lemma periodic_y_b1A2LocalRieszDxxxx {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    Function.Periodic (b1A2LocalRieszDxxxx μ x) 1 := by
  have hd : Differentiable ℝ (Function.uncurry (b1A2LocalRieszDxxx μ)) :=
    (contDiff_b1A2LocalRieszDxxx' hμ).differentiable (by simp)
  rw [← partialX_b1A2LocalRieszDxxx hμ]
  exact periodicY_partialX hd
    (periodic_y_b1A2LocalRieszDxxx hμ) x

lemma contDiff_b1A2UncutRieszXXXXDyadicResidual {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2UncutRieszXXXXDyadicResidual μ j)) := by
  exact (contDiff_const.mul (contDiff_b1A2LocalRieszDxxxx hμ)).mul
    ((contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1)))

lemma smoothPeriodicLow_b1A2UncutRieszXXXXDyadicResidual_periodic
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    (∀ y, Function.Periodic
      (fun x => b1A2UncutRieszXXXXDyadicResidual μ j x y) 1) ∧
    (∀ x, Function.Periodic (b1A2UncutRieszXXXXDyadicResidual μ j x) 1) := by
  constructor
  · intro y
    exact (periodicLow_mul (periodicLow_const 2)
      (periodic_x_b1A2LocalRieszDxxxx hμ y)).mul
      (periodicLow_sub (periodic_x_b1A2LowDyadicCutoff j y)
        (periodic_x_b1A2LowDyadicCutoff (j + 1) y))
  · intro x
    exact (periodicLow_mul (periodicLow_const 2)
      (periodic_y_b1A2LocalRieszDxxxx hμ x)).mul
      (periodicLow_sub (periodic_y_b1A2LowDyadicCutoff j x)
        (periodic_y_b1A2LowDyadicCutoff (j + 1) x))

/-- Exact annular support of the fourth uncut residual. -/
theorem b1A2UncutRieszXXXXDyadicResidual_eq_zero_of_not_mem_annulus
    (μ : ℝ) (j : ℕ) {x y : ℝ}
    (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    b1A2UncutRieszXXXXDyadicResidual μ j x y = 0 := by
  by_cases ho : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
  · have hi : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y < (1 / 16 : ℝ) :=
      lt_of_not_ge (fun hi => hx ⟨ho, hi⟩)
    rw [b1A2UncutRieszXXXXDyadicResidual,
      b1A2LowDyadicCutoff_sub_eq_zero_of_inner j hi, mul_zero]
  · have ho' : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y :=
      lt_of_not_ge ho
    rw [b1A2UncutRieszXXXXDyadicResidual,
      b1A2LowDyadicCutoff_sub_eq_zero_of_outer j ho', mul_zero]

/-- Centered-square vanishing follows from the same cutoff-support laws. -/
lemma b1A2UncutRieszXXXXDyadicResidual_eq_zero_of_radius_le_x
    {μ : ℝ} {j : ℕ} {x y : ℝ}
    (hr : b1A2LowCoreAreaRadius j ≤ |x|) (hx : |x| ≤ 1 / 2) :
    b1A2UncutRieszXXXXDyadicResidual μ j x y = 0 := by
  have hj : b1A2LowDyadicCutoffReal j x y = 0 := by
    by_contra hn
    exact (not_lt_of_ge hr)
      (abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero hx hn)
  have hj1 : b1A2LowDyadicCutoffReal (j + 1) x y = 0 := by
    by_contra hn
    have hlt := abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero hx hn
    exact (not_lt_of_ge (hr.trans' (b1A2LowCoreAreaRadius_succ_le j))) hlt
  simp [b1A2UncutRieszXXXXDyadicResidual, b1A2LowDyadicCutoff, hj, hj1]

lemma b1A2UncutRieszXXXXDyadicResidual_eq_zero_of_radius_le_y
    {μ : ℝ} {j : ℕ} {x y : ℝ}
    (hr : b1A2LowCoreAreaRadius j ≤ |y|) (hy : |y| ≤ 1 / 2) :
    b1A2UncutRieszXXXXDyadicResidual μ j x y = 0 := by
  have hj : b1A2LowDyadicCutoffReal j x y = 0 := by
    by_contra hn
    exact (not_lt_of_ge hr)
      (abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero_y hy hn)
  have hj1 : b1A2LowDyadicCutoffReal (j + 1) x y = 0 := by
    by_contra hn
    have hlt := abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero_y hy hn
    exact (not_lt_of_ge (hr.trans' (b1A2LowCoreAreaRadius_succ_le j))) hlt
  simp [b1A2UncutRieszXXXXDyadicResidual, b1A2LowDyadicCutoff, hj, hj1]

theorem norm_b1A2UncutRieszXXXXDyadicResidual_le {μ : ℝ} (hμ : 0 < μ)
    (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j)
    (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖b1A2UncutRieszXXXXDyadicResidual μ j x y‖ ≤
      240 * (2 * Real.pi) ^ 4 / (b1A2UncutRieszSingularRadius j) ^ 4 := by
  by_cases hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · have hxc : |x| ≤ (1 / 2 : ℝ) :=
      hx.trans (b1A2LowCoreAreaRadius_le_half j)
    have hyc : |y| ≤ (1 / 2 : ℝ) :=
      hy.trans (b1A2LowCoreAreaRadius_le_half j)
    have hρ0 : 0 ≤ b1A2LowCutoffRho x y := by
      unfold b1A2LowCutoffRho
      positivity
    have hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ) := by
      calc
        b1A2LowCutoffRho x y ≤ (4 : ℝ) ^ j * b1A2LowCutoffRho x y := by
          have hone : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          nlinarith
        _ ≤ (3 / 16 : ℝ) := hm.1
    have hD := b1A2LocalDenominator_support_lower hμ hxc hyc hρ
    have hq : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have hx2 : x ^ 2 ≤ (1 / 4 : ℝ) := by
      have hprod : 0 ≤ (1 / 2 - |x|) * (1 / 2 + |x|) :=
        mul_nonneg (by linarith) (by positivity)
      nlinarith [sq_abs x]
    have hy2 : y ^ 2 ≤ (1 / 4 : ℝ) := by
      have hprod : 0 ≤ (1 / 2 - |y|) * (1 / 2 + |y|) :=
        mul_nonneg (by linarith) (by positivity)
      nlinarith [sq_abs y]
    have hq1 : x ^ 2 + y ^ 2 ≤ 1 := by linarith
    have hquartic := quartic_mul_norm_b1A2LocalRieszDxxxx_le_of_denominator
      hμ hq hq1 hD
    obtain ⟨hqlo, _⟩ := quadratic_bounds_of_mem_b1A2LowModelZeroDyadicAnnulus
      hxc hyc hm
    have hbpos := b1A2UncutRieszSingularRadius_pos j
    have hb : b1A2UncutRieszSingularRadius j ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
      apply (Real.le_sqrt hbpos.le hq).2
      rw [b1A2UncutRieszSingularRadius_sq]
      exact hqlo
    have hb4 : (b1A2UncutRieszSingularRadius j) ^ 4 ≤
        (Real.sqrt (x ^ 2 + y ^ 2)) ^ 4 :=
      pow_le_pow_left₀ hbpos.le hb 4
    have hqpos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := hbpos.trans_le hb
    have hn : ‖b1A2LocalRieszDxxxx μ x y‖ ≤
        60 * (2 * Real.pi) ^ 4 / (b1A2UncutRieszSingularRadius j) ^ 4 := by
      calc
        ‖b1A2LocalRieszDxxxx μ x y‖ ≤
            60 * (2 * Real.pi) ^ 4 / (Real.sqrt (x ^ 2 + y ^ 2)) ^ 4 := by
          apply (le_div_iff₀ (pow_pos hqpos 4)).2
          simpa only [mul_comm] using hquartic
        _ ≤ 60 * (2 * Real.pi) ^ 4 /
            (b1A2UncutRieszSingularRadius j) ^ 4 := by
          exact div_le_div_of_nonneg_left (by positivity) (pow_pos hbpos 4) hb4
    have hΔ : ‖b1A2LowDyadicCutoff j x y -
        b1A2LowDyadicCutoff (j + 1) x y‖ ≤ 2 := by
      calc
        _ ≤ ‖b1A2LowDyadicCutoff j x y‖ +
            ‖b1A2LowDyadicCutoff (j + 1) x y‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (norm_b1A2LowDyadicCutoff_le_one j x y)
          (norm_b1A2LowDyadicCutoff_le_one (j + 1) x y)
        _ = 2 := by norm_num
    unfold b1A2UncutRieszXXXXDyadicResidual
    calc
      ‖(2 * b1A2LocalRieszDxxxx μ x y) *
          (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)‖ =
          2 * ‖b1A2LocalRieszDxxxx μ x y‖ *
            ‖b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y‖ := by
        simp only [norm_mul, norm_ofNat]
      _ ≤ 2 * ‖b1A2LocalRieszDxxxx μ x y‖ * 2 := by gcongr
      _ = 4 * ‖b1A2LocalRieszDxxxx μ x y‖ := by ring
      _ ≤ 4 * (60 * (2 * Real.pi) ^ 4 /
          (b1A2UncutRieszSingularRadius j) ^ 4) := by gcongr
      _ = 240 * (2 * Real.pi) ^ 4 /
          (b1A2UncutRieszSingularRadius j) ^ 4 := by ring
  · rw [b1A2UncutRieszXXXXDyadicResidual_eq_zero_of_not_mem_annulus μ j hm,
      norm_zero]
    exact div_nonneg (by positivity)
      (pow_pos (b1A2UncutRieszSingularRadius_pos j) 4).le


/-- Fourth-degree dyadic `L1` growth of the literal uncut fourth residual. -/
theorem periodicL1Norm_b1A2UncutRieszXXXXDyadicResidual_le {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (b1A2UncutRieszXXXXDyadicResidual μ j) ≤
      15728640 * Real.pi ^ 8 * (4 : ℝ) ^ j := by
  let C : ℝ := 240 * (2 * Real.pi) ^ 4 /
    (b1A2UncutRieszSingularRadius j) ^ 4
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hr : 0 ≤ r := (b1A2LowCoreAreaRadius_pos j).le
  have hrhalf : r ≤ 1 / 2 := b1A2LowCoreAreaRadius_le_half j
  have hp := smoothPeriodicLow_b1A2UncutRieszXXXXDyadicResidual_periodic hμ j
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := b1A2UncutRieszXXXXDyadicResidual μ j) hp.1 hp.2 hr hrhalf
    (fun _ _ hx hxc => b1A2UncutRieszXXXXDyadicResidual_eq_zero_of_radius_le_x hx hxc)
    (fun _ _ hy hyc => b1A2UncutRieszXXXXDyadicResidual_eq_zero_of_radius_le_y hy hyc)
    (fun _ _ hx hy => norm_b1A2UncutRieszXXXXDyadicResidual_le hμ j hx hy)
  calc
    periodicL1Norm (b1A2UncutRieszXXXXDyadicResidual μ j) ≤ 4 * C * r ^ 2 := h
    _ = 15728640 * Real.pi ^ 8 * (4 : ℝ) ^ j := by
      rw [four_pow_eq_two_pow_sq]
      dsimp [C, r, b1A2UncutRieszSingularRadius, b1A2LowCoreAreaRadius]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      ring

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

def b1A2UncutRieszXXXXPhasePerturbation (n n' : TwoIndex)
    (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (periodicPhasePair (n - n') x y - 1) *
    b1A2UncutRieszXXXXDyadicResidual μ j x y

lemma continuous_b1A2UncutRieszXXXXPhasePerturbation {μ : ℝ} (hμ : 0 < μ)
    (j : ℕ) (n n' : TwoIndex) :
    Continuous (Function.uncurry
      (b1A2UncutRieszXXXXPhasePerturbation n n' μ j)) :=
  ((continuous_periodicPhasePair (n - n')).sub continuous_const).mul
    (contDiff_b1A2UncutRieszXXXXDyadicResidual hμ j).continuous

lemma periodic_x_b1A2UncutRieszXXXXPhasePerturbation {μ : ℝ} (hμ : 0 < μ)
    (j : ℕ) (n n' : TwoIndex) (y : ℝ) :
    Function.Periodic
      (fun x => b1A2UncutRieszXXXXPhasePerturbation n n' μ j x y) 1 := by
  intro x
  unfold b1A2UncutRieszXXXXPhasePerturbation
  dsimp only
  rw [show periodicPhasePair (n - n') (x + 1) y =
      periodicPhasePair (n - n') x y from periodic_phasePair_x (n - n') y x,
    show b1A2UncutRieszXXXXDyadicResidual μ j (x + 1) y =
      b1A2UncutRieszXXXXDyadicResidual μ j x y from
      (smoothPeriodicLow_b1A2UncutRieszXXXXDyadicResidual_periodic hμ j).1 y x]

lemma periodic_y_b1A2UncutRieszXXXXPhasePerturbation {μ : ℝ} (hμ : 0 < μ)
    (j : ℕ) (n n' : TwoIndex) (x : ℝ) :
    Function.Periodic
      (b1A2UncutRieszXXXXPhasePerturbation n n' μ j x) 1 := by
  intro y
  unfold b1A2UncutRieszXXXXPhasePerturbation
  rw [show periodicPhasePair (n - n') x (y + 1) =
      periodicPhasePair (n - n') x y from periodic_phasePair_y (n - n') x y,
    show b1A2UncutRieszXXXXDyadicResidual μ j x (y + 1) =
      b1A2UncutRieszXXXXDyadicResidual μ j x y from
      (smoothPeriodicLow_b1A2UncutRieszXXXXDyadicResidual_periodic hμ j).2 x y]

/-- Mass- and shell-uniform period `L1` control of the uncut fourth-residual
phase difference.  The quartic annular amplitude, linear phase cost and square
support contribute respectively `2^(4j)`, `2^(-j)` and `2^(-2j)`. -/
theorem periodicL1Norm_b1A2UncutRieszXXXXPhasePerturbation_le
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n n' : TwoIndex) :
    periodicL1Norm (b1A2UncutRieszXXXXPhasePerturbation n n' μ j) ≤
      1966080 * Real.pi ^ 5 * (2 * Real.pi) ^ 4 * (2 : ℝ) ^ j * dist n n' := by
  let r : ℝ := b1A2LowCoreAreaRadius j
  let b : ℝ := b1A2UncutRieszSingularRadius j
  let C : ℝ := (4 * Real.pi * r * dist n n') *
    (240 * (2 * Real.pi) ^ 4 / b ^ 4)
  have hr : 0 ≤ r := (b1A2LowCoreAreaRadius_pos j).le
  have hb : 0 < b := b1A2UncutRieszSingularRadius_pos j
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := b1A2UncutRieszXXXXPhasePerturbation n n' μ j)
    (periodic_x_b1A2UncutRieszXXXXPhasePerturbation hμ j n n')
    (periodic_y_b1A2UncutRieszXXXXPhasePerturbation hμ j n n')
    hr (b1A2LowCoreAreaRadius_le_half j)
    (by
      intro x y hx hxc
      unfold b1A2UncutRieszXXXXPhasePerturbation
      rw [b1A2UncutRieszXXXXDyadicResidual_eq_zero_of_radius_le_x hx hxc,
        mul_zero])
    (by
      intro x y hy hyc
      unfold b1A2UncutRieszXXXXPhasePerturbation
      rw [b1A2UncutRieszXXXXDyadicResidual_eq_zero_of_radius_le_y hy hyc,
        mul_zero])
    (C := C)
    (by
      intro x y hx hy
      have hp := norm_periodicPhasePair_sub_one_le n n' hr hx hy
      have hres := norm_b1A2UncutRieszXXXXDyadicResidual_le hμ j hx hy
      change ‖(periodicPhasePair (n - n') x y - 1) *
        b1A2UncutRieszXXXXDyadicResidual μ j x y‖ ≤ C
      rw [norm_mul]
      apply mul_le_mul hp hres (norm_nonneg _)
      exact mul_nonneg (by positivity) (by positivity))
  calc
    periodicL1Norm (b1A2UncutRieszXXXXPhasePerturbation n n' μ j) ≤
        4 * C * r ^ 2 := h
    _ = 1966080 * Real.pi ^ 5 * (2 * Real.pi) ^ 4 * (2 : ℝ) ^ j * dist n n' := by
      dsimp [C, r, b, b1A2LowCoreAreaRadius, b1A2UncutRieszSingularRadius]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      ring


end
end SquareIce.MassiveMultiplier
