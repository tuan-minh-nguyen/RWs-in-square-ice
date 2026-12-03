import SquareIce.Analysis.O3ActualCeldecEnergy

/-!
# Scalar absorption used by the fixed-cutoff `celdec` estimate

These lemmas keep the exact geometric side ratio, normalized operator moment
and exceptional-event square root.  They are the algebraic consumer of the
flattened one-scale contraction, not a new contraction hypothesis.
-/

namespace SquareIce.O3CeldecScalar

open scoped BigOperators InnerProductSpace ENNReal

set_option warningAsError true
set_option autoImplicit false

/-- The local nested scale inequality implies the full-square scale
inequality, since the outer tiling factor is at least one. -/
theorem nested_global_scale_of_local
    (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
    (ν s C₀ : ℝ)
    (hlocal : (k : ℝ) ≤ Real.sqrt (2 * C₀ * ν / s) * ((M * k : ℕ) : ℝ)) :
    (k : ℝ) ≤ Real.sqrt (2 * C₀ * ν / s) * ((N * (M * k) : ℕ) : ℝ) := by
  let a := Real.sqrt (2 * C₀ * ν / s)
  let r := ((M * k : ℕ) : ℝ)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hr : 0 < r := by
    dsimp only [r]
    exact_mod_cast Nat.mul_pos hM hk
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have har : 0 ≤ a * r := mul_nonneg ha hr.le
  calc
    (k : ℝ) ≤ a * r := hlocal
    _ ≤ (N : ℝ) * (a * r) := by nlinarith
    _ = a * ((N : ℝ) * r) := by ring
    _ = a * ((N * (M * k) : ℕ) : ℝ) := by
      dsimp only [r]
      norm_num [Nat.cast_mul]

/-- The non-normalized one-scale remainder is controlled by the manuscript's
geometric/height and exceptional-probability bracket. -/
theorem celdec_remainder_le
    {A δ v H M q b : ℝ}
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hv : 0 ≤ v) (hH : 0 ≤ H)
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hb : 0 ≤ b) :
    16 * A * δ * v * H * M * q + 32 * M * q * b ≤
      (16 * A + 32) * (1 + M) * q * (δ * (1 + v * H) + b) := by
  have hbracket : δ * (1 + v * H) ≤ δ * (1 + v * H) + b := by linarith
  have hleft :
      16 * A * δ * v * H * M * q ≤ 16 * A * M * q * (δ * (1 + v * H)) := by
    have hextra : 0 ≤ 16 * A * M * q * δ := by positivity
    nlinarith
  have hleft' :
      16 * A * M * q * (δ * (1 + v * H)) ≤
        16 * A * (1 + M) * q * (δ * (1 + v * H) + b) := by
    calc
      _ ≤ 16 * A * M * q * (δ * (1 + v * H) + b) := by
        exact mul_le_mul_of_nonneg_left hbracket (by positivity)
      _ ≤ _ := by
        have hfactor : M ≤ 1 + M := by linarith
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          (mul_le_mul_of_nonneg_left hfactor
            (by positivity : 0 ≤ 16 * A * q * (δ * (1 + v * H) + b)))
  have hright : 32 * M * q * b ≤
      32 * (1 + M) * q * (δ * (1 + v * H) + b) := by
    calc
      _ ≤ 32 * M * q * (δ * (1 + v * H) + b) := by
        have hbB : b ≤ δ * (1 + v * H) + b := by
          have : 0 ≤ δ * (1 + v * H) := by positivity
          linarith
        exact mul_le_mul_of_nonneg_left hbB (by positivity)
      _ ≤ _ := by
        have hfactor : M ≤ 1 + M := by linarith
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          (mul_le_mul_of_nonneg_left hfactor
            (by positivity : 0 ≤ 32 * q * (δ * (1 + v * H) + b)))
  calc
    _ ≤ 16 * A * M * q * (δ * (1 + v * H)) +
        32 * (1 + M) * q * (δ * (1 + v * H) + b) := add_le_add hleft hright
    _ ≤ 16 * A * (1 + M) * q * (δ * (1 + v * H) + b) +
        32 * (1 + M) * q * (δ * (1 + v * H) + b) := add_le_add hleft' le_rfl
    _ = _ := by ring

/-- Absorb the normalized one-scale contraction and replace its intermediate
mean by any proved predecessor bound.  The returned coefficient is explicit
and depends only on the fixed Poincare data and outer ratio, not on `M`, `q`,
the height or the exceptional probability. -/
theorem celdecay_of_energy_contraction
    {gn gm g0 ρ den a A δ v H Mn q b e C : ℝ}
    (hρ : 0 ≤ ρ) (hden : 0 < den) (hA : 0 ≤ A)
    (hδ : 0 ≤ δ) (hv : 0 ≤ v) (hH : 0 ≤ H) (hMn : 0 ≤ Mn)
    (hq : 0 ≤ q) (hb : 0 ≤ b) (he : 0 ≤ e) (hpre : gm ≤ g0)
    (hC : C = (a ^ 2 / 2 + 16 * A + 32) / den)
    (hrec : gn ≤ ρ * gm +
      (a ^ 2 / 2 * e + (16 * A * δ * v * H * Mn * q + 32 * Mn * q * b)) / den) :
    gn ≤ ρ * g0 + C * e + C * (1 + Mn) * q * (δ * (1 + v * H) + b) := by
  let R := 16 * A * δ * v * H * Mn * q + 32 * Mn * q * b
  let B := δ * (1 + v * H) + b
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have htail : 0 ≤ (1 + Mn) * q * B := by positivity
  have hnum : R ≤ (16 * A + 32) * (1 + Mn) * q * B := by
    exact celdec_remainder_le hA hδ hv hH hMn hq hb
  have hRdiv : R / den ≤ ((16 * A + 32) / den) * (1 + Mn) * q * B := by
    simpa only [div_mul_eq_mul_div, mul_assoc] using
      (div_le_div_of_nonneg_right hnum hden.le)
  have hCsplit : C = (a ^ 2 / 2) / den + (16 * A + 32) / den := by
    rw [hC]
    ring
  have hCfirst : (a ^ 2 / 2) / den ≤ C := by
    rw [hCsplit]
    have : 0 ≤ (16 * A + 32) / den := by positivity
    linarith
  have hCsecond : (16 * A + 32) / den ≤ C := by
    rw [hCsplit]
    have : 0 ≤ (a ^ 2 / 2) / den := by positivity
    linarith
  have hfirst : (a ^ 2 / 2 * e) / den ≤ C * e := by
    simpa only [div_mul_eq_mul_div, mul_assoc] using
      (mul_le_mul_of_nonneg_right hCfirst he)
  have hsecond : R / den ≤ C * (1 + Mn) * q * B := by
    calc
      R / den ≤ ((16 * A + 32) / den) * (1 + Mn) * q * B := hRdiv
      _ ≤ C * (1 + Mn) * q * B := by
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_right hCsecond htail)
  calc
    gn ≤ ρ * gm + (a ^ 2 / 2 * e + R) / den := hrec
    _ ≤ ρ * g0 + (a ^ 2 / 2 * e + R) / den :=
      add_le_add (mul_le_mul_of_nonneg_left hpre hρ) le_rfl
    _ = ρ * g0 + ((a ^ 2 / 2 * e) / den + R / den) := by rw [add_div]
    _ ≤ ρ * g0 + (C * e + C * (1 + Mn) * q * B) :=
      add_le_add le_rfl (add_le_add hfirst hsecond)
    _ = ρ * g0 + C * e + C * (1 + Mn) * q * B := by ring

end SquareIce.O3CeldecScalar
