import SquareIce.Probability.TiledCorrectorQbrackResidual

/-!
# Finite-horizon residual occupation for `qbrsum`

This file proves the Cauchy--Schwarz occupation bound used for the symmetric
cell error in `qbrsum`. Unlike the stationary fixed-time identity in
`TiledCorrectorQbrackFourCell`, the measure here is an arbitrary finite-horizon
path-space/occupation measure and the error is integrated over that measure.
No martingale, probability estimate, divergence-current estimate, centered
`d_r` estimate, or diffusive limit is asserted.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- Cauchy--Schwarz for a scalar observable dominated by a product of square
roots. The hypotheses are explicitly ae hypotheses, so the result also applies
on a good path-space event represented by a restricted measure. -/
theorem abs_integral_le_sqrt_integral_mul_sqrt_integral
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {e A B : Ω → ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ)
    (hA0 : 0 ≤ᵐ[μ] A) (hB0 : 0 ≤ᵐ[μ] B)
    (he : ∀ᵐ x ∂μ, |e x| ≤ Real.sqrt (A x) * Real.sqrt (B x)) :
    |∫ x, e x ∂μ| ≤
      Real.sqrt (∫ x, A x ∂μ) * Real.sqrt (∫ x, B x ∂μ) := by
  let X : Ω → ℝ := fun x => Real.sqrt (A x)
  let Y : Ω → ℝ := fun x => Real.sqrt (B x)
  have hXmeas : AEStronglyMeasurable X μ :=
    hA.aemeasurable.sqrt.aestronglyMeasurable
  have hYmeas : AEStronglyMeasurable Y μ :=
    hB.aemeasurable.sqrt.aestronglyMeasurable
  have hXsq : (fun x => X x ^ 2) =ᵐ[μ] A := by
    filter_upwards [hA0] with x hx
    exact Real.sq_sqrt hx
  have hYsq : (fun x => Y x ^ 2) =ᵐ[μ] B := by
    filter_upwards [hB0] with x hx
    exact Real.sq_sqrt hx
  have hXi : Integrable (fun x => X x ^ 2) μ := hA.congr hXsq.symm
  have hYi : Integrable (fun x => Y x ^ 2) μ := hB.congr hYsq.symm
  have hX : MemLp X 2 μ := (memLp_two_iff_integrable_sq hXmeas).2 hXi
  have hY : MemLp Y 2 μ := (memLp_two_iff_integrable_sq hYmeas).2 hYi
  have hprod : Integrable (X * Y) μ := hX.integrable_mul hY
  have hmajor0 : ‖∫ x, e x ∂μ‖ ≤ ∫ x, (X * Y) x ∂μ := by
    apply norm_integral_le_of_norm_le (f := e) (g := X * Y) hprod
    simpa only [Pi.mul_apply, Real.norm_eq_abs, X, Y] using he
  have hmajor : |∫ x, e x ∂μ| ≤ ∫ x, X x * Y x ∂μ := by
    simpa only [Real.norm_eq_abs, Pi.mul_apply] using hmajor0
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (f := X) (g := Y)
    (ae_of_all _ (fun x => Real.sqrt_nonneg _))
    (ae_of_all _ (fun x => Real.sqrt_nonneg _))
    (by simpa only [ENNReal.ofReal_ofNat] using hX)
    (by simpa only [ENNReal.ofReal_ofNat] using hY)
  have hXpow : (fun x => X x ^ (2 : ℝ)) =ᵐ[μ] A := by
    filter_upwards [hA0] with x hx
    rw [Real.rpow_two]
    exact Real.sq_sqrt hx
  have hYpow : (fun x => Y x ^ (2 : ℝ)) =ᵐ[μ] B := by
    filter_upwards [hB0] with x hx
    rw [Real.rpow_two]
    exact Real.sq_sqrt hx
  have hXint : (∫ x, X x ^ (2 : ℝ) ∂μ) = ∫ x, A x ∂μ :=
    integral_congr_ae hXpow
  have hYint : (∫ x, Y x ^ (2 : ℝ) ∂μ) = ∫ x, B x ∂μ :=
    integral_congr_ae hYpow
  rw [hXint, hYint] at hcs
  exact hmajor.trans (by simpa only [Real.sqrt_eq_rpow] using hcs)

/-- **Finite-horizon cell-residual occupation bound.** At each time/path,
`F` and `R` are arbitrary representatives of the same cell's minimizing and
residual fields. With `g=s⁻¹‖F-R‖²` and `d=‖F‖²+‖R‖²`, the absolute integrated
cell error is bounded by `√(s∫g)√(∫d/2)`. -/
theorem abs_integral_cellBracketError_le_sqrt_s_integral_g_mul_integral_d_half
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω} {F R : Ω → E} {s : ℝ}
    (hs : 0 < s)
    (hg : Integrable (fun x => cellBracketG s (F x) (R x)) μ)
    (hd : Integrable (fun x => cellBracketD (F x) (R x)) μ) :
    |∫ x, cellBracketError (F x) (R x) ∂μ| ≤
      Real.sqrt (s * ∫ x, cellBracketG s (F x) (R x) ∂μ) *
        Real.sqrt ((∫ x, cellBracketD (F x) (R x) ∂μ) / 2) := by
  let g : Ω → ℝ := fun x => cellBracketG s (F x) (R x)
  let d : Ω → ℝ := fun x => cellBracketD (F x) (R x)
  let A : Ω → ℝ := fun x => s * g x
  let B : Ω → ℝ := fun x => d x / 2
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x
    exact mul_nonneg (inv_nonneg.mpr hs.le) (sq_nonneg _)
  have hd0 : ∀ x, 0 ≤ d x := by
    intro x
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hA : Integrable A μ := hg.const_mul s
  have hB : Integrable B μ := hd.div_const 2
  have hA0 : 0 ≤ᵐ[μ] A := ae_of_all _ (fun x => mul_nonneg hs.le (hg0 x))
  have hB0 : 0 ≤ᵐ[μ] B := ae_of_all _ (fun x => div_nonneg (hd0 x) (by norm_num))
  have he : ∀ᵐ x ∂μ, |cellBracketError (F x) (R x)| ≤
      Real.sqrt (A x) * Real.sqrt (B x) := by
    apply ae_of_all
    intro x
    have hpoint := abs_cellBracketError_le_sqrt_s_g_d_half hs (F x) (R x)
    rw [Real.sqrt_mul (mul_nonneg hs.le (hg0 x))] at hpoint
    exact hpoint
  have hmain := abs_integral_le_sqrt_integral_mul_sqrt_integral
    (e := fun x => cellBracketError (F x) (R x)) hA hB hA0 hB0 he
  have hAint : (∫ x, A x ∂μ) = s * ∫ x, g x ∂μ := integral_const_mul s g
  have hBint : (∫ x, B x ∂μ) = (∫ x, d x ∂μ) / 2 := integral_div 2 d
  rw [hAint, hBint] at hmain
  exact hmain


/-- The two square-root budgets combine with no hidden logarithm or scale
replacement. Here `s ^ (-δ)` and `s ^ (1-δ/2)` are real powers. -/
theorem sqrt_scale_budget_mul_sqrt_energy_budget_div_two
    {s C T δ : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hT : 0 ≤ T) :
    Real.sqrt (s * (C * T * s ^ (-δ))) * Real.sqrt (C * T * s / 2) =
      C * T * s ^ (1 - δ / 2) / Real.sqrt 2 := by
  have hCT : 0 ≤ C * T := mul_nonneg hC hT
  have hrad1 : 0 ≤ s * (C * T * s ^ (-δ)) := by
    positivity
  have hrad2 : 0 ≤ C * T * s / 2 := by positivity
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hleft : 0 ≤ Real.sqrt (s * (C * T * s ^ (-δ))) *
      Real.sqrt (C * T * s / 2) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hright : 0 ≤ C * T * s ^ (1 - δ / 2) / Real.sqrt 2 := by
    positivity
  apply (sq_eq_sq₀ hleft hright).mp
  rw [mul_pow, Real.sq_sqrt hrad1, Real.sq_sqrt hrad2, div_pow,
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hrpow : s * s ^ (-δ) * s = s ^ (2 - δ) := by
    calc
      s * s ^ (-δ) * s = (s ^ (1 : ℝ) * s ^ (-δ)) * s ^ (1 : ℝ) := by simp
      _ = s ^ (1 + -δ) * s ^ (1 : ℝ) := by rw [Real.rpow_add hs]
      _ = s ^ (1 + -δ + 1) := by rw [Real.rpow_add hs (1 + -δ) 1]
      _ = s ^ (2 - δ) := by congr 1; ring
  have hpow : (s ^ (1 - δ / 2)) ^ 2 = s ^ (2 - δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 1
    ring
  rw [hpow]
  calc
    s * (C * T * s ^ (-δ)) * (C * T * s / 2) =
        (C * T) ^ 2 * (s * s ^ (-δ) * s) / 2 := by ring
    _ = (C * T) ^ 2 * s ^ (2 - δ) / 2 := by rw [hrpow]



/-- **Normalized `qbrsum` residual defect at scale `a`.**  The two good-event
occupation budgets are hypotheses, not proved here. Under them, division by
`a²` gives the explicit factor `C*T*s^(1-δ/2)/(√2*a²)`. In the source's
notation `a=a_T`, `s=bar{s}` and `T=m*T_n`, the further input `T_n*bar{s}/a_T²→1`
and `bar{s}^{-δ/2}→0` remains external to this deterministic estimate. -/
theorem abs_integral_cellBracketError_div_sq_le_normalized
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω} {F R : Ω → E}
    {s C T δ a : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hT : 0 ≤ T) (ha : 0 < a)
    (hg : Integrable (fun x => cellBracketG s (F x) (R x)) μ)
    (hd : Integrable (fun x => cellBracketD (F x) (R x)) μ)
    (hgb : (∫ x, cellBracketG s (F x) (R x) ∂μ) ≤ C * T * s ^ (-δ))
    (hdb : (∫ x, cellBracketD (F x) (R x) ∂μ) ≤ C * T * s) :
    |∫ x, cellBracketError (F x) (R x) ∂μ| / a ^ 2 ≤
      C * T * s ^ (1 - δ / 2) / (Real.sqrt 2 * a ^ 2) := by
  have hmain :=
    abs_integral_cellBracketError_le_sqrt_s_integral_g_mul_integral_d_half hs hg hd
  have hgb' : s * (∫ x, cellBracketG s (F x) (R x) ∂μ) ≤
      s * (C * T * s ^ (-δ)) := mul_le_mul_of_nonneg_left hgb hs.le
  have hdb' : (∫ x, cellBracketD (F x) (R x) ∂μ) / 2 ≤ C * T * s / 2 :=
    div_le_div_of_nonneg_right hdb (by norm_num)
  have hfactor :
      Real.sqrt (s * ∫ x, cellBracketG s (F x) (R x) ∂μ) *
          Real.sqrt ((∫ x, cellBracketD (F x) (R x) ∂μ) / 2) ≤
        Real.sqrt (s * (C * T * s ^ (-δ))) * Real.sqrt (C * T * s / 2) := by
    exact mul_le_mul (Real.sqrt_le_sqrt hgb') (Real.sqrt_le_sqrt hdb')
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hclosed : |∫ x, cellBracketError (F x) (R x) ∂μ| ≤
      C * T * s ^ (1 - δ / 2) / Real.sqrt 2 := by
    calc
      _ ≤ Real.sqrt (s * ∫ x, cellBracketG s (F x) (R x) ∂μ) *
          Real.sqrt ((∫ x, cellBracketD (F x) (R x) ∂μ) / 2) := hmain
      _ ≤ Real.sqrt (s * (C * T * s ^ (-δ))) * Real.sqrt (C * T * s / 2) :=
        hfactor
      _ = C * T * s ^ (1 - δ / 2) / Real.sqrt 2 :=
        sqrt_scale_budget_mul_sqrt_energy_budget_div_two hs hC hT
  have hdiv := (div_le_div_iff_of_pos_right (pow_pos ha 2)).2 hclosed
  calc
    |∫ x, cellBracketError (F x) (R x) ∂μ| / a ^ 2 ≤
        (C * T * s ^ (1 - δ / 2) / Real.sqrt 2) / a ^ 2 := hdiv
    _ = C * T * s ^ (1 - δ / 2) / (Real.sqrt 2 * a ^ 2) := by ring



/-- The normalized bound instantiated with the literal tiled finite-cell
minimizing gradient and stream residual. The path index `ξ` selects the actual
augmented environment and grid offset. No scalar-cell, isotropy, independence,
or stationary-expectation hypothesis is introduced. -/
theorem abs_integral_tiledLocalCellBracketError_div_sq_le_normalized
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (ξ : Ω → Environment × GridOffset U) {s C T δ a : ℝ}
    (hs : 0 < s) (hC : 0 ≤ C) (hT : 0 ≤ T) (ha : 0 < a)
    (hg : Integrable (fun x => cellBracketG s
      (localGradient U ν hν (fieldCellFaceData G U (ξ x) 0) P)
      (localResidual U ν hν (fieldCellFaceData G U (ξ x) 0) P)) μ)
    (hd : Integrable (fun x => cellBracketD
      (localGradient U ν hν (fieldCellFaceData G U (ξ x) 0) P)
      (localResidual U ν hν (fieldCellFaceData G U (ξ x) 0) P)) μ)
    (hgb : (∫ x, cellBracketG s
      (localGradient U ν hν (fieldCellFaceData G U (ξ x) 0) P)
      (localResidual U ν hν (fieldCellFaceData G U (ξ x) 0) P) ∂μ) ≤
        C * T * s ^ (-δ))
    (hdb : (∫ x, cellBracketD
      (localGradient U ν hν (fieldCellFaceData G U (ξ x) 0) P)
      (localResidual U ν hν (fieldCellFaceData G U (ξ x) 0) P) ∂μ) ≤
        C * T * s) :
    |∫ x, cellBracketError
      (localGradient U ν hν (fieldCellFaceData G U (ξ x) 0) P)
      (localResidual U ν hν (fieldCellFaceData G U (ξ x) 0) P) ∂μ| / a ^ 2 ≤
      C * T * s ^ (1 - δ / 2) / (Real.sqrt 2 * a ^ 2) := by
  exact abs_integral_cellBracketError_div_sq_le_normalized hs hC hT ha hg hd hgb hdb


end

end SquareIce.InfiniteVolume.StationaryCellTrial
