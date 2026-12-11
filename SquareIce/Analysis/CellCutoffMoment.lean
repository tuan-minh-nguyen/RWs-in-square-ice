import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Second moment of the normalized matrix difference at a new cutoff -/

open MeasureTheory
open scoped ENNReal NNReal

namespace SquareIce.FiniteCell.ShortInterval

private theorem lpNorm_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    lpNorm (f * g) r μ ≤ lpNorm f p μ * lpNorm g q μ := by
  have hfg : AEStronglyMeasurable (f * g) μ := hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hprod := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r)
    (φ := f) (f := g) hg.aestronglyMeasurable hf.aestronglyMeasurable
  change eLpNorm (f * g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ at hprod
  calc
    _ = (eLpNorm (f * g) r μ).toReal := (toReal_eLpNorm hfg).symm
    _ ≤ (eLpNorm f p μ * eLpNorm g q μ).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hprod
    _ = _ := by rw [ENNReal.toReal_mul, toReal_eLpNorm hf.aestronglyMeasurable,
      toReal_eLpNorm hg.aestronglyMeasurable]

private theorem holderSame {p q : ℝ≥0} (hp : 0 < p) (h : q = p / 2) :
    ENNReal.HolderTriple (p : ℝ≥0∞) (p : ℝ≥0∞) (q : ℝ≥0∞) := by
  subst q
  constructor
  have hp' : p ≠ 0 := hp.ne'
  rw [← ENNReal.coe_inv hp', ← ENNReal.coe_add,
    ← ENNReal.coe_inv (div_ne_zero hp' (by norm_num))]
  congr 1
  rw [← two_mul, inv_div, div_eq_mul_inv]

private theorem lpNorm_mul_self_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Ω → ℝ} (hH : MemLp H 8 μ)
    [ENNReal.HolderTriple 8 8 4] :
    lpNorm (H * H) 4 μ ≤ lpNorm H 8 μ ^ 2 := by
  simpa only [pow_two] using lpNorm_mul_le hH hH (r := 4)

/-- The matrix bound after the change of cutoff, integrated over the law.
Here `E` is the normalized matrix difference, `D` bounds the difference of
the old cell average from its mean, `H` bounds the shear constants, `T` is
the trace of the old average, and `R` is the oscillation error. -/
theorem lpNorm_changedCutoff_le
    {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (E : Ω → V) (D H T R : Ω → ℝ) {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d)
    (hD : MemLp D 4 μ) (hH : MemLp H 8 μ) (hT : MemLp T 4 μ) (hR : MemLp R 2 μ)
    (hpoint : ∀ ω, ‖E ω‖ ≤ D ω + d / 2 +
      24 * (H ω / s + H ω ^ 2 / s ^ 2) * T ω + R ω) :
    lpNorm E 2 μ ≤ lpNorm D 4 μ + d / 2 +
      24 * (lpNorm H 4 μ / s + lpNorm H 8 μ ^ 2 / s ^ 2) * lpNorm T 4 μ +
      lpNorm R 2 μ := by
  let _ : ENNReal.HolderTriple 8 8 4 := holderSame (p := 8) (q := 4) (by norm_num) (by norm_num)
  let _ : ENNReal.HolderTriple 4 4 2 := holderSame (p := 4) (q := 2) (by norm_num) (by norm_num)
  let F : Ω → ℝ := s⁻¹ • H
  let G : Ω → ℝ := (s ^ 2)⁻¹ • (H * H)
  let W : Ω → ℝ := (24 : ℝ) • ((F + G) * T)
  let J : Ω → ℝ := fun _ => d / 2
  have hH₄ : MemLp H 4 μ := hH.mono_exponent (by norm_num)
  have hF : MemLp F 4 μ := hH₄.const_smul _
  have hG : MemLp G 4 μ := (hH.smul hH : MemLp (H * H) 4 μ).const_smul _
  have hW : MemLp W 2 μ := (hT.smul (hF.add hG) : MemLp ((F + G) * T) 2 μ).const_smul _
  have hD₂ : MemLp D 2 μ := hD.mono_exponent (by norm_num)
  have hJ : MemLp J 2 μ := memLp_const _
  have hm : MemLp (D + J + W + R) 2 μ := ((hD₂.add hJ).add hW).add hR
  have hDW : lpNorm D 2 μ ≤ lpNorm D 4 μ := by
    rw [← toReal_eLpNorm hD₂.aestronglyMeasurable, ← toReal_eLpNorm hD.aestronglyMeasurable]
    exact ENNReal.toReal_mono hD.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hD.aestronglyMeasurable)
  have hJnorm : lpNorm J 2 μ = d / 2 := by
    simp [J, Real.norm_eq_abs, abs_of_nonneg hd]
  have hFnorm : lpNorm F 4 μ = lpNorm H 4 μ / s := by
    unfold F
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le),
      div_eq_mul_inv, mul_comm]
  have hGnorm : lpNorm G 4 μ ≤ lpNorm H 8 μ ^ 2 / s ^ 2 := by
    unfold G
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s)),
      div_eq_mul_inv, mul_comm ((s ^ 2)⁻¹)]
    exact mul_le_mul_of_nonneg_right (lpNorm_mul_self_four hH) (by positivity)
  have hWnorm : lpNorm W 2 μ ≤
      24 * (lpNorm H 4 μ / s + lpNorm H 8 μ ^ 2 / s ^ 2) * lpNorm T 4 μ := by
    have hsum := (lpNorm_add_le hF (g := G) (by norm_num)).trans
      (add_le_add hFnorm.le hGnorm)
    unfold W
    rw [lpNorm_const_smul, coe_nnnorm, show ‖(24 : ℝ)‖ = 24 by norm_num, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((lpNorm_mul_le (hF.add hG) hT).trans
      (mul_le_mul_of_nonneg_right hsum lpNorm_nonneg)) (by norm_num)
  calc
    _ ≤ lpNorm (D + J + W + R) 2 μ := by
      apply lpNorm_mono_real hm
      intro ω
      have he : (D + J + W + R) ω =
          D ω + d / 2 + 24 * (H ω / s + H ω ^ 2 / s ^ 2) * T ω + R ω := by
        simp only [F, G, W, J, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
        ring
      exact (hpoint ω).trans_eq he.symm
    _ ≤ lpNorm (D + J + W) 2 μ + lpNorm R 2 μ := lpNorm_add_le ((hD₂.add hJ).add hW) (by norm_num)
    _ ≤ lpNorm (D + J) 2 μ + lpNorm W 2 μ + lpNorm R 2 μ :=
      add_le_add (lpNorm_add_le (hD₂.add hJ) (by norm_num)) (le_refl _)
    _ ≤ (lpNorm D 2 μ + lpNorm J 2 μ) + lpNorm W 2 μ + lpNorm R 2 μ :=
      add_le_add (add_le_add (lpNorm_add_le hD₂ (by norm_num)) (le_refl _)) (le_refl _)
    _ ≤ _ := by
      rw [hJnorm]
      exact add_le_add (add_le_add (add_le_add hDW (le_refl _)) hWnorm) (le_refl _)

/-- The short-interval matrix moment with the logarithmic shear error. -/
theorem lpNorm_changedCutoff_le_logarithmic
    {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (E : Ω → V) (D H T R : Ω → ℝ) {s d A B C D₀ : ℝ}
    (hs : Real.exp 1 ≤ s) (hd : 0 ≤ d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD₀ : 0 ≤ D₀)
    (hD : MemLp D 4 μ) (hH : MemLp H 8 μ) (hT : MemLp T 4 μ) (hR : MemLp R 2 μ)
    (hDnorm : lpNorm D 4 μ ≤ A / s) (hHnorm : lpNorm H 8 μ ≤ B * (Real.log s) ^ 2)
    (hTnorm : lpNorm T 4 μ ≤ C) (hRnorm : lpNorm R 2 μ ≤ D₀ / s)
    (hpoint : ∀ ω, ‖E ω‖ ≤ D ω + d / 2 +
      24 * (H ω / s + H ω ^ 2 / s ^ 2) * T ω + R ω) :
    lpNorm E 2 μ ≤ d / 2 + (A + D₀ + 24 * (B + 4 * B ^ 2) * C) *
      ((Real.log s) ^ 2 / s) := by
  have hs₀ : 0 < s := (Real.exp_pos 1).trans_le hs
  have hlog : 1 ≤ Real.log s := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hs
  have hlog₀ : 0 ≤ Real.log s := by linarith
  have hlog₁ : 1 ≤ (Real.log s) ^ 2 := by nlinarith
  have hlog₂ : (Real.log s) ^ 2 ≤ 4 * s := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hs₀)
    rw [Real.log_sqrt hs₀.le] at h
    have h' : Real.log s ≤ 2 * Real.sqrt s := by linarith only [h]
    have hp := pow_le_pow_left₀ hlog₀ h' 2
    rwa [mul_pow, Real.sq_sqrt hs₀.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hp
  have hH₄ : lpNorm H 4 μ ≤ lpNorm H 8 μ := by
    rw [← toReal_eLpNorm hH.aestronglyMeasurable, ← toReal_eLpNorm hH.aestronglyMeasurable]
    exact ENNReal.toReal_mono hH.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hH.aestronglyMeasurable)
  let t := (Real.log s) ^ 2 / s
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have ht₄ : t ≤ 4 := (div_le_iff₀ hs₀).2 hlog₂
  have ht₁ : s⁻¹ ≤ t := by
    dsimp only [t]
    rw [← one_div]
    exact div_le_div_of_nonneg_right hlog₁ hs₀.le
  have hlin : lpNorm H 4 μ / s ≤ B * t := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hH₄.trans hHnorm) hs₀.le
  have hquad : lpNorm H 8 μ ^ 2 / s ^ 2 ≤ 4 * B ^ 2 * t := by
    calc
      _ ≤ (B * (Real.log s) ^ 2) ^ 2 / s ^ 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ lpNorm_nonneg hHnorm 2) (sq_nonneg s)
      _ = B ^ 2 * (t * t) := by dsimp only [t]; ring
      _ ≤ B ^ 2 * (4 * t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht₄ ht) (sq_nonneg B)
      _ = _ := by ring
  have hShear :
      (lpNorm H 4 μ / s + lpNorm H 8 μ ^ 2 / s ^ 2) * lpNorm T 4 μ ≤
        (B + 4 * B ^ 2) * t * C := by
    have h := mul_le_mul (add_le_add hlin hquad) hTnorm lpNorm_nonneg (by positivity)
    exact h.trans_eq (by ring)
  have hD' : lpNorm D 4 μ ≤ A * t := hDnorm.trans (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ht₁ hA)
  have hR' : lpNorm R 2 μ ≤ D₀ * t := hRnorm.trans (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ht₁ hD₀)
  have hShear' : 24 * (lpNorm H 4 μ / s + lpNorm H 8 μ ^ 2 / s ^ 2) * lpNorm T 4 μ ≤
      24 * ((B + 4 * B ^ 2) * t * C) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hShear (by norm_num : (0 : ℝ) ≤ 24)
  calc
    _ ≤ _ := lpNorm_changedCutoff_le E D H T R hs₀ hd hD hH hT hR hpoint
    _ ≤ A * t + d / 2 + 24 * ((B + 4 * B ^ 2) * t * C) + D₀ * t :=
      add_le_add (add_le_add (add_le_add hD' (le_refl (d / 2))) hShear') hR'
    _ = _ := by ring

end SquareIce.FiniteCell.ShortInterval
