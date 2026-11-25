import SquareIce.Analysis.SingularMikhlin

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# An endpoint-flat single-band representative of the singular sawtooth

On the fundamental period we multiply the literal affine sawtooth by
`x³(1-x)³`. The value and first two derivatives vanish at both endpoints.
Consequently two integrations by parts give an explicit quadratic Fourier
bound and absolute summability for this band representative. The endpoint
flatness is the smoothing: this file does not assert differentiability of the
original periodic sawtooth at integers, nor a general Mikhlin theorem.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff
open Filter MeasureTheory Set
open Complex

namespace DiscreteMikhlin

noncomputable section

private def bandWindow (x : ℝ) : ℂ :=
  (x : ℂ) ^ 3 * (1 - (x : ℂ)) ^ 3

private def bandWindowD1 (x : ℝ) : ℂ :=
  3 * (x : ℂ) ^ 2 * (1 - (x : ℂ)) ^ 3 -
    3 * (x : ℂ) ^ 3 * (1 - (x : ℂ)) ^ 2

private def bandWindowD2 (x : ℝ) : ℂ :=
  6 * (x : ℂ) * (1 - (x : ℂ)) ^ 3 -
    18 * (x : ℂ) ^ 2 * (1 - (x : ℂ)) ^ 2 +
    6 * (x : ℂ) ^ 3 * (1 - (x : ℂ))

private lemma hasDerivAt_bandWindow (x : ℝ) :
    HasDerivAt bandWindow (bandWindowD1 x) x := by
  have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have h := (hx.pow 3).mul (((hasDerivAt_const x (1 : ℂ)).sub hx).pow 3)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [bandWindowD1, Pi.pow_apply, Pi.sub_apply, Nat.reduceSub, Nat.cast_ofNat,
      zero_sub]
    ring

private lemma hasDerivAt_bandWindowD1 (x : ℝ) :
    HasDerivAt bandWindowD1 (bandWindowD2 x) x := by
  have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have h1 := (((hasDerivAt_const x (3 : ℂ)).mul (hx.pow 2)).mul
    (((hasDerivAt_const x (1 : ℂ)).sub hx).pow 3))
  have h2 := (((hasDerivAt_const x (3 : ℂ)).mul (hx.pow 3)).mul
    (((hasDerivAt_const x (1 : ℂ)).sub hx).pow 2))
  convert h1.sub h2 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [bandWindowD2, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Nat.reduceSub,
      Nat.cast_ofNat, zero_mul, zero_add, zero_sub]
    ring

/-- The endpoint-flat window times the actual affine sawtooth representative. -/
def smoothSawtoothBand (x : ℝ) : ℂ :=
  bandWindow x * sawtoothBase x

/-- Its explicit first derivative. -/
def smoothSawtoothBandD1 (x : ℝ) : ℂ :=
  bandWindowD1 x * sawtoothBase x + bandWindow x * sawtoothSlope

/-- Its explicit second derivative; the second derivative of the affine factor is zero. -/
def smoothSawtoothBandD2 (x : ℝ) : ℂ :=
  bandWindowD2 x * sawtoothBase x + 2 * bandWindowD1 x * sawtoothSlope

/-- The exact first derivative on all of `ℝ`. -/
theorem hasDerivAt_smoothSawtoothBand (x : ℝ) :
    HasDerivAt smoothSawtoothBand (smoothSawtoothBandD1 x) x := by
  exact (hasDerivAt_bandWindow x).mul (hasDerivAt_sawtoothBase x)

/-- The exact second derivative witness on all of `ℝ`. -/
theorem hasDerivAt_smoothSawtoothBandD1 (x : ℝ) :
    HasDerivAt smoothSawtoothBandD1 (smoothSawtoothBandD2 x) x := by
  have h := ((hasDerivAt_bandWindowD1 x).mul (hasDerivAt_sawtoothBase x)).add
    ((hasDerivAt_bandWindow x).mul (hasDerivAt_sawtoothSlope x))
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [smoothSawtoothBandD2, mul_zero, add_zero]
    ring

/-- The second derivative is globally continuous. -/
theorem continuous_smoothSawtoothBandD2 : Continuous smoothSawtoothBandD2 := by
  have hw2 : Continuous bandWindowD2 := by
    unfold bandWindowD2
    fun_prop
  have hw1 : Continuous bandWindowD1 := by
    unfold bandWindowD1
    fun_prop
  exact (hw2.mul continuous_sawtoothBase).add
    ((continuous_const.mul hw1).mul continuous_const)

private lemma smoothSawtoothBand_endpoints :
    smoothSawtoothBand 1 = smoothSawtoothBand 0 ∧
      smoothSawtoothBandD1 1 = smoothSawtoothBandD1 0 := by
  simp [smoothSawtoothBand, smoothSawtoothBandD1, bandWindow, bandWindowD1]

private lemma fourierCoeffOn_eq_second_derivative_of_endpoints
    {m m₁ m₂ : ℝ → ℂ}
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) (hm : m 1 = m 0) (hm₁ : m₁ 1 = m₁ 0)
    {n : ℤ} (hn : n ≠ 0) :
    periodicKernel m n =
      fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) m₂ n /
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ 2 := by
  have hm₁cont : Continuous m₁ := continuous_iff_continuousAt.mpr fun x =>
    (hder₁ x).continuousAt
  have h₁ := fourierCoeffOn_of_hasDerivAt
    (show (0 : ℝ) < 1 by norm_num) hn
    (fun x _ => hder x) (hm₁cont.intervalIntegrable 0 1)
  have h₂ := fourierCoeffOn_of_hasDerivAt
    (show (0 : ℝ) < 1 by norm_num) hn
    (fun x _ => hder₁ x) (hm₂.intervalIntegrable 0 1)
  rw [hm] at h₁
  rw [hm₁] at h₂
  norm_num at h₁ h₂
  unfold periodicKernel
  rw [h₁, h₂]
  field_simp
  ring_nf
  rw [Complex.I_pow_four, one_mul]

private lemma norm_periodicKernel_le_of_endpoints
    {m m₁ m₂ : ℝ → ℂ}
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) (hm : m 1 = m 0) (hm₁ : m₁ 1 = m₁ 0)
    {n : ℤ} (hn : n ≠ 0) :
    ‖periodicKernel m n‖ ≤
      (∫ x in (0 : ℝ)..1, ‖m₂ x‖) / (2 * Real.pi * |(n : ℝ)|) ^ 2 := by
  rw [fourierCoeffOn_eq_second_derivative_of_endpoints hder hder₁ hm₂ hm hm₁ hn,
    norm_div, norm_pow]
  have hcoef : ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) m₂ n‖ ≤
      ∫ x in (0 : ℝ)..1, ‖m₂ x‖ := by
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul, smul_eq_mul]
    calc
      ‖∫ x in (0 : ℝ)..1,
          fourier (-n) (x : AddCircle (1 - 0 : ℝ)) * m₂ x‖ ≤
          ∫ x in (0 : ℝ)..1,
            ‖fourier (-n) (x : AddCircle (1 - 0 : ℝ)) * m₂ x‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ = ∫ x in (0 : ℝ)..1, ‖m₂ x‖ := by
        apply intervalIntegral.integral_congr
        intro x _
        change ‖fourier (-n) (x : AddCircle (1 - 0 : ℝ)) * m₂ x‖ = ‖m₂ x‖
        rw [norm_mul, show ‖fourier (-n) (x : AddCircle (1 - 0 : ℝ))‖ = 1 by
          exact Circle.norm_coe _, one_mul]
  have hden : ‖(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))‖ =
      2 * Real.pi * |(n : ℝ)| := by
    simp [abs_of_pos Real.pi_pos]
  rw [hden]
  exact div_le_div_of_nonneg_right hcoef (sq_nonneg _)

private lemma summable_periodicKernel_of_endpoints
    {m m₁ m₂ : ℝ → ℂ}
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) (hm : m 1 = m 0) (hm₁ : m₁ 1 = m₁ 0) :
    Summable (periodicKernel m) := by
  let D : ℝ := ∫ x in (0 : ℝ)..1, ‖m₂ x‖
  let g : ℤ → ℝ := fun n => (D / (2 * Real.pi) ^ 2) * (1 / (n : ℝ) ^ 2)
  have hg : Summable g :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left _
  apply Summable.of_norm_bounded_eventually hg
  filter_upwards [eventually_cofinite_ne 0] with n hn
  have h := norm_periodicKernel_le_of_endpoints hder hder₁ hm₂ hm hm₁ hn
  change ‖periodicKernel m n‖ ≤ g n
  rw [show g n = D / (2 * Real.pi * |(n : ℝ)|) ^ 2 by
    dsimp [g]
    rw [mul_pow, mul_pow, sq_abs]
    ring]
  exact h

private lemma norm_cast_le_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖(x : ℂ)‖ ≤ 1 ∧ ‖(1 : ℂ) - (x : ℂ)‖ ≤ 1 := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have h1x : |(1 - x : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx1)]
    linarith
  constructor
  · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] using hx1
  · convert h1x using 1
    · rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]

private lemma norm_bandWindowD1_le_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖bandWindowD1 x‖ ≤ 6 := by
  obtain ⟨hx', h1x'⟩ := norm_cast_le_one hx
  have hterm1 : ‖(3 : ℂ) * (x : ℂ) ^ 2 * (1 - (x : ℂ)) ^ 3‖ ≤ 3 := by
    calc
      _ = 3 * ‖(x : ℂ)‖ ^ 2 * ‖(1 : ℂ) - (x : ℂ)‖ ^ 3 := by
        simp [norm_pow]
      _ ≤ 3 * 1 ^ 2 * 1 ^ 3 := by gcongr
      _ = 3 := by norm_num
  have hterm2 : ‖(3 : ℂ) * (x : ℂ) ^ 3 * (1 - (x : ℂ)) ^ 2‖ ≤ 3 := by
    calc
      _ = 3 * ‖(x : ℂ)‖ ^ 3 * ‖(1 : ℂ) - (x : ℂ)‖ ^ 2 := by
        simp [norm_pow]
      _ ≤ 3 * 1 ^ 3 * 1 ^ 2 := by gcongr
      _ = 3 := by norm_num
  calc
    ‖bandWindowD1 x‖ ≤ ‖(3 : ℂ) * (x : ℂ) ^ 2 * (1 - (x : ℂ)) ^ 3‖ +
        ‖(3 : ℂ) * (x : ℂ) ^ 3 * (1 - (x : ℂ)) ^ 2‖ := norm_sub_le _ _
    _ ≤ 3 + 3 := add_le_add hterm1 hterm2
    _ = 6 := by norm_num

private lemma norm_bandWindowD2_le_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖bandWindowD2 x‖ ≤ 30 := by
  obtain ⟨hx', h1x'⟩ := norm_cast_le_one hx
  have h1 : ‖(6 : ℂ) * (x : ℂ) * (1 - (x : ℂ)) ^ 3‖ ≤ 6 := by
    calc
      _ = 6 * ‖(x : ℂ)‖ * ‖(1 : ℂ) - (x : ℂ)‖ ^ 3 := by
        simp [norm_pow]
      _ ≤ 6 * 1 * 1 ^ 3 := by gcongr
      _ = 6 := by norm_num
  have h2 : ‖(18 : ℂ) * (x : ℂ) ^ 2 * (1 - (x : ℂ)) ^ 2‖ ≤ 18 := by
    calc
      _ = 18 * ‖(x : ℂ)‖ ^ 2 * ‖(1 : ℂ) - (x : ℂ)‖ ^ 2 := by
        simp [norm_pow]
      _ ≤ 18 * 1 ^ 2 * 1 ^ 2 := by gcongr
      _ = 18 := by norm_num
  have h3 : ‖(6 : ℂ) * (x : ℂ) ^ 3 * (1 - (x : ℂ))‖ ≤ 6 := by
    calc
      _ = 6 * ‖(x : ℂ)‖ ^ 3 * ‖(1 : ℂ) - (x : ℂ)‖ := by
        simp [norm_pow]
      _ ≤ 6 * 1 ^ 3 * 1 := by gcongr
      _ = 6 := by norm_num
  calc
    ‖bandWindowD2 x‖ ≤ ‖(6 : ℂ) * (x : ℂ) * (1 - (x : ℂ)) ^ 3‖ +
        ‖(18 : ℂ) * (x : ℂ) ^ 2 * (1 - (x : ℂ)) ^ 2‖ +
        ‖(6 : ℂ) * (x : ℂ) ^ 3 * (1 - (x : ℂ))‖ := by
      unfold bandWindowD2
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (le_refl _))
    _ ≤ 6 + 18 + 6 := by gcongr
    _ = 30 := by norm_num

private lemma norm_sawtoothBase_le_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖sawtoothBase x‖ ≤ Real.pi := by
  have habs : |1 - 2 * x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  rw [sawtoothBase, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]
  exact (mul_le_mul_of_nonneg_left habs Real.pi_pos.le).trans_eq (mul_one _)

/-- The explicit second-derivative bound on the fundamental band. -/
theorem norm_smoothSawtoothBandD2_le {x : ℝ} (hx : x ∈ Set.uIcc (0 : ℝ) 1) :
    ‖smoothSawtoothBandD2 x‖ ≤ 54 * Real.pi := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have h2 := norm_bandWindowD2_le_of_mem hx
  have h1 := norm_bandWindowD1_le_of_mem hx
  have hb := norm_sawtoothBase_le_of_mem hx
  have hs : ‖sawtoothSlope‖ = 2 * Real.pi := by
    simp [sawtoothSlope, abs_of_pos Real.pi_pos]
  calc
    ‖smoothSawtoothBandD2 x‖ ≤ ‖bandWindowD2 x * sawtoothBase x‖ +
        ‖2 * bandWindowD1 x * sawtoothSlope‖ := by
      unfold smoothSawtoothBandD2
      exact norm_add_le _ _
    _ = ‖bandWindowD2 x‖ * ‖sawtoothBase x‖ +
        2 * ‖bandWindowD1 x‖ * ‖sawtoothSlope‖ := by
      simp
    _ ≤ 30 * Real.pi + 2 * 6 * (2 * Real.pi) := by
      rw [hs]
      gcongr
    _ = 54 * Real.pi := by ring

/-- Quadratic Fourier decay for the actual endpoint-flat band, with an explicit constant. -/
theorem norm_periodicKernel_smoothSawtoothBand_le {n : ℤ} (hn : n ≠ 0) :
    ‖periodicKernel smoothSawtoothBand n‖ ≤
      (54 * Real.pi) / (2 * Real.pi * |(n : ℝ)|) ^ 2 := by
  obtain ⟨hm, hm₁⟩ := smoothSawtoothBand_endpoints
  refine (norm_periodicKernel_le_of_endpoints hasDerivAt_smoothSawtoothBand
    hasDerivAt_smoothSawtoothBandD1 continuous_smoothSawtoothBandD2 hm hm₁ hn).trans ?_
  have hint : (∫ x in (0 : ℝ)..1, ‖smoothSawtoothBandD2 x‖) ≤ 54 * Real.pi := by
    have h := intervalIntegral.integral_mono_on
      (f := fun x => ‖smoothSawtoothBandD2 x‖) (g := fun _ => 54 * Real.pi)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (μ := volume) (by norm_num)
      (continuous_smoothSawtoothBandD2.norm.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) (fun x hx => by
        apply norm_smoothSawtoothBandD2_le
        simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx)
    simpa using h
  exact div_le_div_of_nonneg_right hint (sq_nonneg _)

/-- The single-band Fourier kernel is absolutely summable on `ℤ`. -/
theorem summable_periodicKernel_smoothSawtoothBand :
    Summable (periodicKernel smoothSawtoothBand) := by
  obtain ⟨hm, hm₁⟩ := smoothSawtoothBand_endpoints
  exact summable_periodicKernel_of_endpoints hasDerivAt_smoothSawtoothBand
    hasDerivAt_smoothSawtoothBandD1 continuous_smoothSawtoothBandD2 hm hm₁

/-- The band is not the zero or an artificially degenerate symbol. -/
theorem smoothSawtoothBand_one_quarter_ne_zero :
    smoothSawtoothBand (1 / 4 : ℝ) ≠ 0 := by
  simp [smoothSawtoothBand, bandWindow, sawtoothBase] ; norm_num

end

end DiscreteMikhlin
