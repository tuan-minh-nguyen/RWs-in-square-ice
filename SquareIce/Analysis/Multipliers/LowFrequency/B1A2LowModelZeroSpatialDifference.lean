import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowModelZeroUncutRiesz
import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowModelZeroCoreDifference

/-!
# Spatial differences of the uncut Riesz dyadic residual

This file bounds the literal phase-perturbed untruncated-Riesz third residual.
The support, the three derivatives on the local Riesz factor, and the cutoff
factor are exactly those of `b1A2UncutRieszXXXDyadicResidual`.  No cutoff
correction is included or claimed.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

/-- The exact symbol whose `n'`-Fourier coefficient is the difference of the
`n`- and `n'`-coefficients of the uncut Riesz residual. -/
def b1A2UncutRieszXXXPhasePerturbation (n n' : TwoIndex)
    (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (periodicPhasePair (n - n') x y - 1) *
    b1A2UncutRieszXXXDyadicResidual μ j x y

lemma continuous_b1A2UncutRieszXXXPhasePerturbation {μ : ℝ} (hμ : 0 < μ)
    (j : ℕ) (n n' : TwoIndex) :
    Continuous (Function.uncurry
      (b1A2UncutRieszXXXPhasePerturbation n n' μ j)) :=
  ((continuous_periodicPhasePair (n - n')).sub continuous_const).mul
    (contDiff_b1A2UncutRieszXXXDyadicResidual hμ j).continuous

lemma periodic_x_b1A2UncutRieszXXXPhasePerturbation {μ : ℝ} (hμ : 0 < μ)
    (j : ℕ) (n n' : TwoIndex) (y : ℝ) :
    Function.Periodic
      (fun x => b1A2UncutRieszXXXPhasePerturbation n n' μ j x y) 1 := by
  intro x
  unfold b1A2UncutRieszXXXPhasePerturbation
  dsimp only
  rw [show periodicPhasePair (n - n') (x + 1) y =
      periodicPhasePair (n - n') x y from periodic_phasePair_x (n - n') y x,
    show b1A2UncutRieszXXXDyadicResidual μ j (x + 1) y =
      b1A2UncutRieszXXXDyadicResidual μ j x y from
      (smoothPeriodicLow_b1A2UncutRieszXXXDyadicResidual_periodic hμ j).1 y x]

lemma periodic_y_b1A2UncutRieszXXXPhasePerturbation {μ : ℝ} (hμ : 0 < μ)
    (j : ℕ) (n n' : TwoIndex) (x : ℝ) :
    Function.Periodic
      (b1A2UncutRieszXXXPhasePerturbation n n' μ j x) 1 := by
  intro y
  unfold b1A2UncutRieszXXXPhasePerturbation
  rw [show periodicPhasePair (n - n') x (y + 1) =
      periodicPhasePair (n - n') x y from periodic_phasePair_y (n - n') x y,
    show b1A2UncutRieszXXXDyadicResidual μ j x (y + 1) =
      b1A2UncutRieszXXXDyadicResidual μ j x y from
      (smoothPeriodicLow_b1A2UncutRieszXXXDyadicResidual_periodic hμ j).2 x y]

/-- Mass- and shell-uniform period `L1` control of the uncut third-residual
phase difference.  The cubic annular amplitude, linear phase cost and square
support contribute respectively `2^(3j)`, `2^(-j)` and `2^(-2j)`. -/
theorem periodicL1Norm_b1A2UncutRieszXXXPhasePerturbation_le
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n n' : TwoIndex) :
    periodicL1Norm (b1A2UncutRieszXXXPhasePerturbation n n' μ j) ≤
      53248 * Real.pi ^ 4 * (2 * Real.pi) ^ 3 * dist n n' := by
  let r : ℝ := b1A2LowCoreAreaRadius j
  let b : ℝ := b1A2UncutRieszSingularRadius j
  let C : ℝ := (4 * Real.pi * r * dist n n') *
    (52 * (2 * Real.pi) ^ 3 / b ^ 3)
  have hr : 0 ≤ r := (b1A2LowCoreAreaRadius_pos j).le
  have hb : 0 < b := b1A2UncutRieszSingularRadius_pos j
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := b1A2UncutRieszXXXPhasePerturbation n n' μ j)
    (periodic_x_b1A2UncutRieszXXXPhasePerturbation hμ j n n')
    (periodic_y_b1A2UncutRieszXXXPhasePerturbation hμ j n n')
    hr (b1A2LowCoreAreaRadius_le_half j)
    (by
      intro x y hx hxc
      unfold b1A2UncutRieszXXXPhasePerturbation
      rw [b1A2UncutRieszXXXDyadicResidual_eq_zero_of_radius_le_x hx hxc,
        mul_zero])
    (by
      intro x y hy hyc
      unfold b1A2UncutRieszXXXPhasePerturbation
      rw [b1A2UncutRieszXXXDyadicResidual_eq_zero_of_radius_le_y hy hyc,
        mul_zero])
    (C := C)
    (by
      intro x y hx hy
      have hp := norm_periodicPhasePair_sub_one_le n n' hr hx hy
      have hres := norm_b1A2UncutRieszXXXDyadicResidual_le hμ j hx hy
      change ‖(periodicPhasePair (n - n') x y - 1) *
        b1A2UncutRieszXXXDyadicResidual μ j x y‖ ≤ C
      rw [norm_mul]
      apply mul_le_mul hp hres (norm_nonneg _)
      exact mul_nonneg (by positivity) (by positivity))
  calc
    periodicL1Norm (b1A2UncutRieszXXXPhasePerturbation n n' μ j) ≤
        4 * C * r ^ 2 := h
    _ = 53248 * Real.pi ^ 4 * (2 * Real.pi) ^ 3 * dist n n' := by
      dsimp [C, r, b, b1A2LowCoreAreaRadius, b1A2UncutRieszSingularRadius]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      ring

/-- Every pair of uncut third-residual Fourier coefficients has the stated
mass- and shell-independent difference bound.  There is no non-straddling
hypothesis on the two indices. -/
theorem norm_periodicKernel2_b1A2UncutRieszXXXDyadicResidual_sub_le
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n n' : TwoIndex) :
    ‖periodicKernel2 (b1A2UncutRieszXXXDyadicResidual μ j) n -
      periodicKernel2 (b1A2UncutRieszXXXDyadicResidual μ j) n'‖ ≤
        53248 * Real.pi ^ 4 * (2 * Real.pi) ^ 3 * dist n n' := by
  rw [← periodicKernel2_sub_eq_phasePerturbed_of_continuous
    (contDiff_b1A2UncutRieszXXXDyadicResidual hμ j).continuous n n']
  exact (norm_periodicKernel2_le_periodicL1Norm
    (continuous_b1A2UncutRieszXXXPhasePerturbation hμ j n n') n').trans
      (periodicL1Norm_b1A2UncutRieszXXXPhasePerturbation_le hμ j n n')

/-- Reciprocal difference in a normed field, with the exact product
normalization used below for third Fourier denominators. -/
lemma norm_inv_sub_le_of_norm_ge {a b : ℂ} {R d : ℝ}
    (hR : 0 < R) (hd : 0 ≤ d) (ha : R ≤ ‖a‖) (hb : R ≤ ‖b‖)
    (hdiff : ‖a - b‖ ≤ d) : ‖a⁻¹ - b⁻¹‖ ≤ d / R ^ 2 := by
  have ha0 : a ≠ 0 := by
    intro h
    subst a
    simp only [norm_zero] at ha
    linarith
  have hb0 : b ≠ 0 := by
    intro h
    subst b
    simp only [norm_zero] at hb
    linarith
  have ha_pos : 0 < ‖a‖ := hR.trans_le ha
  have hb_pos : 0 < ‖b‖ := hR.trans_le hb
  have hprod : R * R ≤ ‖a‖ * ‖b‖ :=
    mul_le_mul ha hb hR.le (norm_nonneg _)
  have hdiff' : ‖b - a‖ ≤ d := by
    rw [← norm_sub_rev a b]
    exact hdiff
  rw [inv_sub_inv ha0 hb0, norm_div, norm_mul]
  simpa only [pow_two] using
    (div_le_div₀ hd hdiff' (mul_pos hR hR) hprod)

/-- The quadratic factor in the reciprocal-cube telescoping identity. -/
lemma norm_inv_sq_add_inv_mul_inv_add_inv_sq_le {a b : ℂ} {R : ℝ}
    (hR : 0 < R) (ha : R ≤ ‖a‖) (hb : R ≤ ‖b‖) :
    ‖a⁻¹ ^ 2 + a⁻¹ * b⁻¹ + b⁻¹ ^ 2‖ ≤ 3 / R ^ 2 := by
  have haI : ‖a⁻¹‖ ≤ R⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hR ha
  have hbI : ‖b⁻¹‖ ≤ R⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hR hb
  have ha2 : ‖a⁻¹ ^ 2‖ ≤ (1 / R) ^ 2 := by
    rw [norm_pow]
    simpa only [one_div] using pow_le_pow_left₀ (norm_nonneg _) haI 2
  have hb2 : ‖b⁻¹ ^ 2‖ ≤ (1 / R) ^ 2 := by
    rw [norm_pow]
    simpa only [one_div] using pow_le_pow_left₀ (norm_nonneg _) hbI 2
  have hab : ‖a⁻¹ * b⁻¹‖ ≤ (1 / R) ^ 2 := by
    rw [norm_mul]
    calc
      ‖a⁻¹‖ * ‖b⁻¹‖ ≤ R⁻¹ * R⁻¹ :=
        mul_le_mul haI hbI (norm_nonneg _) (by positivity)
      _ = (1 / R) ^ 2 := by ring
  calc
    ‖a⁻¹ ^ 2 + a⁻¹ * b⁻¹ + b⁻¹ ^ 2‖ ≤
        ‖a⁻¹ ^ 2‖ + ‖a⁻¹ * b⁻¹‖ + ‖b⁻¹ ^ 2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ (1 / R) ^ 2 + (1 / R) ^ 2 + (1 / R) ^ 2 := by
      exact add_le_add (add_le_add ha2 hab) hb2
    _ = 3 / R ^ 2 := by
      field_simp [hR.ne']
      ring

/-- Reciprocal cubes have a quartic-denominator difference bound. -/
lemma norm_inv_pow_three_sub_le_of_norm_ge {a b : ℂ} {R d : ℝ}
    (hR : 0 < R) (hd : 0 ≤ d) (ha : R ≤ ‖a‖) (hb : R ≤ ‖b‖)
    (hdiff : ‖a - b‖ ≤ d) :
    ‖a⁻¹ ^ 3 - b⁻¹ ^ 3‖ ≤ 3 * d / R ^ 4 := by
  have hfactor : a⁻¹ ^ 3 - b⁻¹ ^ 3 =
      (a⁻¹ - b⁻¹) * (a⁻¹ ^ 2 + a⁻¹ * b⁻¹ + b⁻¹ ^ 2) := by ring
  rw [hfactor, norm_mul]
  calc
    ‖a⁻¹ - b⁻¹‖ * ‖a⁻¹ ^ 2 + a⁻¹ * b⁻¹ + b⁻¹ ^ 2‖ ≤
        (d / R ^ 2) * (3 / R ^ 2) :=
      mul_le_mul (norm_inv_sub_le_of_norm_ge hR hd ha hb hdiff)
        (norm_inv_sq_add_inv_mul_inv_add_inv_sq_le hR ha hb)
        (norm_nonneg _) (by positivity)
    _ = 3 * d / R ^ 4 := by
      field_simp [hR.ne']

/-- Continuity of the exact remaining cutoff correction, obtained by
subtracting the uncut summand from the full third residual. -/
lemma continuous_b1A2CutoffCorrectionXXXDyadicResidual {μ : ℝ} (hμ : 0 < μ)
    (j : ℕ) :
    Continuous (Function.uncurry (b1A2CutoffCorrectionXXXDyadicResidual μ j)) := by
  have hfull : ContDiff ℝ ∞ (Function.uncurry
      (partialX (partialX (partialX (b1A2LowModelZeroDyadicShell μ j))))) :=
    contDiff_partialX (contDiff_partialX (contDiff_partialX
      (smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j).smooth))
  have heq := b1A2LowModelZeroDyadicShell_third_outer_eq_uncut_add_correction hμ j
  have hcorr : b1A2CutoffCorrectionXXXDyadicResidual μ j = fun x y =>
      partialX (partialX (partialX (b1A2LowModelZeroDyadicShell μ j))) x y -
        b1A2UncutRieszXXXDyadicResidual μ j x y := by
    funext x y
    rw [heq]
    ring
  rw [hcorr]
  exact hfull.continuous.sub (contDiff_b1A2UncutRieszXXXDyadicResidual hμ j).continuous

/-- The numerical uncut third-residual contribution at an outer Fourier
index.  This is one summand of the full shell after integration by parts. -/
def b1A2UncutRieszXXXDyadicContribution (μ : ℝ) (j : ℕ) (n : TwoIndex) : ℂ :=
  periodicKernel2 (b1A2UncutRieszXXXDyadicResidual μ j) n /
    (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3

/-- The original shell coefficient is exactly the numerical uncut
contribution defined here plus the untouched cutoff-correction channel. -/
theorem periodicKernel2_b1A2LowModelZeroDyadicShell_eq_contribution_add_correction
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n : TwoIndex) (hn : n 0 ≠ 0) :
    periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n =
      b1A2UncutRieszXXXDyadicContribution μ j n +
        periodicKernel2 (b1A2CutoffCorrectionXXXDyadicResidual μ j) n /
          (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3 := by
  rw [periodicKernel2_b1A2LowModelZeroDyadicShell_third_outer hμ j n hn,
    b1A2LowModelZeroDyadicShell_third_outer_eq_uncut_add_correction hμ j,
    SecondFamilyUniformHeatKernel.periodicKernel2_add_of_continuous
      (contDiff_b1A2UncutRieszXXXDyadicResidual hμ j).continuous
      (continuous_b1A2CutoffCorrectionXXXDyadicResidual hμ j)]
  unfold b1A2UncutRieszXXXDyadicContribution
  ring

/-- **Full normalized spatial difference of the uncut contribution.**  Both
the phase-difference numerator and the reciprocal-cube denominator change are
bounded.  The second term deliberately retains its `2^j / R^4` scale. -/
theorem norm_b1A2UncutRieszXXXDyadicContribution_sub_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n n' : TwoIndex)
    (hn : n 0 ≠ 0) (hn' : n' 0 ≠ 0)
    (hscale : R ≤ |(n 0 : ℝ)|) (hscale' : R ≤ |(n' 0 : ℝ)|) :
    ‖b1A2UncutRieszXXXDyadicContribution μ j n -
      b1A2UncutRieszXXXDyadicContribution μ j n'‖ ≤
        53248 * Real.pi ^ 4 * dist n n' / R ^ 3 +
          79872 * Real.pi ^ 3 * (2 : ℝ) ^ j * dist n n' / R ^ 4 := by
  let P : TwoIndex → ℂ := fun k =>
    periodicKernel2 (b1A2UncutRieszXXXDyadicResidual μ j) k
  let D : TwoIndex → ℂ := fun k =>
    2 * (Real.pi : ℂ) * Complex.I * (k 0 : ℂ)
  have hDn : D n ≠ 0 := by
    dsimp [D]
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, false_or]
    exact hn
  have hDn' : D n' ≠ 0 := by
    dsimp [D]
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, false_or]
    exact hn'
  have hdecomp :
      P n / D n ^ 3 - P n' / D n' ^ 3 =
        (P n - P n') / D n ^ 3 +
          P n' * ((D n)⁻¹ ^ 3 - (D n')⁻¹ ^ 3) := by
    rw [inv_pow, inv_pow]
    field_simp [hDn, hDn']
    ring
  have hDsub : D n - D n' =
      2 * (Real.pi : ℂ) * Complex.I * (((n - n') 0 : ℤ) : ℂ) := by
    dsimp [D]
    push_cast
    ring
  have hdiffD : ‖D n - D n'‖ ≤ 2 * Real.pi * dist n n' := by
    rw [hDsub, norm_fourier_denominator]
    have hd : |(((n - n') 0 : ℤ) : ℝ)| ≤ dist n n' := by
      calc
        |(((n - n') 0 : ℤ) : ℝ)| = |(n 0 : ℝ) - (n' 0 : ℝ)| := by
          simp only [Pi.sub_apply, Int.cast_sub]
        _ = dist (n 0) (n' 0) := (Int.dist_eq _ _).symm
        _ ≤ dist n n' := dist_le_pi_dist n n' 0
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hscaleD : 2 * Real.pi * R ≤ ‖D n‖ := by
    rw [show ‖D n‖ = 2 * Real.pi * |(n 0 : ℝ)| from norm_fourier_denominator (n 0)]
    exact mul_le_mul_of_nonneg_left hscale (by positivity)
  have hscaleD' : 2 * Real.pi * R ≤ ‖D n'‖ := by
    rw [show ‖D n'‖ = 2 * Real.pi * |(n' 0 : ℝ)| from norm_fourier_denominator (n' 0)]
    exact mul_le_mul_of_nonneg_left hscale' (by positivity)
  have hinv := norm_inv_pow_three_sub_le_of_norm_ge
    (a := D n) (b := D n') (R := 2 * Real.pi * R)
    (d := 2 * Real.pi * dist n n') (by positivity) (by positivity)
    hscaleD hscaleD' hdiffD
  have hnum := norm_periodicKernel2_b1A2UncutRieszXXXDyadicResidual_sub_le
    hμ j n n'
  have hP := norm_periodicKernel2_b1A2UncutRieszXXXDyadicResidual_le hμ j n'
  change ‖P n / D n ^ 3 - P n' / D n' ^ 3‖ ≤ _
  rw [hdecomp]
  calc
    ‖(P n - P n') / D n ^ 3 + P n' * ((D n)⁻¹ ^ 3 - (D n')⁻¹ ^ 3)‖ ≤
        ‖(P n - P n') / D n ^ 3‖ + ‖P n' * ((D n)⁻¹ ^ 3 - (D n')⁻¹ ^ 3)‖ :=
      norm_add_le _ _
    _ = ‖P n - P n'‖ / (2 * Real.pi * |(n 0 : ℝ)|) ^ 3 +
        ‖P n'‖ * ‖(D n)⁻¹ ^ 3 - (D n')⁻¹ ^ 3‖ := by
      rw [norm_div, norm_mul, norm_pow, norm_fourier_denominator]
    _ ≤ (53248 * Real.pi ^ 4 * (2 * Real.pi) ^ 3 * dist n n') /
          (2 * Real.pi * R) ^ 3 +
        (26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j) *
          (3 * (2 * Real.pi * dist n n') / (2 * Real.pi * R) ^ 4) := by
      apply add_le_add
      · exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
      · exact mul_le_mul hP hinv (norm_nonneg _) (by positivity)
    _ = 53248 * Real.pi ^ 4 * dist n n' / R ^ 3 +
          79872 * Real.pi ^ 3 * (2 : ℝ) ^ j * dist n n' / R ^ 4 := by
      field_simp [Real.pi_ne_zero, hR.ne']
      ring

/-- The first `N` numerical uncut contributions. -/
def b1A2UncutRieszXXXDyadicBlockContribution (μ : ℝ) (N : ℕ) (n : TwoIndex) : ℂ :=
  ∑ j ∈ Finset.range N, b1A2UncutRieszXXXDyadicContribution μ j n

/-- Exact summation of the uncut spatial-difference bounds.  The first term is
linear in `N`; this file does not assert it away. -/
theorem norm_b1A2UncutRieszXXXDyadicBlockContribution_sub_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (N : ℕ) (n n' : TwoIndex)
    (hn : n 0 ≠ 0) (hn' : n' 0 ≠ 0)
    (hscale : R ≤ |(n 0 : ℝ)|) (hscale' : R ≤ |(n' 0 : ℝ)|) :
    ‖b1A2UncutRieszXXXDyadicBlockContribution μ N n -
      b1A2UncutRieszXXXDyadicBlockContribution μ N n'‖ ≤
        N * (53248 * Real.pi ^ 4 * dist n n' / R ^ 3) +
          79872 * Real.pi ^ 3 * ((2 : ℝ) ^ N - 1) * dist n n' / R ^ 4 := by
  let A : ℝ := 53248 * Real.pi ^ 4 * dist n n' / R ^ 3
  let B : ℝ := 79872 * Real.pi ^ 3 * dist n n' / R ^ 4
  have hsingle (j : ℕ) :=
    norm_b1A2UncutRieszXXXDyadicContribution_sub_le
      hμ hR j n n' hn hn' hscale hscale'
  have hsecond :
      (∑ j ∈ Finset.range N, B * (2 : ℝ) ^ j) = B * ((2 : ℝ) ^ N - 1) := by
    calc
      (∑ j ∈ Finset.range N, B * (2 : ℝ) ^ j) =
          B * ∑ j ∈ Finset.range N, (2 : ℝ) ^ j := by rw [Finset.mul_sum]
      _ = B * ((2 : ℝ) ^ N - 1) := by rw [sum_two_pow_range_sub_one]
  change ‖(∑ j ∈ Finset.range N, b1A2UncutRieszXXXDyadicContribution μ j n) -
    ∑ j ∈ Finset.range N, b1A2UncutRieszXXXDyadicContribution μ j n'‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ j ∈ Finset.range N,
        (b1A2UncutRieszXXXDyadicContribution μ j n -
          b1A2UncutRieszXXXDyadicContribution μ j n')‖ ≤
        ∑ j ∈ Finset.range N, ‖b1A2UncutRieszXXXDyadicContribution μ j n -
          b1A2UncutRieszXXXDyadicContribution μ j n'‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range N, (A + B * (2 : ℝ) ^ j) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (hsingle j).trans_eq (by dsimp [A, B]; ring)
    _ = N * A + B * ((2 : ℝ) ^ N - 1) := by
      rw [Finset.sum_add_distrib, hsecond]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = N * (53248 * Real.pi ^ 4 * dist n n' / R ^ 3) +
          79872 * Real.pi ^ 3 * ((2 : ℝ) ^ N - 1) * dist n n' / R ^ 4 := by
      dsimp [A, B]
      ring

end
end SquareIce.MassiveMultiplier
