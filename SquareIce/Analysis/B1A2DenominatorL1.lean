import SquareIce.Analysis.B1A2LowReduction
import SquareIce.Analysis.SecondOrderL1
import SquareIce.Analysis.B1A2HighSummability

/-!
# Quantitative strong-(1,1) bounds for the denominator remainder

The operator step is an unconditional discrete Young inequality.  The symbol
step keeps the literal quartic denominator remainder; no smooth surrogate is
introduced.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

/-- Discrete Young's inequality with the quantitative real `ℓ¹` bound.
The constant is `ENNReal.ofReal C`; no finite-support assumption is made. -/
theorem hasStrongType_one_one_kernelConvolution_of_tsum_norm_le
    {K : TwoIndex → ℂ} (hK : Summable K) {C : ℝ}
    (hC : (∑' n : TwoIndex, ‖K n‖) ≤ C) :
    HasStrongType (kernelConvolution K) 1 1 Measure.count Measure.count
      (ENNReal.ofReal C) := by
  intro f hf
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hKen : (∑' n : TwoIndex, ‖K n‖ₑ) = ENNReal.ofReal (∑' n, ‖K n‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg (K n)) hK.norm]
    apply tsum_congr
    intro n
    exact (ofReal_norm (K n)).symm
  have hCle : (∑' n : TwoIndex, ‖K n‖ₑ) ≤ ENNReal.ofReal C := by
    rw [hKen]
    exact ENNReal.ofReal_le_ofReal hC
  simp only [eLpNorm_one_eq_lintegral_enorm, MeasureTheory.lintegral_count]
  calc
    (∑' n : TwoIndex, ‖kernelConvolution K f n‖ₑ) ≤
        ∑' n : TwoIndex, ∑' m : TwoIndex, ‖K (n - m) * f m‖ₑ := by
      apply ENNReal.tsum_le_tsum
      intro n
      exact enorm_tsum_le_tsum_enorm
    _ = ∑' m : TwoIndex, ∑' n : TwoIndex, ‖K (n - m) * f m‖ₑ := ENNReal.tsum_comm
    _ = ∑' m : TwoIndex, (∑' k : TwoIndex, ‖K k‖ₑ) * ‖f m‖ₑ := by
      apply tsum_congr
      intro m
      calc
        (∑' n : TwoIndex, ‖K (n - m) * f m‖ₑ) =
            ∑' n : TwoIndex, ‖K (n - m)‖ₑ * ‖f m‖ₑ := by
          apply tsum_congr
          intro n
          exact enorm_mul _ _
        _ = (∑' n : TwoIndex, ‖K (n - m)‖ₑ) * ‖f m‖ₑ :=
          ENNReal.tsum_mul_right
        _ = (∑' k : TwoIndex, ‖K k‖ₑ) * ‖f m‖ₑ := by
          have hshift := (Equiv.subRight m).tsum_eq (fun k : TwoIndex => ‖K k‖ₑ)
          simp only [Equiv.subRight_apply] at hshift
          rw [hshift]
    _ = (∑' k : TwoIndex, ‖K k‖ₑ) * ∑' m : TwoIndex, ‖f m‖ₑ := by
      rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal C * ∑' m : TwoIndex, ‖f m‖ₑ :=
      by gcongr


/-- Double-angle formula for the literal local sine, in cutoff coordinates. -/
lemma b1A2LocalSine_sq_eq_cutoff (x : ℝ) :
    b1A2LocalSine x ^ 2 =
      4 * Real.sin (Real.pi * x) ^ 2 * (1 - Real.sin (Real.pi * x) ^ 2) := by
  have hs : b1A2LocalSine x =
      2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
    unfold b1A2LocalSine
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
  rw [hs]
  have hc := Real.cos_sq' (Real.pi * x)
  nlinarith

/-- The quartic error is exactly `4*sin(πx)^4`. -/
lemma b1A2LocalCosError_eq_cutoff (x : ℝ) :
    b1A2LocalCosError x = 4 * (Real.sin (Real.pi * x) ^ 2) ^ 2 := by
  unfold b1A2LocalCosError
  rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring,
    Real.sin_sq_eq_half_sub]
  ring

/-- On the tight low-cutoff support the local angular radius dominates the
cutoff radius. -/
lemma b1A2LowCutoffRho_le_localRadius {x y : ℝ}
    (hρ : b1A2LowCutoffRho x y < (3 / 16 : ℝ)) :
    b1A2LowCutoffRho x y ≤
      b1A2LocalSine x ^ 2 + b1A2LocalSine y ^ 2 := by
  have hx : Real.sin (Real.pi * x) ^ 2 ≤ b1A2LowCutoffRho x y := by
    unfold b1A2LowCutoffRho
    nlinarith [sq_nonneg (Real.sin (Real.pi * y))]
  have hy : Real.sin (Real.pi * y) ^ 2 ≤ b1A2LowCutoffRho x y := by
    unfold b1A2LowCutoffRho
    nlinarith [sq_nonneg (Real.sin (Real.pi * x))]
  have hx0 := sq_nonneg (Real.sin (Real.pi * x))
  have hy0 := sq_nonneg (Real.sin (Real.pi * y))
  have hx' : Real.sin (Real.pi * x) ^ 2 ≤
      4 * Real.sin (Real.pi * x) ^ 2 * (1 - Real.sin (Real.pi * x) ^ 2) := by
    have hfac : 0 ≤ 3 - 4 * Real.sin (Real.pi * x) ^ 2 := by
      unfold b1A2LowCutoffRho at hρ
      linarith
    nlinarith [mul_nonneg hx0 hfac]
  have hy' : Real.sin (Real.pi * y) ^ 2 ≤
      4 * Real.sin (Real.pi * y) ^ 2 * (1 - Real.sin (Real.pi * y) ^ 2) := by
    have hfac : 0 ≤ 3 - 4 * Real.sin (Real.pi * y) ^ 2 := by
      unfold b1A2LowCutoffRho at hρ
      linarith
    nlinarith [mul_nonneg hy0 hfac]
  rw [b1A2LocalSine_sq_eq_cutoff x, b1A2LocalSine_sq_eq_cutoff y]
  unfold b1A2LowCutoffRho
  linarith

/-- Mass-independent quartic/local-radius ratio on the tight cutoff support. -/
lemma b1A2LocalCosError_div_denominator_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2LowCutoffRho x y < (3 / 16 : ℝ)) :
    b1A2LocalCosError x / b1A2LocalDenominator μ x y ≤ (3 / 4 : ℝ) := by
  have hx : Real.sin (Real.pi * x) ^ 2 ≤ b1A2LowCutoffRho x y := by
    unfold b1A2LowCutoffRho
    nlinarith [sq_nonneg (Real.sin (Real.pi * y))]
  have hR0 : 0 ≤ b1A2LowCutoffRho x y := by
    unfold b1A2LowCutoffRho
    positivity
  have hRL := b1A2LowCutoffRho_le_localRadius hρ
  have hC : b1A2LocalSine x ^ 2 + b1A2LocalSine y ^ 2 ≤
      b1A2LocalDenominator μ x y := by
    unfold b1A2LocalDenominator
    linarith
  have hE : b1A2LocalCosError x ≤ 4 * b1A2LowCutoffRho x y ^ 2 := by
    rw [b1A2LocalCosError_eq_cutoff]
    have hs0 := sq_nonneg (Real.sin (Real.pi * x) ^ 2)
    have hs : (Real.sin (Real.pi * x) ^ 2) ^ 2 ≤
        b1A2LowCutoffRho x y ^ 2 := by nlinarith
    linarith
  have hCpos := b1A2LocalDenominator_pos hμ x y
  apply (div_le_iff₀ hCpos).2
  have hRC : b1A2LowCutoffRho x y ≤ b1A2LocalDenominator μ x y :=
    hRL.trans hC
  have hp : 4 * b1A2LowCutoffRho x y ^ 2 ≤
      4 * b1A2LowCutoffRho x y * b1A2LocalDenominator μ x y := by
    nlinarith [mul_le_mul_of_nonneg_left hRC hR0]
  have hq : 4 * b1A2LowCutoffRho x y * b1A2LocalDenominator μ x y ≤
      (3 / 4 : ℝ) * b1A2LocalDenominator μ x y := by
    have hfac : 4 * b1A2LowCutoffRho x y ≤ (3 / 4 : ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hfac hCpos.le]
  nlinarith


/-- The companion quartic bound for the `y` error, with the same denominator. -/
lemma b1A2LocalCosErrorY_div_denominator_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2LowCutoffRho x y < (3 / 16 : ℝ)) :
    b1A2LocalCosError y / b1A2LocalDenominator μ x y ≤ (3 / 4 : ℝ) := by
  have hρ' : b1A2LowCutoffRho y x < (3 / 16 : ℝ) := by
    simpa only [b1A2LowCutoffRho, add_comm] using hρ
  have hC : b1A2LocalDenominator μ y x = b1A2LocalDenominator μ x y := by
    unfold b1A2LocalDenominator
    ring
  have h := b1A2LocalCosError_div_denominator_le hμ hρ'
  rw [hC] at h
  exact h

/-- **Uniform bound for the exact denominator error.** The proof uses the
unmodified numerator, expanded as `μEx + Ex*v² - u²*Ey`; all three terms are
controlled on the tight low-cutoff support. -/
theorem abs_b1A2DiscreteRiesz_sub_local_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2LowCutoffRho x y < (3 / 16 : ℝ)) :
    |b1A2DiscreteRieszReal μ x y - b1A2LocalRieszReal μ x y| ≤ (9 / 4 : ℝ) := by
  have hCpos := b1A2LocalDenominator_pos hμ x y
  have hQpos := massiveDenominator_pos (x := 2 * Real.pi * x)
    (y := 2 * Real.pi * y) hμ
  have hEx : 0 ≤ b1A2LocalCosError x := by
    unfold b1A2LocalCosError
    positivity
  have hEy : 0 ≤ b1A2LocalCosError y := by
    unfold b1A2LocalCosError
    positivity
  have hu : 0 ≤ b1A2LocalSine x ^ 2 := sq_nonneg _
  have hv : 0 ≤ b1A2LocalSine y ^ 2 := sq_nonneg _
  have hCQ : b1A2LocalDenominator μ x y ≤
      massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) := by
    rw [massiveDenominator_eq_local_add_errors]
    linarith
  have hμC : μ ≤ b1A2LocalDenominator μ x y := by
    unfold b1A2LocalDenominator
    linarith
  have huC : b1A2LocalSine x ^ 2 ≤ b1A2LocalDenominator μ x y := by
    unfold b1A2LocalDenominator
    linarith
  have hvC : b1A2LocalSine y ^ 2 ≤ b1A2LocalDenominator μ x y := by
    unfold b1A2LocalDenominator
    linarith
  have hμQ : μ ≤ massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) :=
    hμC.trans hCQ
  have huQ : b1A2LocalSine x ^ 2 ≤
      massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) := huC.trans hCQ
  have hvQ : b1A2LocalSine y ^ 2 ≤
      massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) := hvC.trans hCQ
  have hform : b1A2DiscreteRieszReal μ x y - b1A2LocalRieszReal μ x y =
      (μ * b1A2LocalCosError x +
        b1A2LocalCosError x * b1A2LocalSine y ^ 2 -
        b1A2LocalSine x ^ 2 * b1A2LocalCosError y) /
        (b1A2LocalDenominator μ x y *
          massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y)) := by
    rw [b1A2DiscreteRiesz_sub_local hμ]
    congr 1
    unfold b1A2LocalDenominator
    ring
  rw [hform, abs_div, abs_of_pos (mul_pos hCpos hQpos)]
  have hN : |μ * b1A2LocalCosError x +
      b1A2LocalCosError x * b1A2LocalSine y ^ 2 -
      b1A2LocalSine x ^ 2 * b1A2LocalCosError y| ≤
      μ * b1A2LocalCosError x +
        b1A2LocalCosError x * b1A2LocalSine y ^ 2 +
        b1A2LocalSine x ^ 2 * b1A2LocalCosError y := by
    apply abs_le.mpr
    constructor <;>
      nlinarith [mul_nonneg hμ.le hEx, mul_nonneg hEx hv, mul_nonneg hu hEy]
  apply (div_le_div_of_nonneg_right hN (mul_pos hCpos hQpos).le).trans
  have hsplit :
      (μ * b1A2LocalCosError x +
        b1A2LocalCosError x * b1A2LocalSine y ^ 2 +
        b1A2LocalSine x ^ 2 * b1A2LocalCosError y) /
        (b1A2LocalDenominator μ x y *
          massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y)) =
      (μ / massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y)) *
          (b1A2LocalCosError x / b1A2LocalDenominator μ x y) +
        (b1A2LocalCosError x / b1A2LocalDenominator μ x y) *
          (b1A2LocalSine y ^ 2 /
            massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y)) +
        (b1A2LocalSine x ^ 2 /
            massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y)) *
          (b1A2LocalCosError y / b1A2LocalDenominator μ x y) := by
    field_simp [hCpos.ne', hQpos.ne']
  rw [hsplit]
  have hrμ : μ / massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) ≤ 1 :=
    (div_le_one hQpos).2 hμQ
  have hru : b1A2LocalSine x ^ 2 /
      massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) ≤ 1 :=
    (div_le_one hQpos).2 huQ
  have hrv : b1A2LocalSine y ^ 2 /
      massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) ≤ 1 :=
    (div_le_one hQpos).2 hvQ
  have hExC := b1A2LocalCosError_div_denominator_le hμ hρ
  have hEyC := b1A2LocalCosErrorY_div_denominator_le hμ hρ
  have h1 : (μ / massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y)) *
      (b1A2LocalCosError x / b1A2LocalDenominator μ x y) ≤ (3 / 4 : ℝ) := by
    calc
      _ ≤ 1 * (3 / 4 : ℝ) := mul_le_mul hrμ hExC (div_nonneg hEx hCpos.le) zero_le_one
      _ = 3 / 4 := by ring
  have h2 : (b1A2LocalCosError x / b1A2LocalDenominator μ x y) *
      (b1A2LocalSine y ^ 2 /
        massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y)) ≤ (3 / 4 : ℝ) := by
    calc
      _ ≤ (3 / 4 : ℝ) * 1 := mul_le_mul hExC hrv (div_nonneg hv hQpos.le) (by norm_num)
      _ = 3 / 4 := by ring
  have h3 : (b1A2LocalSine x ^ 2 /
        massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y)) *
      (b1A2LocalCosError y / b1A2LocalDenominator μ x y) ≤ (3 / 4 : ℝ) := by
    calc
      _ ≤ 1 * (3 / 4 : ℝ) := mul_le_mul hru hEyC (div_nonneg hEy hCpos.le) zero_le_one
      _ = 3 / 4 := by ring
  linarith

lemma norm_b1A2LowCutoff_le_one (x y : ℝ) : ‖b1A2LowCutoff x y‖ ≤ 1 := by
  rw [b1A2LowCutoff, Complex.norm_real, Real.norm_eq_abs]
  have hh0 := Real.smoothTransition.nonneg
    (8 * b1A2LowCutoffRho x y - (1 / 2 : ℝ))
  have hh1 := Real.smoothTransition.le_one
    (8 * b1A2LowCutoffRho x y - (1 / 2 : ℝ))
  have hl0 : 0 ≤ b1A2LowCutoffReal x y := by
    unfold b1A2LowCutoffReal b1A2LowHighCutoffReal
    linarith
  rw [abs_of_nonneg hl0]
  unfold b1A2LowCutoffReal b1A2LowHighCutoffReal
  linarith

lemma norm_b1A2LowPhase_le_two (x y : ℝ) : ‖b1A2LowPhase x y‖ ≤ 2 := by
  simpa only [b1A2LowPhase] using
    norm_firstFamilyB1A2Poly_le (2 * Real.pi * x) (2 * Real.pi * y)

/-- Global mass-uniform zeroth-order bound for the complete, unmodified low
 denominator remainder. -/
theorem norm_b1A2LowDenominatorRemainder_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LowDenominatorRemainder μ x y‖ ≤ (9 / 2 : ℝ) := by
  by_cases hc : b1A2LowCutoff x y = 0
  · simp [b1A2LowDenominatorRemainder, hc]; norm_num
  have hρ := rho_lt_of_b1A2LowCutoffReal_ne_zero (x := x) (y := y) (by
    intro hzero
    apply hc
    exact Complex.ofReal_eq_zero.mpr hzero)
  have hd := abs_b1A2DiscreteRiesz_sub_local_le hμ hρ
  calc
    ‖b1A2LowDenominatorRemainder μ x y‖ =
        ‖b1A2LowCutoff x y‖ * ‖b1A2LowPhase x y‖ *
          |b1A2DiscreteRieszReal μ x y - b1A2LocalRieszReal μ x y| := by
      simp only [b1A2LowDenominatorRemainder, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
    _ ≤ 1 * 2 * (9 / 4 : ℝ) := by
      apply mul_le_mul
      · exact mul_le_mul (norm_b1A2LowCutoff_le_one x y)
          (norm_b1A2LowPhase_le_two x y) (norm_nonneg _) zero_le_one
      · exact hd
      · exact abs_nonneg _
      · positivity
    _ = 9 / 2 := by norm_num




/-- Cosine numerator in the original tight-cutoff coordinates. -/
lemma two_sub_two_cos_eq_four_sin_sq (x : ℝ) :
    2 - 2 * Real.cos (2 * Real.pi * x) = 4 * Real.sin (Real.pi * x) ^ 2 := by
  rw [Real.sin_sq_eq_half_sub]
  have harg : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
  rw [harg]
  ring

/-- The massive denominator is exactly `μ + 4 * cutoffRho`. -/
lemma massiveDenominator_eq_mass_add_four_cutoffRho (μ x y : ℝ) :
    massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) =
      μ + 4 * b1A2LowCutoffRho x y := by
  unfold massiveDenominator massiveLambda b1A2LowCutoffRho
  have hx := two_sub_two_cos_eq_four_sin_sq x
  have hy := two_sub_two_cos_eq_four_sin_sq y
  linarith

/-- The local denominator is obtained from the massive one by subtracting
`4*(sin(πx)^4 + sin(πy)^4)`. -/
lemma localDenominator_eq_massive_sub_four_sq (μ x y : ℝ) :
    b1A2LocalDenominator μ x y =
      massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) -
        4 * (Real.sin (Real.pi * x) ^ 4 + Real.sin (Real.pi * y) ^ 4) := by
  rw [massiveDenominator_eq_mass_add_four_cutoffRho]
  unfold b1A2LocalDenominator b1A2LowCutoffRho
  rw [b1A2LocalSine_sq_eq_cutoff x, b1A2LocalSine_sq_eq_cutoff y]
  ring

/-- Fully cancelled numerator in squared cutoff coordinates.  No term has been
replaced by a Taylor surrogate. -/
lemma b1A2DenominatorNumerator_eq_cancelled (μ x y : ℝ) :
    b1A2LocalCosError x * b1A2LocalDenominator μ x y -
        b1A2LocalSine x ^ 2 * (b1A2LocalCosError x + b1A2LocalCosError y) =
      4 * μ * Real.sin (Real.pi * x) ^ 4 +
        16 * (Real.sin (Real.pi * x) ^ 2 * Real.sin (Real.pi * y) ^ 2) *
          (Real.sin (Real.pi * x) ^ 2 - Real.sin (Real.pi * y) ^ 2) := by
  unfold b1A2LocalDenominator
  rw [b1A2LocalCosError_eq_cutoff x, b1A2LocalCosError_eq_cutoff y,
    b1A2LocalSine_sq_eq_cutoff x, b1A2LocalSine_sq_eq_cutoff y]
  ring

/-- Uniform denominator comparison on the tight support. -/
lemma b1A2LocalDenominator_ge_mass_add_scaled_rho {x y : ℝ}
    (hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) (μ : ℝ) :
    μ + 4 * (1 - (3 / 16 : ℝ)) * b1A2LowCutoffRho x y ≤
      b1A2LocalDenominator μ x y := by
  have ha : 0 ≤ Real.sin (Real.pi * x) ^ 2 := sq_nonneg _
  have hb : 0 ≤ Real.sin (Real.pi * y) ^ 2 := sq_nonneg _
  have haρ : Real.sin (Real.pi * x) ^ 2 ≤ (3 / 16 : ℝ) := by
    unfold b1A2LowCutoffRho at hρ
    nlinarith
  have hbρ : Real.sin (Real.pi * y) ^ 2 ≤ (3 / 16 : ℝ) := by
    unfold b1A2LowCutoffRho at hρ
    nlinarith
  unfold b1A2LocalDenominator
  unfold b1A2LowCutoffRho at hρ ⊢
  rw [b1A2LocalSine_sq_eq_cutoff x, b1A2LocalSine_sq_eq_cutoff y]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr haρ),
    mul_nonneg hb (sub_nonneg.mpr hbρ)]

/-- Exactly the three missing mass-independent second-derivative bounds.
The zeroth-order bound is deliberately not a field: it is proved above. -/
structure B1A2LowDenominatorSecondOrderData (Cx Cy Cxy : ℝ) : Prop where
  nonneg_x : 0 ≤ Cx
  nonneg_y : 0 ≤ Cy
  nonneg_xy : 0 ≤ Cxy
  bound_xx : ∀ {μ : ℝ}, 0 < μ → ∀ x y,
    ‖partialX (partialX (b1A2LowDenominatorRemainder μ)) x y‖ ≤ Cx
  bound_yy : ∀ {μ : ℝ}, 0 < μ → ∀ x y,
    ‖partialY (partialY (b1A2LowDenominatorRemainder μ)) x y‖ ≤ Cy
  bound_xy : ∀ {μ : ℝ}, 0 < μ → ∀ x y,
    ‖partialY (partialX (b1A2LowDenominatorRemainder μ)) x y‖ ≤ Cxy

/-- The exact constant supplied by the second-order Plancherel argument. -/
noncomputable def b1A2LowDenominatorL1Bound (Cx Cy Cxy : ℝ) : ℝ :=
  9 / 2 + (Cx / (2 * Real.pi) ^ 2 + Cy / (2 * Real.pi) ^ 2) *
      (∑' n : ℤ, quadraticWeightSecondOrder n) +
    ((∑' n : TwoIndex, quadraticWeightSecondOrder (n 0) *
        quadraticWeightSecondOrder (n 1)) +
      (2 * Real.pi)⁻¹ ^ 4 * Cxy ^ 2) / 2

/-- Quantitative absolute summability, with only the three named second-order
bounds left as input. -/
theorem summable_b1A2LowDenominatorRemainder_and_tsum_le
    {Cx Cy Cxy : ℝ} (hdata : B1A2LowDenominatorSecondOrderData Cx Cy Cxy)
    {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (b1A2LowDenominatorRemainder μ)) ∧
      (∑' n : TwoIndex, ‖periodicKernel2 (b1A2LowDenominatorRemainder μ) n‖) ≤
        b1A2LowDenominatorL1Bound Cx Cy Cxy := by
  unfold b1A2LowDenominatorL1Bound
  apply summable_periodicKernel2_secondOrder_and_tsum_le
    (periodicMixedSecondOrder_of_contDiff
      (smoothPeriodicLow_b1A2LowDenominatorRemainder hμ).smooth
      (smoothPeriodicLow_b1A2LowDenominatorRemainder hμ).periodic_x
      (smoothPeriodicLow_b1A2LowDenominatorRemainder hμ).periodic_y)
    (by norm_num : (0 : ℝ) ≤ 9 / 2) hdata.nonneg_x hdata.nonneg_y
  · intro x _ y _
    exact norm_b1A2LowDenominatorRemainder_le hμ x y
  · intro x _ y _
    exact hdata.bound_xx hμ x y
  · intro x _ y _
    exact hdata.bound_yy hμ x y
  · intro x _ y _
    exact hdata.bound_xy hμ x y

/-- The precise remaining endpoint implication for the literal denominator
error.  No fixed-mass smoothness premise is used. -/
theorem hasStrongType_one_one_b1A2LowDenominatorRemainder
    {Cx Cy Cxy : ℝ} (hdata : B1A2LowDenominatorSecondOrderData Cx Cy Cxy)
    {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType
      (kernelConvolution (periodicKernel2 (b1A2LowDenominatorRemainder μ)))
      1 1 Measure.count Measure.count
      (ENNReal.ofReal (b1A2LowDenominatorL1Bound Cx Cy Cxy)) := by
  obtain ⟨hs, ht⟩ := summable_b1A2LowDenominatorRemainder_and_tsum_le hdata hμ
  exact hasStrongType_one_one_kernelConvolution_of_tsum_norm_le hs ht

end
end SquareIce.MassiveMultiplier
