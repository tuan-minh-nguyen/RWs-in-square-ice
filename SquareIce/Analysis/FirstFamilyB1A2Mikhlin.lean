import SquareIce.Analysis.MikhlinFamilyComparator
import SquareIce.Analysis.B1A2HighFrequency
import SquareIce.Analysis.FirstFamilyB1A2ReverseDerivatives

/-!
# Full ordered torus Mikhlin dependence for the literal off-diagonal symbol

For positive mass, the period-one `b₁ A₂` symbol satisfies every ordered
coordinate-partial estimate through order three in `OrderedTorusMikhlin3`.
The constants are independent of the mass.  The proof transports all ten
known angular bounds through the `2π` chain rule.  On the centred period cell,
`frequencyRadius (2πx) (2πy) = 2π * sqrt (x²+y²)`, so the chain-rule powers
and the period radius powers cancel exactly.  At the origin the positive-order
weight vanishes and no differentiability-at-zero-mass assertion is made.

This is a symbol-dependence result only: it does not prove another `Lᵖ`
estimate, transference theorem, mass-zero theorem, or O2 completion.
-/

open scoped Topology Real ContDiff
open Filter

namespace SquareIce.MassiveMultiplier.MikhlinComparator

open SquareIce.MassiveMultiplier DiscreteMikhlin

noncomputable section

/-- The third `x` derivative of the literal period-one off-diagonal symbol. -/
def periodicB1A2Dxxx (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ) ^ 3) *
    firstFamilyB1A2D3X μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- The third `y` derivative of the literal period-one off-diagonal symbol. -/
def periodicB1A2Dyyy (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ) ^ 3) *
    firstFamilyB1A2D3Y μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- The ordered `(2,1)` partial, differentiating twice in `x` then in `y`. -/
def periodicB1A2Dxxy (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ) ^ 3) *
    firstFamilyB1A2X2Y μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- The ordered `(1,2)` partial, differentiating twice in `y` then in `x`. -/
def periodicB1A2Dyyx (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ) ^ 3) *
    firstFamilyB1A2XY2 μ (2 * Real.pi * x) (2 * Real.pi * y)

lemma hasDerivAt_periodicB1A2Dxxx {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB1A2Dxx μ t y)
      (periodicB1A2Dxxx μ x y) x := by
  have h := ((hasDerivAt_firstFamilyB1A2D2X hμ
    (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_two_pi_mul_high x)).mul_const (((2 * Real.pi : ℝ) : ℂ) ^ 2)
  simpa only [Function.comp_def, periodicB1A2Dxx, periodicB1A2Dxxx,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul,
    pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

lemma hasDerivAt_periodicB1A2Dyyy {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB1A2Dyy μ x t)
      (periodicB1A2Dyyy μ x y) y := by
  have h := ((hasDerivAt_firstFamilyB1A2D2Y hμ
    (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_two_pi_mul_high y)).mul_const (((2 * Real.pi : ℝ) : ℂ) ^ 2)
  simpa only [Function.comp_def, periodicB1A2Dyy, periodicB1A2Dyyy,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul,
    pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

lemma hasDerivAt_periodicB1A2Dxxy {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB1A2Dxx μ x t)
      (periodicB1A2Dxxy μ x y) y := by
  have h := ((hasDerivAt_firstFamilyB1A2D2X_y hμ
    (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_two_pi_mul_high y)).mul_const (((2 * Real.pi : ℝ) : ℂ) ^ 2)
  simpa only [Function.comp_def, periodicB1A2Dxx, periodicB1A2Dxxy,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul,
    pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

lemma hasDerivAt_periodicB1A2Dyyx {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB1A2Dyy μ t y)
      (periodicB1A2Dyyx μ x y) x := by
  have h := ((hasDerivAt_firstFamilyB1A2D2Y_x hμ
    (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_two_pi_mul_high x)).mul_const (((2 * Real.pi : ℝ) : ℂ) ^ 2)
  simpa only [Function.comp_def, periodicB1A2Dyy, periodicB1A2Dyyx,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul,
    pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

lemma partialX_periodicB1A2Dxx {μ : ℝ} (hμ : 0 < μ) :
    partialX (periodicB1A2Dxx μ) = periodicB1A2Dxxx μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (periodicB1A2Dxx μ)) :=
    (contDiff_periodicB1A2Dxx hμ).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  exact (hasDerivAt_periodicB1A2Dxxx hμ x y).deriv

lemma partialY_periodicB1A2Dyy {μ : ℝ} (hμ : 0 < μ) :
    partialY (periodicB1A2Dyy μ) = periodicB1A2Dyyy μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (periodicB1A2Dyy μ)) :=
    (contDiff_periodicB1A2Dyy hμ).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  exact (hasDerivAt_periodicB1A2Dyyy hμ x y).deriv

lemma partialY_periodicB1A2Dxx {μ : ℝ} (hμ : 0 < μ) :
    partialY (periodicB1A2Dxx μ) = periodicB1A2Dxxy μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (periodicB1A2Dxx μ)) :=
    (contDiff_periodicB1A2Dxx hμ).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  exact (hasDerivAt_periodicB1A2Dxxy hμ x y).deriv

lemma partialX_periodicB1A2Dyy {μ : ℝ} (hμ : 0 < μ) :
    partialX (periodicB1A2Dyy μ) = periodicB1A2Dyyx μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (periodicB1A2Dyy μ)) :=
    (contDiff_periodicB1A2Dyy hμ).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  exact (hasDerivAt_periodicB1A2Dyyx hμ x y).deriv

/-- The literal positive-mass period-one symbol is smooth and separately
periodic, with no cutoff inserted. -/
theorem smoothPeriodicLow_periodicB1A2 {μ : ℝ} (hμ : 0 < μ) :
    SmoothPeriodicLow (periodicB1A2 μ) :=
  ⟨contDiff_periodicB1A2 hμ, periodic_x_periodicB1A2 μ,
    periodic_y_periodicB1A2 μ⟩

/-- The six mass-independent constants for the complete period-coordinate
Mikhlin record. -/
def periodicB1A2TorusConstants : TorusMikhlinConstants where
  order0 := firstFamilyB1A2C0
  order1 := firstFamilyB1A2C1
  order2Pure := firstFamilyB1A2C2
  order2Mixed := firstFamilyB1A2C2
  order3Pure := firstFamilyB1A2C3
  order3Mixed := firstFamilyB1A2C3

private lemma periodicB1A2C3_pos : 0 < firstFamilyB1A2C3 := by
  unfold firstFamilyB1A2C3
  positivity

private lemma scaled_abs_le_pi {t : ℝ} (ht : |t| ≤ (1 / 2 : ℝ)) :
    |2 * Real.pi * t| ≤ Real.pi := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  nlinarith [Real.pi_pos]

private lemma scaled_pair_ne_zero {x y : ℝ} (hxy : (x, y) ≠ 0) :
    (2 * Real.pi * x, 2 * Real.pi * y) ≠ 0 := by
  intro h
  apply hxy
  have hx : 2 * Real.pi * x = 0 := congrArg Prod.fst h
  have hy : 2 * Real.pi * y = 0 := congrArg Prod.snd h
  have hx0 : x = 0 := (mul_eq_zero.mp hx).resolve_left (by positivity)
  have hy0 : y = 0 := (mul_eq_zero.mp hy).resolve_left (by positivity)
  exact Prod.ext hx0 hy0

private lemma frequencyRadius_two_pi (x y : ℝ) :
    frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y) =
      2 * Real.pi * Real.sqrt (x ^ 2 + y ^ 2) := by
  unfold frequencyRadius
  rw [show (2 * Real.pi * x) ^ 2 + (2 * Real.pi * y) ^ 2 =
      (2 * Real.pi) ^ 2 * (x ^ 2 + y ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg (2 * Real.pi)), Real.sqrt_sq (by positivity)]

/-- Chain-rule transport of any one of the angular estimates.  The angular
bound is needed only away from the period origin; there the left side is zero. -/
private lemma scaled_mikhlin_bound {x y : ℝ} {z : ℂ} {C : ℝ} (k : ℕ)
    (hk : 0 < k) (hC : 0 ≤ C)
    (hz : (x, y) ≠ 0 →
      ‖z‖ ≤ C / frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y) ^ k) :
    Real.sqrt (x ^ 2 + y ^ 2) ^ k *
      ‖(((2 * Real.pi : ℝ) : ℂ) ^ k * z)‖ ≤ C := by
  rw [norm_mul, norm_pow]
  have hpiNorm : ‖((2 * Real.pi : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hpiNorm]
  by_cases hxy : (x, y) = 0
  · have hx : x = 0 := congrArg Prod.fst hxy
    have hy : y = 0 := congrArg Prod.snd hxy
    subst x
    subst y
    simpa [zero_pow hk.ne'] using hC
  · have hr : 0 < Real.sqrt (x ^ 2 + y ^ 2) := by
      simpa only [frequencyRadius] using frequencyRadius_pos (x := x) (y := y) hxy
    have hR := frequencyRadius_two_pi x y
    calc
      Real.sqrt (x ^ 2 + y ^ 2) ^ k * ((2 * Real.pi) ^ k * ‖z‖) =
          (2 * Real.pi * Real.sqrt (x ^ 2 + y ^ 2)) ^ k * ‖z‖ := by ring
      _ ≤ (2 * Real.pi * Real.sqrt (x ^ 2 + y ^ 2)) ^ k *
          (C / (2 * Real.pi * Real.sqrt (x ^ 2 + y ^ 2)) ^ k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [hR] using hz hxy
      _ = C := by
        field_simp [ne_of_gt (show 0 < 2 * Real.pi * Real.sqrt (x ^ 2 + y ^ 2) by
          positivity)]

/-- **All ten ordered period-coordinate Mikhlin estimates for the literal
`b₁ A₂` first-family entry, uniformly in every positive mass.** -/
theorem periodicB1A2_orderedTorusMikhlin3 {μ : ℝ} (hμ : 0 < μ) :
    OrderedTorusMikhlin3 (periodicB1A2 μ) periodicB1A2TorusConstants := by
  refine
    { regular := smoothPeriodicLow_periodicB1A2 hμ
      order0 := ?_
      order1X := ?_
      order1Y := ?_
      order2XX := ?_
      order2YY := ?_
      order2YX := ?_
      order3XXX := ?_
      order3YYY := ?_
      order3YXX := ?_
      order3XYY := ?_ }
  · intro x y
    exact norm_firstFamilyB1A2_le_two hμ _ _
  · intro x y hx hy
    rw [partialX_periodicB1A2 hμ]
    simpa only [periodicB1A2TorusConstants, periodicB1A2Dx, pow_one] using
      (scaled_mikhlin_bound (x := x) (y := y)
        (z := firstFamilyB1A2D1X μ (2 * Real.pi * x) (2 * Real.pi * y))
        (C := firstFamilyB1A2C1) 1 (by norm_num) firstFamilyB1A2C1_pos.le (fun hxy =>
          by simpa only [pow_one] using
            (norm_firstFamilyB1A2D1X_le hμ
              (scaled_abs_le_pi hx) (scaled_abs_le_pi hy) (scaled_pair_ne_zero hxy))))
  · intro x y hx hy
    rw [partialY_periodicB1A2 hμ]
    simpa only [periodicB1A2TorusConstants, periodicB1A2Dy, pow_one] using
      (scaled_mikhlin_bound (x := x) (y := y)
        (z := firstFamilyB1A2D1Y μ (2 * Real.pi * x) (2 * Real.pi * y))
        (C := firstFamilyB1A2C1) 1 (by norm_num) firstFamilyB1A2C1_pos.le (fun hxy =>
          by simpa only [pow_one] using
            (norm_firstFamilyB1A2D1Y_le hμ
              (scaled_abs_le_pi hx) (scaled_abs_le_pi hy) (scaled_pair_ne_zero hxy))))
  · intro x y hx hy
    rw [partialX_periodicB1A2 hμ, partialX_periodicB1A2Dx hμ]
    exact scaled_mikhlin_bound 2 (by norm_num) firstFamilyB1A2C2_pos.le (fun hxy => by
      exact norm_firstFamilyB1A2D2X_le hμ
        (scaled_abs_le_pi hx) (scaled_abs_le_pi hy) (scaled_pair_ne_zero hxy))
  · intro x y hx hy
    rw [partialY_periodicB1A2 hμ, partialY_periodicB1A2Dy hμ]
    exact scaled_mikhlin_bound 2 (by norm_num) firstFamilyB1A2C2_pos.le (fun hxy => by
      exact norm_firstFamilyB1A2D2Y_le hμ
        (scaled_abs_le_pi hx) (scaled_abs_le_pi hy) (scaled_pair_ne_zero hxy))
  · intro x y hx hy
    rw [partialX_periodicB1A2 hμ, partialY_periodicB1A2Dx hμ]
    exact scaled_mikhlin_bound 2 (by norm_num) firstFamilyB1A2C2_pos.le (fun hxy => by
      exact norm_firstFamilyB1A2XY_le hμ
        (scaled_abs_le_pi hx) (scaled_abs_le_pi hy) (scaled_pair_ne_zero hxy))
  · intro x y hx hy
    rw [partialX_periodicB1A2 hμ, partialX_periodicB1A2Dx hμ,
      partialX_periodicB1A2Dxx hμ]
    exact scaled_mikhlin_bound 3 (by norm_num) periodicB1A2C3_pos.le (fun hxy => by
      exact norm_firstFamilyB1A2D3X_le hμ
        (scaled_abs_le_pi hx) (scaled_abs_le_pi hy) (scaled_pair_ne_zero hxy))
  · intro x y hx hy
    rw [partialY_periodicB1A2 hμ, partialY_periodicB1A2Dy hμ,
      partialY_periodicB1A2Dyy hμ]
    exact scaled_mikhlin_bound 3 (by norm_num) periodicB1A2C3_pos.le (fun hxy => by
      exact norm_firstFamilyB1A2D3Y_le hμ
        (scaled_abs_le_pi hx) (scaled_abs_le_pi hy) (scaled_pair_ne_zero hxy))
  · intro x y hx hy
    rw [partialX_periodicB1A2 hμ, partialX_periodicB1A2Dx hμ,
      partialY_periodicB1A2Dxx hμ]
    exact scaled_mikhlin_bound 3 (by norm_num) periodicB1A2C3_pos.le (fun hxy => by
      exact norm_firstFamilyB1A2X2Y_le hμ
        (scaled_abs_le_pi hx) (scaled_abs_le_pi hy) (scaled_pair_ne_zero hxy))
  · intro x y hx hy
    rw [partialY_periodicB1A2 hμ, partialY_periodicB1A2Dy hμ,
      partialX_periodicB1A2Dyy hμ]
    exact scaled_mikhlin_bound 3 (by norm_num) periodicB1A2C3_pos.le (fun hxy => by
      exact norm_firstFamilyB1A2XY2_le hμ
        (scaled_abs_le_pi hx) (scaled_abs_le_pi hy) (scaled_pair_ne_zero hxy))

end

end SquareIce.MassiveMultiplier.MikhlinComparator
