import SquareIce.Analysis.B1A2HighFrequency

/-!
# Mass-uniform bounds for the regular `b₁A₂` cutoff product

The central cutoff is locally zero in the small-frequency region. Away from it,
the angular radius is at least `π/8`; hence the repository's Mikhlin estimates
for the literal symbol give bounds independent of the mass `μ`.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

lemma firstFamilyB1A2C1_pos : 0 < firstFamilyB1A2C1 := by
  unfold firstFamilyB1A2C1
  positivity

lemma firstFamilyB1A2C2_pos : 0 < firstFamilyB1A2C2 := by
  unfold firstFamilyB1A2C2
  positivity

lemma centered_sin_two_abs_x_le {x : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) :
    2 * |x| ≤ |Real.sin (Real.pi * x)| := by
  have hxarg : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have h := Real.mul_abs_le_abs_sin hxarg
  calc
    2 * |x| = 2 / Real.pi * |Real.pi * x| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp [Real.pi_ne_zero]
      <;> ring
    _ ≤ |Real.sin (Real.pi * x)| := h

/-- A lower cutoff radius gives an absolute lower bound on angular radius. -/
lemma pi_div_eight_le_frequencyRadius_of_cutoff {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y) :
    Real.pi / 8 ≤ frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y) := by
  have hsx := centered_sin_two_abs_x_le hx
  have hsy := centered_sin_two_abs_x_le hy
  have hxprod : 0 ≤ (|Real.sin (Real.pi * x)| - 2 * |x|) *
      (|Real.sin (Real.pi * x)| + 2 * |x|) :=
    mul_nonneg (sub_nonneg.mpr hsx) (by positivity)
  have hyprod : 0 ≤ (|Real.sin (Real.pi * y)| - 2 * |y|) *
      (|Real.sin (Real.pi * y)| + 2 * |y|) :=
    mul_nonneg (sub_nonneg.mpr hsy) (by positivity)
  have htx : |Real.sin (Real.pi * x)| ≤ 4 * |x| := by
    calc
      |Real.sin (Real.pi * x)| ≤ |Real.pi * x| := Real.abs_sin_le_abs
      _ = Real.pi * |x| := by rw [abs_mul, abs_of_pos Real.pi_pos]
      _ ≤ 4 * |x| := mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg x)
  have hty : |Real.sin (Real.pi * y)| ≤ 4 * |y| := by
    calc
      |Real.sin (Real.pi * y)| ≤ |Real.pi * y| := Real.abs_sin_le_abs
      _ = Real.pi * |y| := by rw [abs_mul, abs_of_pos Real.pi_pos]
      _ ≤ 4 * |y| := mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg y)
  have hxprod' : (|Real.sin (Real.pi * x)| - 4 * |x|) *
      (|Real.sin (Real.pi * x)| + 4 * |x|) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htx) (by positivity)
  have hyprod' : (|Real.sin (Real.pi * y)| - 4 * |y|) *
      (|Real.sin (Real.pi * y)| + 4 * |y|) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hty) (by positivity)
  have hxy : (1 / 256 : ℝ) ≤ x ^ 2 + y ^ 2 := by
    unfold b1A2CutoffRho at hρ
    nlinarith [sq_abs x, sq_abs y, sq_abs (Real.sin (Real.pi * x)),
      sq_abs (Real.sin (Real.pi * y))]
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  unfold b1A2CutoffRho at hρ
  nlinarith [Real.pi_pos]

lemma constant_div_frequencyRadius_pow_le {C a r : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (ha : 0 < a) (har : a ≤ r) :
    C / r ^ k ≤ C * a⁻¹ ^ k := by
  have hden : a ^ k ≤ r ^ k := pow_le_pow_left₀ ha.le har k
  have h := div_le_div_of_nonneg_left hC (pow_pos ha k) hden
  simpa only [div_eq_mul_inv, inv_pow] using h

lemma periodic_kernel_point_ne_zero_of_radius_pos {x y : ℝ}
    (hr : 0 < frequencyRadius x y) : (x, y) ≠ 0 := by
  intro hzero
  have hx0 : x = 0 := congrArg Prod.fst hzero
  have hy0 : y = 0 := congrArg Prod.snd hzero
  simp [frequencyRadius, hx0, hy0] at hr

lemma norm_periodicB1A2Dx_le_of_cutoff {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y) :
    ‖periodicB1A2Dx μ x y‖ ≤ 16 * firstFamilyB1A2C1 := by
  let a := Real.pi / 8
  let r := frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y)
  have hr : a ≤ r := pi_div_eight_le_frequencyRadius_of_cutoff hx hy hρ
  have ha : 0 < a := by dsimp [a]; positivity
  have hrpos : 0 < r := ha.trans_le hr
  have hxy : (2 * Real.pi * x, 2 * Real.pi * y) ≠ 0 :=
    periodic_kernel_point_ne_zero_of_radius_pos hrpos
  have hxθ : |2 * Real.pi * x| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hyθ : |2 * Real.pi * y| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hbase := norm_firstFamilyB1A2D1X_le hμ hxθ hyθ hxy
  have hdiv : firstFamilyB1A2C1 / r ≤ firstFamilyB1A2C1 * a⁻¹ := by
    simpa only [pow_one] using
      (constant_div_frequencyRadius_pow_le (k := 1) firstFamilyB1A2C1_pos.le ha hr)
  have hsym : ‖firstFamilyB1A2D1X μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
      firstFamilyB1A2C1 * a⁻¹ := hbase.trans hdiv
  rw [periodicB1A2Dx, norm_mul]
  have hc : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    2 * Real.pi * ‖firstFamilyB1A2D1X μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
        2 * Real.pi * (firstFamilyB1A2C1 * a⁻¹) :=
      mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = 16 * firstFamilyB1A2C1 := by
      dsimp [a]
      field_simp [Real.pi_ne_zero]
      <;> ring

lemma norm_periodicB1A2Dxx_le_of_cutoff {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y) :
    ‖periodicB1A2Dxx μ x y‖ ≤ 256 * firstFamilyB1A2C2 := by
  let a := Real.pi / 8
  let r := frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y)
  have hr : a ≤ r := pi_div_eight_le_frequencyRadius_of_cutoff hx hy hρ
  have ha : 0 < a := by dsimp [a]; positivity
  have hrpos : 0 < r := ha.trans_le hr
  have hxy : (2 * Real.pi * x, 2 * Real.pi * y) ≠ 0 :=
    periodic_kernel_point_ne_zero_of_radius_pos hrpos
  have hxθ : |2 * Real.pi * x| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hyθ : |2 * Real.pi * y| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hbase := norm_firstFamilyB1A2D2X_le hμ hxθ hyθ hxy
  have hdiv : firstFamilyB1A2C2 / r ^ 2 ≤ firstFamilyB1A2C2 * a⁻¹ ^ 2 :=
    constant_div_frequencyRadius_pow_le firstFamilyB1A2C2_pos.le ha hr
  have hsym : ‖firstFamilyB1A2D2X μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
      firstFamilyB1A2C2 * a⁻¹ ^ 2 := hbase.trans hdiv
  rw [periodicB1A2Dxx, norm_mul]
  have hc : ‖(((2 * Real.pi) : ℝ) : ℂ) ^ 2‖ = (2 * Real.pi) ^ 2 := by
    rw [norm_pow]
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    (2 * Real.pi) ^ 2 * ‖firstFamilyB1A2D2X μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
        (2 * Real.pi) ^ 2 * (firstFamilyB1A2C2 * a⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = 256 * firstFamilyB1A2C2 := by
      dsimp [a]
      field_simp [Real.pi_ne_zero]
      <;> ring

lemma norm_periodicB1A2Dyy_le_of_cutoff {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y) :
    ‖periodicB1A2Dyy μ x y‖ ≤ 256 * firstFamilyB1A2C2 := by
  let a := Real.pi / 8
  let r := frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y)
  have hr : a ≤ r := pi_div_eight_le_frequencyRadius_of_cutoff hx hy hρ
  have ha : 0 < a := by dsimp [a]; positivity
  have hrpos : 0 < r := ha.trans_le hr
  have hxy : (2 * Real.pi * x, 2 * Real.pi * y) ≠ 0 :=
    periodic_kernel_point_ne_zero_of_radius_pos hrpos
  have hxθ : |2 * Real.pi * x| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hyθ : |2 * Real.pi * y| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hbase := norm_firstFamilyB1A2D2Y_le hμ hxθ hyθ hxy
  have hdiv : firstFamilyB1A2C2 / r ^ 2 ≤ firstFamilyB1A2C2 * a⁻¹ ^ 2 :=
    constant_div_frequencyRadius_pow_le firstFamilyB1A2C2_pos.le ha hr
  have hsym : ‖firstFamilyB1A2D2Y μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
      firstFamilyB1A2C2 * a⁻¹ ^ 2 := hbase.trans hdiv
  rw [periodicB1A2Dyy, norm_mul]
  have hc : ‖(((2 * Real.pi) : ℝ) : ℂ) ^ 2‖ = (2 * Real.pi) ^ 2 := by
    rw [norm_pow]
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    (2 * Real.pi) ^ 2 * ‖firstFamilyB1A2D2Y μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
        (2 * Real.pi) ^ 2 * (firstFamilyB1A2C2 * a⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = 256 * firstFamilyB1A2C2 := by
      dsimp [a]
      field_simp [Real.pi_ne_zero]
      <;> ring

lemma norm_periodicB1A2Dxy_le_of_cutoff {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y) :
    ‖periodicB1A2Dxy μ x y‖ ≤ 256 * firstFamilyB1A2C2 := by
  let a := Real.pi / 8
  let r := frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y)
  have hr : a ≤ r := pi_div_eight_le_frequencyRadius_of_cutoff hx hy hρ
  have ha : 0 < a := by dsimp [a]; positivity
  have hrpos : 0 < r := ha.trans_le hr
  have hxy : (2 * Real.pi * x, 2 * Real.pi * y) ≠ 0 :=
    periodic_kernel_point_ne_zero_of_radius_pos hrpos
  have hxθ : |2 * Real.pi * x| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hyθ : |2 * Real.pi * y| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hbase := norm_firstFamilyB1A2XY_le hμ hxθ hyθ hxy
  have hdiv : firstFamilyB1A2C2 / r ^ 2 ≤ firstFamilyB1A2C2 * a⁻¹ ^ 2 :=
    constant_div_frequencyRadius_pow_le firstFamilyB1A2C2_pos.le ha hr
  have hsym : ‖firstFamilyB1A2XY μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
      firstFamilyB1A2C2 * a⁻¹ ^ 2 := hbase.trans hdiv
  rw [periodicB1A2Dxy, norm_mul]
  have hc : ‖(((2 * Real.pi) : ℝ) : ℂ) ^ 2‖ = (2 * Real.pi) ^ 2 := by
    rw [norm_pow]
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    (2 * Real.pi) ^ 2 * ‖firstFamilyB1A2XY μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
        (2 * Real.pi) ^ 2 * (firstFamilyB1A2C2 * a⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = 256 * firstFamilyB1A2C2 := by
      dsimp [a]
      field_simp [Real.pi_ne_zero]
      <;> ring

/-- The high symbol is locally zero below the cutoff level. -/
lemma b1A2HighSymbol_eventuallyEq_zero {μ : ℝ} {x y : ℝ}
    (hρ : b1A2CutoffRho x y < (1 / 16 : ℝ)) :
    Function.uncurry (b1A2HighSymbol μ) =ᶠ[𝓝 (x, y)] 0 := by
  have hopen : IsOpen {p : ℝ × ℝ | b1A2CutoffRho p.1 p.2 < (1 / 16 : ℝ)} :=
    isOpen_lt continuous_b1A2CutoffRho continuous_const
  filter_upwards [hopen.mem_nhds hρ] with p hp
  change b1A2HighCutoff p.1 p.2 * periodicB1A2 μ p.1 p.2 = 0
  have hc : b1A2HighCutoff p.1 p.2 = 0 := by
    unfold b1A2HighCutoff
    rw [b1A2HighCutoffReal_eq_zero hp.le]
    exact Complex.ofReal_zero
  rw [hc, zero_mul]

lemma b1A2HighSymbol_eq_zero_of_rho_lt {μ : ℝ} {x y : ℝ}
    (hρ : b1A2CutoffRho x y < (1 / 16 : ℝ)) : b1A2HighSymbol μ x y = 0 := by
  exact (b1A2HighSymbol_eventuallyEq_zero (μ := μ) hρ).eq_of_nhds

lemma b1A2HighDxx_eq_zero_of_rho_lt {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2CutoffRho x y < (1 / 16 : ℝ)) : b1A2HighDxx μ x y = 0 := by
  rw [← partialX_b1A2HighDx hμ, ← partialX_b1A2HighSymbol hμ]
  have hopen : IsOpen {p : ℝ × ℝ | b1A2CutoffRho p.1 p.2 < (1 / 16 : ℝ)} :=
    isOpen_lt continuous_b1A2CutoffRho continuous_const
  have hev : Function.uncurry (partialX (b1A2HighSymbol μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    change fderiv ℝ (Function.uncurry (b1A2HighSymbol μ)) p (1, 0) = 0
    rw [(b1A2HighSymbol_eventuallyEq_zero hp).fderiv_eq]
    simp
  change fderiv ℝ (Function.uncurry (partialX (b1A2HighSymbol μ))) (x, y) (1, 0) = 0
  rw [hev.fderiv_eq]
  simp

end
end SquareIce.MassiveMultiplier
