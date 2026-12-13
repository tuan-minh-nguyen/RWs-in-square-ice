import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowModelZeroPhysicalDyadic

/-!
# Area bounds for the physical dyadic core

On the centered fundamental cell, the support of the `N`-th physical dyadic
core is contained in a square of side `2⁻ᴺ`.  This file proves that geometric
fact using Jordan's sine inequality and turns it into a mass-uniform bound on
every Fourier coefficient of the literal core.  No third-derivative supremum
or unproved shell estimate is used.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Periodicity of the explicit Fourier character used by `periodicKernel2`. -/
lemma periodic_periodicPhase (n : ℤ) : Function.Periodic (periodicPhase n) 1 := by
  intro x
  rw [periodicPhase_eq_fourier, periodicPhase_eq_fourier,
    AddCircle.coe_add_period]

/-- A period-one integral supported in the centered interval `(-r,r]` has the
expected area bound.  Both vanishing hypotheses are local to the centered
fundamental cell; no global support assertion is made about the periodic
function on `ℝ`. -/
lemma norm_intervalIntegral_zero_one_le_of_centered_support
    {f : ℝ → ℂ} (hf : Function.Periodic f 1) {C r : ℝ}
    (hr : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (hf0 : ∀ x, r ≤ |x| → |x| ≤ 1 / 2 → f x = 0)
    (hfC : ∀ x ∈ Set.uIoc (-r) r, ‖f x‖ ≤ C) :
    ‖∫ x in (0 : ℝ)..1, f x‖ ≤ 2 * C * r := by
  have hcenter : (∫ x in (0 : ℝ)..1, f x) =
      ∫ x in (-(1 / 2 : ℝ))..(1 / 2), f x := by
    have h := hf.intervalIntegral_add_eq (0 : ℝ) (-(1 / 2 : ℝ))
    norm_num at h ⊢
    exact h
  have hsubset : Set.Ioc (-r) r ⊆ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2.trans hrhalf⟩
  have hrestrict : (∫ x in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), f x) =
      ∫ x in Set.Ioc (-r) r, f x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsubset
    intro x hx
    apply hf0 x
    · by_contra hn
      have habs : |x| < r := lt_of_not_ge hn
      exact hx.2 ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
    · exact abs_le.mpr ⟨by linarith [hx.1.1], hx.1.2⟩
  calc
    ‖∫ x in (0 : ℝ)..1, f x‖ =
        ‖∫ x in (-r)..r, f x‖ := by
      rw [hcenter, intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2),
        hrestrict, ← intervalIntegral.integral_of_le (show -r ≤ r by linarith)]
    _ ≤ C * |r - (-r)| := intervalIntegral.norm_integral_le_of_norm_le_const hfC
    _ = 2 * C * r := by rw [abs_of_nonneg (by linarith)]; ring

/-- The corresponding two-dimensional area estimate.  The constant is the
product of the two interval lengths and the pointwise symbol bound. -/
theorem norm_periodicKernel2_le_four_mul_of_centered_support
    {m : ℝ → ℝ → ℂ}
    (hmx : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hmy : ∀ x, Function.Periodic (m x) 1) {C r : ℝ}
    (hr : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (hm0x : ∀ x y, r ≤ |x| → |x| ≤ 1 / 2 → m x y = 0)
    (hm0y : ∀ x y, r ≤ |y| → |y| ≤ 1 / 2 → m x y = 0)
    (hmC : ∀ x y, |x| ≤ r → |y| ≤ r → ‖m x y‖ ≤ C) (n : TwoIndex) :
    ‖periodicKernel2 m n‖ ≤ 4 * C * r ^ 2 := by
  have hkernelPhase (g : ℝ → ℂ) (k : ℤ) :
      periodicKernel g k = ∫ y in (0 : ℝ)..1, periodicPhase k y * g y := by
    rw [periodicKernel_eq_exp_integral]
    rfl
  have hinner (x : ℝ) (hx : |x| ≤ r) : ‖periodicKernel (m x) (n 1)‖ ≤ 2 * C * r := by
    rw [hkernelPhase]
    apply norm_intervalIntegral_zero_one_le_of_centered_support
      ((periodic_periodicPhase (n 1)).mul (hmy x)) hr hrhalf
    · intro y hy hyc
      change periodicPhase (n 1) y * m x y = 0
      rw [hm0y x y hy hyc, mul_zero]
    · intro y hy
      change ‖periodicPhase (n 1) y * m x y‖ ≤ C
      rw [norm_mul, norm_periodicPhase, one_mul]
      rw [Set.uIoc_of_le (show -r ≤ r by linarith)] at hy
      exact hmC x y hx (abs_le.mpr ⟨hy.1.le, hy.2⟩)
  have hkper : Function.Periodic (fun x => periodicKernel (m x) (n 1)) 1 := by
    intro x
    apply congrArg (fun g : ℝ → ℂ => periodicKernel g (n 1))
    funext y
    exact hmx y x
  unfold periodicKernel2
  have h := norm_intervalIntegral_zero_one_le_of_centered_support
    ((periodic_periodicPhase (n 0)).mul hkper) hr hrhalf
    (C := 2 * C * r) (f := fun x => periodicPhase (n 0) x * periodicKernel (m x) (n 1))
    (by
      intro x hx hxc
      have hmzero : m x = fun _ => 0 := funext fun y => hm0x x y hx hxc
      rw [hmzero]
      simp [hkernelPhase])
    (by
      intro x hx
      rw [norm_mul, norm_periodicPhase, one_mul]
      rw [Set.uIoc_of_le (show -r ≤ r by linarith)] at hx
      exact hinner x (abs_le.mpr ⟨hx.1.le, hx.2⟩))
  convert h using 1 <;> ring

/-- The centered half-side of the small square covering the `N`-core. -/
def b1A2LowCoreAreaRadius (N : ℕ) : ℝ := 1 / (2 * (2 : ℝ) ^ N)

lemma b1A2LowCoreAreaRadius_pos (N : ℕ) : 0 < b1A2LowCoreAreaRadius N := by
  unfold b1A2LowCoreAreaRadius
  positivity

lemma b1A2LowCoreAreaRadius_le_half (N : ℕ) : b1A2LowCoreAreaRadius N ≤ 1 / 2 := by
  have hq : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  unfold b1A2LowCoreAreaRadius
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ N)).2
  nlinarith

/-- Jordan's inequality converts the quadratic sine support condition into an
explicit linear coordinate bound. -/
lemma abs_lt_b1A2LowCoreAreaRadius_of_four_pow_sin_sq {N : ℕ} {x : ℝ}
    (hx : |x| ≤ 1 / 2)
    (h : (4 : ℝ) ^ N * Real.sin (Real.pi * x) ^ 2 < 3 / 16) :
    |x| < b1A2LowCoreAreaRadius N := by
  let q : ℝ := (2 : ℝ) ^ N
  have hq : 0 < q := by dsimp [q]; positivity
  have hpow : (4 : ℝ) ^ N = q ^ 2 := by
    calc
      (4 : ℝ) ^ N = (2 ^ 2 : ℝ) ^ N := by norm_num
      _ = (2 : ℝ) ^ (2 * N) := (pow_mul 2 2 N).symm
      _ = (2 : ℝ) ^ (N * 2) := by rw [Nat.mul_comm]
      _ = q ^ 2 := by dsimp [q]; rw [pow_mul]
  have harg : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc
      Real.pi * |x| ≤ Real.pi * (1 / 2) :=
        mul_le_mul_of_nonneg_left hx Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hJ := Real.mul_abs_le_abs_sin harg
  have habs : 2 * |x| ≤ |Real.sin (Real.pi * x)| := by
    calc
      2 * |x| = 2 / Real.pi * |Real.pi * x| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        field_simp [Real.pi_ne_zero]
      _ ≤ _ := hJ
  have hJsquare := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |x|) habs 2
  have hquad : 4 * x ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by
    nlinarith [sq_abs x, sq_abs (Real.sin (Real.pi * x))]
  have hmain : 4 * q ^ 2 * x ^ 2 < 3 / 16 := by
    calc
      4 * q ^ 2 * x ^ 2 = q ^ 2 * (4 * x ^ 2) := by ring
      _ ≤ q ^ 2 * Real.sin (Real.pi * x) ^ 2 :=
        mul_le_mul_of_nonneg_left hquad (sq_nonneg q)
      _ < 3 / 16 := by rwa [← hpow]
  change |x| < 1 / (2 * q)
  by_contra hn
  have hxr : 1 / (2 * q) ≤ |x| := le_of_not_gt hn
  have hxrsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (2 * q)) hxr 2
  have hone : (1 : ℝ) < 3 / 16 := by
    calc
      (1 : ℝ) = 4 * q ^ 2 * (1 / (2 * q)) ^ 2 := by
        field_simp [hq.ne'] <;> norm_num
      _ ≤ 4 * q ^ 2 * |x| ^ 2 := by
        apply mul_le_mul_of_nonneg_left hxrsq (by positivity)
      _ = 4 * q ^ 2 * x ^ 2 := by rw [sq_abs]
      _ < 3 / 16 := hmain
  norm_num at hone

/-- Coordinate consequence of a nonzero dyadic cutoff. -/
lemma abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero {N : ℕ} {x y : ℝ}
    (hx : |x| ≤ 1 / 2) (hc : b1A2LowDyadicCutoffReal N x y ≠ 0) :
    |x| < b1A2LowCoreAreaRadius N := by
  apply abs_lt_b1A2LowCoreAreaRadius_of_four_pow_sin_sq hx
  have hρ := four_pow_mul_rho_lt_of_b1A2LowDyadicCutoffReal_ne_zero hc
  have hs : Real.sin (Real.pi * x) ^ 2 ≤ b1A2LowCutoffRho x y := by
    unfold b1A2LowCutoffRho
    nlinarith [sq_nonneg (Real.sin (Real.pi * y))]
  exact (mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 4 ^ N)).trans_lt hρ

/-- The second-coordinate version of `abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero`. -/
lemma abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero_y {N : ℕ} {x y : ℝ}
    (hy : |y| ≤ 1 / 2) (hc : b1A2LowDyadicCutoffReal N x y ≠ 0) :
    |y| < b1A2LowCoreAreaRadius N := by
  apply abs_lt_b1A2LowCoreAreaRadius_of_four_pow_sin_sq hy
  have hρ := four_pow_mul_rho_lt_of_b1A2LowDyadicCutoffReal_ne_zero hc
  have hs : Real.sin (Real.pi * y) ^ 2 ≤ b1A2LowCutoffRho x y := by
    unfold b1A2LowCutoffRho
    nlinarith [sq_nonneg (Real.sin (Real.pi * x))]
  exact (mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 4 ^ N)).trans_lt hρ

lemma norm_b1A2LowDyadicCutoff_le_one (N : ℕ) (x y : ℝ) :
    ‖b1A2LowDyadicCutoff N x y‖ ≤ 1 := by
  rw [b1A2LowDyadicCutoff, Complex.norm_real, Real.norm_eq_abs]
  have hh0 := Real.smoothTransition.nonneg
    (8 * (4 : ℝ) ^ N * b1A2LowCutoffRho x y - (1 / 2 : ℝ))
  have hh1 := Real.smoothTransition.le_one
    (8 * (4 : ℝ) ^ N * b1A2LowCutoffRho x y - (1 / 2 : ℝ))
  have hl0 : 0 ≤ b1A2LowDyadicCutoffReal N x y := by
    unfold b1A2LowDyadicCutoffReal b1A2LowDyadicHighCutoffReal
    linarith
  rw [abs_of_nonneg hl0]
  unfold b1A2LowDyadicCutoffReal b1A2LowDyadicHighCutoffReal
  linarith

/-- The literal core has the same mass-uniform zeroth-order bound as the
original zero low model. -/
lemma norm_b1A2LowModelZeroDyadicCore_le_two {μ : ℝ} (hμ : 0 < μ) (N : ℕ) (x y : ℝ) :
    ‖b1A2LowModelZeroDyadicCore μ N x y‖ ≤ 2 := by
  unfold b1A2LowModelZeroDyadicCore
  calc
    _ = 2 * ‖b1A2LocalRiesz μ x y‖ * ‖b1A2LowDyadicCutoff N x y‖ := by
      simp only [norm_mul, norm_ofNat]
    _ ≤ 2 * 1 * 1 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (norm_b1A2LocalRiesz_le_one hμ x y) (by norm_num)
      · exact norm_b1A2LowDyadicCutoff_le_one N x y
      · exact norm_nonneg _
      · positivity
    _ = 2 := by norm_num

/-- Vanishing of the actual core outside the first centered small-cell coordinate. -/
lemma b1A2LowModelZeroDyadicCore_eq_zero_of_radius_le_x {μ : ℝ} {N : ℕ} {x y : ℝ}
    (hr : b1A2LowCoreAreaRadius N ≤ |x|) (hx : |x| ≤ 1 / 2) :
    b1A2LowModelZeroDyadicCore μ N x y = 0 := by
  by_cases hc : b1A2LowDyadicCutoffReal N x y = 0
  · simp [b1A2LowModelZeroDyadicCore, b1A2LowDyadicCutoff, hc]
  · exact False.elim ((not_lt_of_ge hr)
      (abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero hx hc))

/-- Vanishing of the actual core outside the second centered small-cell coordinate. -/
lemma b1A2LowModelZeroDyadicCore_eq_zero_of_radius_le_y {μ : ℝ} {N : ℕ} {x y : ℝ}
    (hr : b1A2LowCoreAreaRadius N ≤ |y|) (hy : |y| ≤ 1 / 2) :
    b1A2LowModelZeroDyadicCore μ N x y = 0 := by
  by_cases hc : b1A2LowDyadicCutoffReal N x y = 0
  · simp [b1A2LowModelZeroDyadicCore, b1A2LowDyadicCutoff, hc]
  · exact False.elim ((not_lt_of_ge hr)
      (abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero_y hy hc))

/-- **Core area input, uniformly in mass and Fourier index.**  Every Fourier
coefficient of the literal `N`-core is bounded by `2/(2^N)^2`, exactly the
shape required by `norm_dyadic_shells_add_core_le_three`. -/
theorem norm_periodicKernel2_b1A2LowModelZeroDyadicCore_le_two_div
    {μ : ℝ} (hμ : 0 < μ) (N : ℕ) (n : TwoIndex) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n‖ ≤
      2 / ((2 : ℝ) ^ N) ^ 2 := by
  have hr : 0 ≤ b1A2LowCoreAreaRadius N := (b1A2LowCoreAreaRadius_pos N).le
  have h := norm_periodicKernel2_le_four_mul_of_centered_support
    (m := b1A2LowModelZeroDyadicCore μ N)
    (smoothPeriodicLow_b1A2LowModelZeroDyadicCore hμ N).periodic_x
    (smoothPeriodicLow_b1A2LowModelZeroDyadicCore hμ N).periodic_y
    hr (b1A2LowCoreAreaRadius_le_half N)
    (fun _ _ hx hxc => b1A2LowModelZeroDyadicCore_eq_zero_of_radius_le_x hx hxc)
    (fun _ _ hy hyc => b1A2LowModelZeroDyadicCore_eq_zero_of_radius_le_y hy hyc)
    (fun _ _ _ _ => norm_b1A2LowModelZeroDyadicCore_le_two hμ N _ _) n
  calc
    _ ≤ 4 * 2 * (b1A2LowCoreAreaRadius N) ^ 2 := h
    _ = 2 / ((2 : ℝ) ^ N) ^ 2 := by
      unfold b1A2LowCoreAreaRadius
      field_simp [pow_ne_zero 2 (show (2 : ℝ) ≠ 0 by norm_num)] <;> ring

end
end SquareIce.MassiveMultiplier
