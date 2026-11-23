import SquareIce.Analysis.ZeroModelSpatialAssembly
import SquareIce.Analysis.B2A2TightHighStrong

/-!
# Literal B2A2 low-frequency spatial kernel estimates

This file constructs the physical dyadic decomposition of the exact low B2A2
symbol.  It does not replace the mixed Riesz direction by the scalar B1A2
model.  All estimates are on raw Fourier kernels with mass-independent
constants.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Third pure-`x` derivative of the period-one B2A2 coefficient. -/
noncomputable def periodicB2A2CoefficientDxxx (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi) : ℝ) : ℂ) ^ 3 *
    firstFamilyB2A2D3X μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- Third pure-`y` derivative of the period-one B2A2 coefficient. -/
noncomputable def periodicB2A2CoefficientDyyy (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi) : ℝ) : ℂ) ^ 3 *
    firstFamilyB2A2D3Y μ (2 * Real.pi * x) (2 * Real.pi * y)

lemma hasDerivAt_periodicB2A2CoefficientDxxx {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB2A2CoefficientDxx μ t y)
      (periodicB2A2CoefficientDxxx μ x y) x := by
  have h := ((hasDerivAt_firstFamilyB2A2D2X hμ
    (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_two_pi_mul_high x)).mul_const ((((2 * Real.pi) : ℝ) : ℂ) ^ 2)
  simpa only [Function.comp_def, periodicB2A2CoefficientDxx,
    periodicB2A2CoefficientDxxx, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.real_smul, pow_two, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

lemma hasDerivAt_periodicB2A2CoefficientDyyy {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB2A2CoefficientDyy μ x t)
      (periodicB2A2CoefficientDyyy μ x y) y := by
  have h := ((hasDerivAt_firstFamilyB2A2D2Y hμ
    (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_two_pi_mul_high y)).mul_const ((((2 * Real.pi) : ℝ) : ℂ) ^ 2)
  simpa only [Function.comp_def, periodicB2A2CoefficientDyy,
    periodicB2A2CoefficientDyyy, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.real_smul, pow_two, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

lemma partialX_periodicB2A2CoefficientDxx {μ : ℝ} (hμ : 0 < μ) :
    partialX (periodicB2A2CoefficientDxx μ) = periodicB2A2CoefficientDxxx μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (periodicB2A2CoefficientDxx μ)) := by
    rw [← partialX_periodicB2A2CoefficientDx hμ]
    exact (contDiff_partialX (contDiff_periodicB2A2CoefficientDx hμ)).differentiable
      (by simp)
  rw [partialX_eq_deriv hd]
  exact (hasDerivAt_periodicB2A2CoefficientDxxx hμ x y).deriv

lemma partialY_periodicB2A2CoefficientDyy {μ : ℝ} (hμ : 0 < μ) :
    partialY (periodicB2A2CoefficientDyy μ) = periodicB2A2CoefficientDyyy μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (periodicB2A2CoefficientDyy μ)) := by
    rw [← partialY_periodicB2A2CoefficientDy hμ]
    exact (contDiff_partialY (contDiff_periodicB2A2CoefficientDy hμ)).differentiable
      (by simp)
  rw [partialY_eq_deriv hd]
  exact (hasDerivAt_periodicB2A2CoefficientDyyy hμ x y).deriv

lemma contDiff_periodicB2A2CoefficientDxxx {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB2A2CoefficientDxxx μ)) := by
  rw [← partialX_periodicB2A2CoefficientDxx hμ,
    ← partialX_periodicB2A2CoefficientDx hμ,
    ← partialX_periodicB2A2Coefficient hμ]
  exact contDiff_partialX (contDiff_partialX (contDiff_partialX
    (contDiff_periodicB2A2Coefficient hμ)))

lemma contDiff_periodicB2A2CoefficientDyyy {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB2A2CoefficientDyyy μ)) := by
  rw [← partialY_periodicB2A2CoefficientDyy hμ,
    ← partialY_periodicB2A2CoefficientDy hμ,
    ← partialY_periodicB2A2Coefficient hμ]
  exact contDiff_partialY (contDiff_partialY (contDiff_partialY
    (contDiff_periodicB2A2Coefficient hμ)))

/-- Third Mikhlin numerator for the pure-`x` channel. -/
noncomputable def firstFamilyB2A2C3X : ℝ :=
  2 * (Real.sqrt 2 * Real.pi) ^ 2 * (4 / Real.pi ^ 2)⁻¹ +
    (14 * (Real.sqrt 2 * Real.pi) + 12) * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
    72 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4

/-- Third Mikhlin numerator for the pure-`y` channel. -/
noncomputable def firstFamilyB2A2C3Y : ℝ :=
  8 * Real.pi * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
    (24 * Real.pi + 12 + 2 * (Real.sqrt 2 * Real.pi)) *
      (4 / Real.pi ^ 2)⁻¹ ^ 2 +
    72 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4

lemma firstFamilyB2A2C3X_pos : 0 < firstFamilyB2A2C3X := by
  unfold firstFamilyB2A2C3X
  positivity

lemma firstFamilyB2A2C3Y_pos : 0 < firstFamilyB2A2C3Y := by
  unfold firstFamilyB2A2C3Y
  positivity

/-- Exact B2A2 dyadic shell with the same physical cutoff as the low model. -/
def b2A2LowDyadicShell (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  periodicB2A2Coefficient μ x y *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)

/-- Exact central core of the B2A2 dyadic decomposition. -/
def b2A2LowDyadicCore (μ : ℝ) (N : ℕ) (x y : ℝ) : ℂ :=
  periodicB2A2Coefficient μ x y * b1A2LowDyadicCutoff N x y

lemma smoothPeriodicLow_b2A2LowDyadicShell {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    SmoothPeriodicLow (b2A2LowDyadicShell μ j) := by
  have hm := smoothPeriodicLow_b2A2LowSymbol hμ
  have h0 := smoothPeriodicLow_b1A2LowDyadicCutoff j
  have h1 := smoothPeriodicLow_b1A2LowDyadicCutoff (j + 1)
  refine ⟨(contDiff_periodicB2A2Coefficient hμ).mul (h0.smooth.sub h1.smooth), ?_, ?_⟩
  · intro y
    exact periodicLow_mul (periodic_x_periodicB2A2Coefficient μ y)
      (periodicLow_sub (h0.periodic_x y) (h1.periodic_x y))
  · intro x
    exact periodicLow_mul (periodic_y_periodicB2A2Coefficient μ x)
      (periodicLow_sub (h0.periodic_y x) (h1.periodic_y x))

lemma smoothPeriodicLow_b2A2LowDyadicCore {μ : ℝ} (hμ : 0 < μ) (N : ℕ) :
    SmoothPeriodicLow (b2A2LowDyadicCore μ N) := by
  have h0 := smoothPeriodicLow_b1A2LowDyadicCutoff N
  refine ⟨(contDiff_periodicB2A2Coefficient hμ).mul h0.smooth, ?_, ?_⟩
  · intro y
    exact periodicLow_mul (periodic_x_periodicB2A2Coefficient μ y) (h0.periodic_x y)
  · intro x
    exact periodicLow_mul (periodic_y_periodicB2A2Coefficient μ x) (h0.periodic_y x)

/-- Pointwise shell/core telescoping to the literal low B2A2 symbol. -/
theorem b2A2Low_dyadic_telescope (μ : ℝ) (N : ℕ) (x y : ℝ) :
    (∑ j ∈ Finset.range N, b2A2LowDyadicShell μ j x y) +
      b2A2LowDyadicCore μ N x y = b2A2LowSymbol μ x y := by
  simp_rw [b2A2LowDyadicShell, mul_sub]
  rw [Finset.sum_range_sub']
  unfold b2A2LowDyadicCore b2A2LowSymbol
  rw [b1A2LowDyadicCutoff_zero]
  ring

/-- Fourier-kernel shell/core decomposition of the literal low B2A2 symbol. -/
theorem periodicKernel2_b2A2Low_dyadic_telescope {μ : ℝ} (hμ : 0 < μ)
    (N : ℕ) (n : TwoIndex) :
    periodicKernel2 (b2A2LowSymbol μ) n =
      (∑ j ∈ Finset.range N, periodicKernel2 (b2A2LowDyadicShell μ j) n) +
        periodicKernel2 (b2A2LowDyadicCore μ N) n := by
  calc
    periodicKernel2 (b2A2LowSymbol μ) n = periodicKernel2 (fun x y =>
        (∑ j ∈ Finset.range N, b2A2LowDyadicShell μ j x y) +
          b2A2LowDyadicCore μ N x y) n := by
      congr 1
      funext x y
      exact (b2A2Low_dyadic_telescope μ N x y).symm
    _ = periodicKernel2 (fun x y =>
        ∑ j ∈ Finset.range N, b2A2LowDyadicShell μ j x y) n +
          periodicKernel2 (b2A2LowDyadicCore μ N) n := by
      apply periodicKernel2_add_low
      · exact continuous_finsetSum _ (fun j _ =>
          (smoothPeriodicLow_b2A2LowDyadicShell hμ j).smooth.continuous)
      · exact (smoothPeriodicLow_b2A2LowDyadicCore hμ N).smooth.continuous
    _ = _ := by
      rw [periodicKernel2_sum_of_continuous]
      intro j _
      exact (smoothPeriodicLow_b2A2LowDyadicShell hμ j).smooth.continuous

/-- Exact third pure-outer product formula for the literal B2A2 shell. -/
theorem b2A2LowDyadicShell_third_outer {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    partialX (partialX (partialX (b2A2LowDyadicShell μ j))) = fun x y =>
      periodicB2A2CoefficientDxxx μ x y *
          (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y) +
        3 * periodicB2A2CoefficientDxx μ x y *
          partialX (fun u v => b1A2LowDyadicCutoff j u v -
            b1A2LowDyadicCutoff (j + 1) u v) x y +
        3 * periodicB2A2CoefficientDx μ x y *
          partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
            b1A2LowDyadicCutoff (j + 1) u v)) x y +
        periodicB2A2Coefficient μ x y *
          partialX (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
            b1A2LowDyadicCutoff (j + 1) u v))) x y := by
  let χ : ℝ → ℝ → ℂ := fun x y =>
    b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y
  have hχ : ContDiff ℝ ∞ (Function.uncurry χ) :=
    (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))
  rw [show b2A2LowDyadicShell μ j = fun x y =>
    periodicB2A2Coefficient μ x y * χ x y from rfl]
  rw [Product.partialXXX_mul (contDiff_periodicB2A2Coefficient hμ) hχ]
  rw [partialX_periodicB2A2Coefficient hμ,
    partialX_periodicB2A2CoefficientDx hμ,
    partialX_periodicB2A2CoefficientDxx hμ]

/-- Exact third pure-inner product formula for the literal B2A2 shell. -/
theorem b2A2LowDyadicShell_third_inner {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    partialY (partialY (partialY (b2A2LowDyadicShell μ j))) = fun x y =>
      periodicB2A2CoefficientDyyy μ x y *
          (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y) +
        3 * periodicB2A2CoefficientDyy μ x y *
          partialY (fun u v => b1A2LowDyadicCutoff j u v -
            b1A2LowDyadicCutoff (j + 1) u v) x y +
        3 * periodicB2A2CoefficientDy μ x y *
          partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
            b1A2LowDyadicCutoff (j + 1) u v)) x y +
        periodicB2A2Coefficient μ x y *
          partialY (partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
            b1A2LowDyadicCutoff (j + 1) u v))) x y := by
  let χ : ℝ → ℝ → ℂ := fun x y =>
    b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y
  have hχ : ContDiff ℝ ∞ (Function.uncurry χ) :=
    (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))
  rw [show b2A2LowDyadicShell μ j = fun x y =>
    periodicB2A2Coefficient μ x y * χ x y from rfl]
  rw [Product.partialYYY_mul (contDiff_periodicB2A2Coefficient hμ) hχ]
  rw [partialY_periodicB2A2Coefficient hμ,
    partialY_periodicB2A2CoefficientDy hμ,
    partialY_periodicB2A2CoefficientDyy hμ]

lemma b2A2LowDyadicShell_eq_zero_of_outer (μ : ℝ) (j : ℕ) {x y : ℝ}
    (h : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    b2A2LowDyadicShell μ j x y = 0 := by
  have hj : b1A2LowDyadicCutoff j x y = 0 := by
    rw [b1A2LowDyadicCutoff, b1A2LowDyadicCutoffReal_eq_zero h.le]
    simp
  have hnext : (3 / 16 : ℝ) ≤ (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y := by
    have hρ : 0 ≤ b1A2LowCutoffRho x y := by unfold b1A2LowCutoffRho; positivity
    rw [pow_succ]
    nlinarith
  have hj1 : b1A2LowDyadicCutoff (j + 1) x y = 0 := by
    rw [b1A2LowDyadicCutoff, b1A2LowDyadicCutoffReal_eq_zero hnext]
    simp
  simp [b2A2LowDyadicShell, hj, hj1]

lemma b2A2LowDyadicShell_eq_zero_of_inner (μ : ℝ) (j : ℕ) {x y : ℝ}
    (h : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    b2A2LowDyadicShell μ j x y = 0 := by
  have hj1 : b1A2LowDyadicCutoff (j + 1) x y = 1 := by
    rw [b1A2LowDyadicCutoff, b1A2LowDyadicCutoffReal_eq_one h.le]
    simp
  have hj : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (1 / 16 : ℝ) := by
    have hρ : 0 ≤ b1A2LowCutoffRho x y := by unfold b1A2LowCutoffRho; positivity
    have hρ4 : b1A2LowCutoffRho x y ≤ 4 * b1A2LowCutoffRho x y := by linarith
    calc
      (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤
          (4 : ℝ) ^ j * (4 * b1A2LowCutoffRho x y) :=
        mul_le_mul_of_nonneg_left hρ4 (by positivity)
      _ = (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y := by rw [pow_succ]; ring
      _ ≤ (1 / 16 : ℝ) := h.le
  have hj0 : b1A2LowDyadicCutoff j x y = 1 := by
    rw [b1A2LowDyadicCutoff, b1A2LowDyadicCutoffReal_eq_one hj]
    simp
  simp [b2A2LowDyadicShell, hj0, hj1]

lemma b2A2LowDyadicShell_locally_zero_outer (μ : ℝ) (j : ℕ) {x y : ℝ}
    (h : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    Function.uncurry (b2A2LowDyadicShell μ j) =ᶠ[𝓝 (x, y)] 0 := by
  let U : Set (ℝ × ℝ) := {p |
    (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho p.1 p.2}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul
    (contDiff_b1A2LowCutoffRho.continuous))
  filter_upwards [hU.mem_nhds h] with p hp
  exact b2A2LowDyadicShell_eq_zero_of_outer μ j hp

lemma b2A2LowDyadicShell_locally_zero_inner (μ : ℝ) (j : ℕ) {x y : ℝ}
    (h : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    Function.uncurry (b2A2LowDyadicShell μ j) =ᶠ[𝓝 (x, y)] 0 := by
  let U : Set (ℝ × ℝ) := {p |
    (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho p.1 p.2 < (1 / 16 : ℝ)}
  have hU : IsOpen U := isOpen_lt (continuous_const.mul
    (contDiff_b1A2LowCutoffRho.continuous)) continuous_const
  filter_upwards [hU.mem_nhds h] with p hp
  exact b2A2LowDyadicShell_eq_zero_of_inner μ j hp

/-- Both pure third B2A2 shell residuals vanish off the physical annulus. -/
theorem b2A2LowDyadicShell_third_support (μ : ℝ) (j : ℕ) {x y : ℝ}
    (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    partialX (partialX (partialX (b2A2LowDyadicShell μ j))) x y = 0 ∧
      partialY (partialY (partialY (b2A2LowDyadicShell μ j))) x y = 0 := by
  by_cases ho : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
  · have hi : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y < (1 / 16 : ℝ) :=
      lt_of_not_ge (fun hi => hx ⟨ho, hi⟩)
    let U : Set (ℝ × ℝ) := {p |
      (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho p.1 p.2 < (1 / 16 : ℝ)}
    have hU : IsOpen U := isOpen_lt (continuous_const.mul
      (contDiff_b1A2LowCutoffRho.continuous)) continuous_const
    have h := third_derivatives_eq_zero_of_locally_zero_on_open hU
      (fun p hp => b2A2LowDyadicShell_locally_zero_inner μ j hp) hi
    exact ⟨h.1, h.2.1⟩
  · have ho' : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y := lt_of_not_ge ho
    let U : Set (ℝ × ℝ) := {p |
      (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho p.1 p.2}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul
      (contDiff_b1A2LowCutoffRho.continuous))
    have h := third_derivatives_eq_zero_of_locally_zero_on_open hU
      (fun p hp => b2A2LowDyadicShell_locally_zero_outer μ j hp) ho'
    exact ⟨h.1, h.2.1⟩

/-- Angular radius and nonvanishing data on a physical dyadic annulus. -/
lemma b2A2_annulus_data {j : ℕ} {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ((4 * (2 : ℝ) ^ j)⁻¹ ≤
        frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y)) ∧
      (2 * Real.pi * x, 2 * Real.pi * y) ≠ 0 := by
  let q : ℝ := (2 : ℝ) ^ j
  have hq : 0 < q := by dsimp [q]; positivity
  have hquad := (quadratic_bounds_of_mem_b1A2LowModelZeroDyadicAnnulus hx hy hm).1
  have hq' : 1 / (64 * Real.pi ^ 2 * q ^ 2) ≤ x ^ 2 + y ^ 2 := by
    dsimp [q]
    rw [← four_pow_eq_two_pow_sq j]
    exact hquad
  have hsq : ((4 * q)⁻¹) ^ 2 ≤
      frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y) ^ 2 := by
    rw [frequencyRadius_sq]
    calc
      ((4 * q)⁻¹) ^ 2 = 4 * Real.pi ^ 2 * (1 / (64 * Real.pi ^ 2 * q ^ 2)) := by
        field_simp [Real.pi_ne_zero, hq.ne']
        <;> ring
      _ ≤ 4 * Real.pi ^ 2 * (x ^ 2 + y ^ 2) := by
        exact mul_le_mul_of_nonneg_left hq' (by positivity)
      _ = (2 * Real.pi * x) ^ 2 + (2 * Real.pi * y) ^ 2 := by ring
  have hr : (4 * q)⁻¹ ≤ frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y) := by
    have hfr := frequencyRadius_nonneg (2 * Real.pi * x) (2 * Real.pi * y)
    have hl : 0 ≤ (4 * q)⁻¹ := by positivity
    nlinarith
  have hrpos : 0 < frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y) :=
    (by positivity : 0 < (4 * q)⁻¹).trans_le hr
  exact ⟨hr, periodic_kernel_point_ne_zero_of_radius_pos hrpos⟩

lemma norm_periodicB2A2CoefficientDx_le_of_annulus {μ : ℝ} (hμ : 0 < μ)
    {j : ℕ} {x y : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖periodicB2A2CoefficientDx μ x y‖ ≤
      8 * Real.pi * firstFamilyB2A2C1 * (2 : ℝ) ^ j := by
  let a : ℝ := (4 * (2 : ℝ) ^ j)⁻¹
  let r := frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y)
  obtain ⟨hr, hne⟩ := b2A2_annulus_data hx hy hm
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨hxθ, hyθ⟩ := b2A2_theta_bounds_of_centered hx hy
  have hbase := norm_firstFamilyB2A2D1X_le hμ hxθ hyθ hne
  have hdiv : firstFamilyB2A2C1 / r ≤ firstFamilyB2A2C1 * a⁻¹ := by
    simpa only [pow_one] using
      (constant_div_frequencyRadius_pow_le (k := 1) firstFamilyB2A2C1_pos.le ha hr)
  have hsym := hbase.trans hdiv
  rw [periodicB2A2CoefficientDx, norm_mul]
  have hc : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    2 * Real.pi * ‖firstFamilyB2A2D1X μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
        2 * Real.pi * (firstFamilyB2A2C1 * a⁻¹) :=
      mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = 8 * Real.pi * firstFamilyB2A2C1 * (2 : ℝ) ^ j := by
      dsimp [a]
      field_simp [Real.pi_ne_zero, pow_ne_zero j (show (2 : ℝ) ≠ 0 by norm_num)]
      <;> ring

lemma norm_periodicB2A2CoefficientDxx_le_of_annulus {μ : ℝ} (hμ : 0 < μ)
    {j : ℕ} {x y : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖periodicB2A2CoefficientDxx μ x y‖ ≤
      64 * Real.pi ^ 2 * firstFamilyB2A2C2X * ((2 : ℝ) ^ j) ^ 2 := by
  let a : ℝ := (4 * (2 : ℝ) ^ j)⁻¹
  let r := frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y)
  obtain ⟨hr, hne⟩ := b2A2_annulus_data hx hy hm
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨hxθ, hyθ⟩ := b2A2_theta_bounds_of_centered hx hy
  have hbase := norm_firstFamilyB2A2D2X_le hμ hxθ hyθ hne
  have hdiv : firstFamilyB2A2C2X / r ^ 2 ≤ firstFamilyB2A2C2X * a⁻¹ ^ 2 :=
    constant_div_frequencyRadius_pow_le firstFamilyB2A2C2X_pos.le ha hr
  have hsym := hbase.trans hdiv
  rw [periodicB2A2CoefficientDxx, norm_mul, norm_pow]
  have hc : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    (2 * Real.pi) ^ 2 * ‖firstFamilyB2A2D2X μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
        (2 * Real.pi) ^ 2 * (firstFamilyB2A2C2X * a⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = 64 * Real.pi ^ 2 * firstFamilyB2A2C2X * ((2 : ℝ) ^ j) ^ 2 := by
      dsimp [a]
      field_simp [Real.pi_ne_zero, pow_ne_zero j (show (2 : ℝ) ≠ 0 by norm_num)]
      <;> ring

lemma norm_periodicB2A2CoefficientDxxx_le_of_annulus {μ : ℝ} (hμ : 0 < μ)
    {j : ℕ} {x y : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖periodicB2A2CoefficientDxxx μ x y‖ ≤
      512 * Real.pi ^ 3 * firstFamilyB2A2C3X * ((2 : ℝ) ^ j) ^ 3 := by
  let a : ℝ := (4 * (2 : ℝ) ^ j)⁻¹
  let r := frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y)
  obtain ⟨hr, hne⟩ := b2A2_annulus_data hx hy hm
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨hxθ, hyθ⟩ := b2A2_theta_bounds_of_centered hx hy
  have hbase := norm_firstFamilyB2A2D3X_le hμ hxθ hyθ hne
  have hdiv : firstFamilyB2A2C3X / r ^ 3 ≤ firstFamilyB2A2C3X * a⁻¹ ^ 3 :=
    constant_div_frequencyRadius_pow_le firstFamilyB2A2C3X_pos.le ha hr
  have hsym := hbase.trans hdiv
  rw [periodicB2A2CoefficientDxxx, norm_mul, norm_pow]
  have hc : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    (2 * Real.pi) ^ 3 * ‖firstFamilyB2A2D3X μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
        (2 * Real.pi) ^ 3 * (firstFamilyB2A2C3X * a⁻¹ ^ 3) :=
      mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = 512 * Real.pi ^ 3 * firstFamilyB2A2C3X * ((2 : ℝ) ^ j) ^ 3 := by
      dsimp [a]
      field_simp [Real.pi_ne_zero, pow_ne_zero j (show (2 : ℝ) ≠ 0 by norm_num)]
      <;> ring

lemma norm_periodicB2A2CoefficientDy_le_of_annulus {μ : ℝ} (hμ : 0 < μ)
    {j : ℕ} {x y : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖periodicB2A2CoefficientDy μ x y‖ ≤
      8 * Real.pi * firstFamilyB2A2C1 * (2 : ℝ) ^ j := by
  let a : ℝ := (4 * (2 : ℝ) ^ j)⁻¹
  let r := frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y)
  obtain ⟨hr, hne⟩ := b2A2_annulus_data hx hy hm
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨hxθ, hyθ⟩ := b2A2_theta_bounds_of_centered hx hy
  have hbase := norm_firstFamilyB2A2D1Y_le hμ hxθ hyθ hne
  have hdiv : firstFamilyB2A2C1 / r ≤ firstFamilyB2A2C1 * a⁻¹ := by
    simpa only [pow_one] using
      (constant_div_frequencyRadius_pow_le (k := 1) firstFamilyB2A2C1_pos.le ha hr)
  have hsym := hbase.trans hdiv
  rw [periodicB2A2CoefficientDy, norm_mul]
  have hc : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    2 * Real.pi * ‖firstFamilyB2A2D1Y μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
        2 * Real.pi * (firstFamilyB2A2C1 * a⁻¹) :=
      mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = 8 * Real.pi * firstFamilyB2A2C1 * (2 : ℝ) ^ j := by
      dsimp [a]
      field_simp [Real.pi_ne_zero, pow_ne_zero j (show (2 : ℝ) ≠ 0 by norm_num)]
      <;> ring

lemma norm_periodicB2A2CoefficientDyy_le_of_annulus {μ : ℝ} (hμ : 0 < μ)
    {j : ℕ} {x y : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖periodicB2A2CoefficientDyy μ x y‖ ≤
      64 * Real.pi ^ 2 * firstFamilyB2A2C2Y * ((2 : ℝ) ^ j) ^ 2 := by
  let a : ℝ := (4 * (2 : ℝ) ^ j)⁻¹
  let r := frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y)
  obtain ⟨hr, hne⟩ := b2A2_annulus_data hx hy hm
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨hxθ, hyθ⟩ := b2A2_theta_bounds_of_centered hx hy
  have hbase := norm_firstFamilyB2A2D2Y_le hμ hxθ hyθ hne
  have hdiv : firstFamilyB2A2C2Y / r ^ 2 ≤ firstFamilyB2A2C2Y * a⁻¹ ^ 2 :=
    constant_div_frequencyRadius_pow_le firstFamilyB2A2C2Y_pos.le ha hr
  have hsym := hbase.trans hdiv
  rw [periodicB2A2CoefficientDyy, norm_mul, norm_pow]
  have hc : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    (2 * Real.pi) ^ 2 * ‖firstFamilyB2A2D2Y μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
        (2 * Real.pi) ^ 2 * (firstFamilyB2A2C2Y * a⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = 64 * Real.pi ^ 2 * firstFamilyB2A2C2Y * ((2 : ℝ) ^ j) ^ 2 := by
      dsimp [a]
      field_simp [Real.pi_ne_zero, pow_ne_zero j (show (2 : ℝ) ≠ 0 by norm_num)]
      <;> ring

lemma norm_periodicB2A2CoefficientDyyy_le_of_annulus {μ : ℝ} (hμ : 0 < μ)
    {j : ℕ} {x y : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖periodicB2A2CoefficientDyyy μ x y‖ ≤
      512 * Real.pi ^ 3 * firstFamilyB2A2C3Y * ((2 : ℝ) ^ j) ^ 3 := by
  let a : ℝ := (4 * (2 : ℝ) ^ j)⁻¹
  let r := frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y)
  obtain ⟨hr, hne⟩ := b2A2_annulus_data hx hy hm
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨hxθ, hyθ⟩ := b2A2_theta_bounds_of_centered hx hy
  have hbase := norm_firstFamilyB2A2D3Y_le hμ hxθ hyθ hne
  have hdiv : firstFamilyB2A2C3Y / r ^ 3 ≤ firstFamilyB2A2C3Y * a⁻¹ ^ 3 :=
    constant_div_frequencyRadius_pow_le firstFamilyB2A2C3Y_pos.le ha hr
  have hsym := hbase.trans hdiv
  rw [periodicB2A2CoefficientDyyy, norm_mul, norm_pow]
  have hc : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    (2 * Real.pi) ^ 3 * ‖firstFamilyB2A2D3Y μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
        (2 * Real.pi) ^ 3 * (firstFamilyB2A2C3Y * a⁻¹ ^ 3) :=
      mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = 512 * Real.pi ^ 3 * firstFamilyB2A2C3Y * ((2 : ℝ) ^ j) ^ 3 := by
      dsimp [a]
      field_simp [Real.pi_ne_zero, pow_ne_zero j (show (2 : ℝ) ≠ 0 by norm_num)]
      <;> ring

/-- Fixed mass-independent pure-outer third-shell numerator, before `π³`. -/
noncomputable def b2A2LowOuterThirdConstant : ℝ :=
  1024 * firstFamilyB2A2C3X +
    2304 * Real.sqrt 3 * firstFamilyB2A2C2X * b1A2SmoothTransitionDerivBound +
    120 * firstFamilyB2A2C1 *
      (48 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) +
    9 * Real.sqrt 3 *
      (192 * b1A2SmoothTransitionThirdDerivBound +
        192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound)

lemma b2A2LowOuterThirdConstant_nonneg : 0 ≤ b2A2LowOuterThirdConstant := by
  unfold b2A2LowOuterThirdConstant
  have h1 := firstFamilyB2A2C1_pos.le
  have h2 := firstFamilyB2A2C2X_pos.le
  have h3 := firstFamilyB2A2C3X_pos.le
  have hC1 := b1A2SmoothTransitionDerivBound_nonneg
  have hC2 := b1A2SmoothTransitionSecondDerivBound_nonneg
  have hC3 := b1A2SmoothTransitionThirdDerivBound_nonneg
  positivity

/-- Pure-outer third residual estimate on the physical B2A2 annulus. -/
theorem norm_b2A2LowDyadicShell_third_outer_le_of_mem_annulus {μ : ℝ}
    (hμ : 0 < μ) {j : ℕ} {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖partialX (partialX (partialX (b2A2LowDyadicShell μ j))) x y‖ ≤
      Real.pi ^ 3 * b2A2LowOuterThirdConstant * ((2 : ℝ) ^ j) ^ 3 := by
  rw [b2A2LowDyadicShell_third_outer hμ j]
  have hC1 := firstFamilyB2A2C1_pos.le
  have hC2X := firstFamilyB2A2C2X_pos.le
  have hC3X := firstFamilyB2A2C3X_pos.le
  have hT1 := b1A2SmoothTransitionDerivBound_nonneg
  have hT2 := b1A2SmoothTransitionSecondDerivBound_nonneg
  have hT3 := b1A2SmoothTransitionThirdDerivBound_nonneg
  have hD1 := norm_periodicB2A2CoefficientDx_le_of_annulus hμ hx hy hm
  have hD2 := norm_periodicB2A2CoefficientDxx_le_of_annulus hμ hx hy hm
  have hD3 := norm_periodicB2A2CoefficientDxxx_le_of_annulus hμ hx hy hm
  have hM := norm_periodicB2A2Coefficient_le_one hμ x y
  have hχ0 : ‖b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y‖ ≤ 2 := by
    calc
      _ ≤ ‖b1A2LowDyadicCutoff j x y‖ + ‖b1A2LowDyadicCutoff (j + 1) x y‖ :=
        norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_b1A2LowDyadicCutoff_le_one j x y)
        (norm_b1A2LowDyadicCutoff_le_one (j + 1) x y)
      _ = 2 := by norm_num
  have hχ1 := norm_partialX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
    b1A2SmoothTransitionDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le j hm
  have hχ2 := norm_partialXX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
    b1A2SmoothTransitionDerivBound_nonneg b1A2SmoothTransitionSecondDerivBound_nonneg
    abs_deriv_b1A2SmoothTransition_le abs_iteratedDeriv_two_smoothTransition_le j hm
  have hχ3 := norm_partialXXX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
    b1A2SmoothTransitionDerivBound_nonneg b1A2SmoothTransitionSecondDerivBound_nonneg
    b1A2SmoothTransitionThirdDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le
    abs_iteratedDeriv_two_smoothTransition_le abs_iteratedDeriv_three_smoothTransition_le j hm
  have h0 : ‖periodicB2A2CoefficientDxxx μ x y *
      (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)‖ ≤
      1024 * Real.pi ^ 3 * firstFamilyB2A2C3X * ((2 : ℝ) ^ j) ^ 3 := by
    rw [norm_mul]
    calc
      _ ≤ (512 * Real.pi ^ 3 * firstFamilyB2A2C3X * ((2 : ℝ) ^ j) ^ 3) * 2 :=
        mul_le_mul hD3 hχ0 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h1 : ‖3 * periodicB2A2CoefficientDxx μ x y *
      partialX (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v) x y‖ ≤
      2304 * Real.sqrt 3 * Real.pi ^ 3 * firstFamilyB2A2C2X *
        b1A2SmoothTransitionDerivBound * ((2 : ℝ) ^ j) ^ 3 := by
    rw [norm_mul, norm_mul, norm_ofNat]
    calc
      _ ≤ 3 * (64 * Real.pi ^ 2 * firstFamilyB2A2C2X * ((2 : ℝ) ^ j) ^ 2) *
          (12 * Real.sqrt 3 * Real.pi * b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j) := by
        gcongr
      _ = _ := by ring
  have h2 : ‖3 * periodicB2A2CoefficientDx μ x y *
      partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v)) x y‖ ≤
      120 * Real.pi ^ 3 * firstFamilyB2A2C1 *
        (48 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
        ((2 : ℝ) ^ j) ^ 3 := by
    rw [norm_mul, norm_mul, norm_ofNat]
    calc
      _ ≤ 3 * (8 * Real.pi * firstFamilyB2A2C1 * (2 : ℝ) ^ j) *
          (5 * (48 * b1A2SmoothTransitionSecondDerivBound +
            16 * b1A2SmoothTransitionDerivBound) * Real.pi ^ 2 * (4 : ℝ) ^ j) := by
        gcongr
      _ = _ := by rw [four_pow_eq_two_pow_sq j]; ring
  have h3 : ‖periodicB2A2Coefficient μ x y *
      partialX (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v))) x y‖ ≤
      9 * Real.sqrt 3 * Real.pi ^ 3 *
        (192 * b1A2SmoothTransitionThirdDerivBound +
          192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
        ((2 : ℝ) ^ j) ^ 3 := by
    rw [norm_mul]
    calc
      _ ≤ 1 * (9 * (192 * b1A2SmoothTransitionThirdDerivBound +
          192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
          Real.sqrt 3 * Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3) :=
        mul_le_mul hM hχ3 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  let A := periodicB2A2CoefficientDxxx μ x y *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)
  let B := 3 * periodicB2A2CoefficientDxx μ x y *
    partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y
  let C := 3 * periodicB2A2CoefficientDx μ x y *
    partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y
  let D := periodicB2A2Coefficient μ x y *
    partialX (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) x y
  change ‖A + B + C + D‖ ≤ _
  calc
    _ ≤ ‖A + B + C‖ + ‖D‖ := norm_add_le _ _
    _ ≤ (‖A + B‖ + ‖C‖) + ‖D‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖A‖ + ‖B‖ + ‖C‖) + ‖D‖ :=
      add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ _ := by
      dsimp [A, B, C, D] at *
      unfold b2A2LowOuterThirdConstant
      linarith

/-- Fixed mass-independent pure-inner third-shell numerator, before `π³`. -/
noncomputable def b2A2LowInnerThirdConstant : ℝ :=
  1024 * firstFamilyB2A2C3Y +
    2304 * Real.sqrt 3 * firstFamilyB2A2C2Y * b1A2SmoothTransitionDerivBound +
    120 * firstFamilyB2A2C1 *
      (48 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) +
    9 * Real.sqrt 3 *
      (192 * b1A2SmoothTransitionThirdDerivBound +
        192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound)

lemma b2A2LowInnerThirdConstant_nonneg : 0 ≤ b2A2LowInnerThirdConstant := by
  unfold b2A2LowInnerThirdConstant
  have h1 := firstFamilyB2A2C1_pos.le
  have h2 := firstFamilyB2A2C2Y_pos.le
  have h3 := firstFamilyB2A2C3Y_pos.le
  have hC1 := b1A2SmoothTransitionDerivBound_nonneg
  have hC2 := b1A2SmoothTransitionSecondDerivBound_nonneg
  have hC3 := b1A2SmoothTransitionThirdDerivBound_nonneg
  positivity

/-- Pure-inner third residual estimate on the physical B2A2 annulus. -/
theorem norm_b2A2LowDyadicShell_third_inner_le_of_mem_annulus {μ : ℝ}
    (hμ : 0 < μ) {j : ℕ} {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖partialY (partialY (partialY (b2A2LowDyadicShell μ j))) x y‖ ≤
      Real.pi ^ 3 * b2A2LowInnerThirdConstant * ((2 : ℝ) ^ j) ^ 3 := by
  rw [b2A2LowDyadicShell_third_inner hμ j]
  have hC1 := firstFamilyB2A2C1_pos.le
  have hC2Y := firstFamilyB2A2C2Y_pos.le
  have hC3Y := firstFamilyB2A2C3Y_pos.le
  have hT1 := b1A2SmoothTransitionDerivBound_nonneg
  have hT2 := b1A2SmoothTransitionSecondDerivBound_nonneg
  have hT3 := b1A2SmoothTransitionThirdDerivBound_nonneg
  have hD1 := norm_periodicB2A2CoefficientDy_le_of_annulus hμ hx hy hm
  have hD2 := norm_periodicB2A2CoefficientDyy_le_of_annulus hμ hx hy hm
  have hD3 := norm_periodicB2A2CoefficientDyyy_le_of_annulus hμ hx hy hm
  have hM := norm_periodicB2A2Coefficient_le_one hμ x y
  have hχ0 : ‖b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y‖ ≤ 2 := by
    calc
      _ ≤ ‖b1A2LowDyadicCutoff j x y‖ + ‖b1A2LowDyadicCutoff (j + 1) x y‖ :=
        norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_b1A2LowDyadicCutoff_le_one j x y)
        (norm_b1A2LowDyadicCutoff_le_one (j + 1) x y)
      _ = 2 := by norm_num
  have hχ1 : ‖partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y‖ ≤
      12 * Real.sqrt 3 * Real.pi * b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j := by
    rw [partialY_b1A2LowDyadicCutoff_sub_eq_partialX_swap]
    exact norm_partialX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
      b1A2SmoothTransitionDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le j
      (mem_b1A2LowModelZeroDyadicAnnulus_swap hm)
  have hχ2 := norm_partialYY_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
    b1A2SmoothTransitionDerivBound_nonneg b1A2SmoothTransitionSecondDerivBound_nonneg
    abs_deriv_b1A2SmoothTransition_le abs_iteratedDeriv_two_smoothTransition_le j hm
  have hχ3 := norm_partialYYY_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
    b1A2SmoothTransitionDerivBound_nonneg b1A2SmoothTransitionSecondDerivBound_nonneg
    b1A2SmoothTransitionThirdDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le
    abs_iteratedDeriv_two_smoothTransition_le abs_iteratedDeriv_three_smoothTransition_le j hm
  have h0 : ‖periodicB2A2CoefficientDyyy μ x y *
      (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)‖ ≤
      1024 * Real.pi ^ 3 * firstFamilyB2A2C3Y * ((2 : ℝ) ^ j) ^ 3 := by
    rw [norm_mul]
    calc
      _ ≤ (512 * Real.pi ^ 3 * firstFamilyB2A2C3Y * ((2 : ℝ) ^ j) ^ 3) * 2 :=
        mul_le_mul hD3 hχ0 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h1 : ‖3 * periodicB2A2CoefficientDyy μ x y *
      partialY (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v) x y‖ ≤
      2304 * Real.sqrt 3 * Real.pi ^ 3 * firstFamilyB2A2C2Y *
        b1A2SmoothTransitionDerivBound * ((2 : ℝ) ^ j) ^ 3 := by
    rw [norm_mul, norm_mul, norm_ofNat]
    calc
      _ ≤ 3 * (64 * Real.pi ^ 2 * firstFamilyB2A2C2Y * ((2 : ℝ) ^ j) ^ 2) *
          (12 * Real.sqrt 3 * Real.pi * b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j) := by
        gcongr
      _ = _ := by ring
  have h2 : ‖3 * periodicB2A2CoefficientDy μ x y *
      partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v)) x y‖ ≤
      120 * Real.pi ^ 3 * firstFamilyB2A2C1 *
        (48 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
        ((2 : ℝ) ^ j) ^ 3 := by
    rw [norm_mul, norm_mul, norm_ofNat]
    calc
      _ ≤ 3 * (8 * Real.pi * firstFamilyB2A2C1 * (2 : ℝ) ^ j) *
          (5 * (48 * b1A2SmoothTransitionSecondDerivBound +
            16 * b1A2SmoothTransitionDerivBound) * Real.pi ^ 2 * (4 : ℝ) ^ j) := by
        gcongr
      _ = _ := by rw [four_pow_eq_two_pow_sq j]; ring
  have h3 : ‖periodicB2A2Coefficient μ x y *
      partialY (partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v))) x y‖ ≤
      9 * Real.sqrt 3 * Real.pi ^ 3 *
        (192 * b1A2SmoothTransitionThirdDerivBound +
          192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
        ((2 : ℝ) ^ j) ^ 3 := by
    rw [norm_mul]
    calc
      _ ≤ 1 * (9 * (192 * b1A2SmoothTransitionThirdDerivBound +
          192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
          Real.sqrt 3 * Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3) :=
        mul_le_mul hM hχ3 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  let A := periodicB2A2CoefficientDyyy μ x y *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)
  let B := 3 * periodicB2A2CoefficientDyy μ x y *
    partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y
  let C := 3 * periodicB2A2CoefficientDy μ x y *
    partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y
  let D := periodicB2A2Coefficient μ x y *
    partialY (partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) x y
  change ‖A + B + C + D‖ ≤ _
  calc
    _ ≤ ‖A + B + C‖ + ‖D‖ := norm_add_le _ _
    _ ≤ (‖A + B‖ + ‖C‖) + ‖D‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖A‖ + ‖B‖ + ‖C‖) + ‖D‖ :=
      add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ _ := by
      dsimp [A, B, C, D] at *
      unfold b2A2LowInnerThirdConstant
      linarith

/-- Global pure-outer third residual bound, including the zero off-annulus case. -/
theorem norm_b2A2LowDyadicShell_third_outer_le {μ : ℝ} (hμ : 0 < μ)
    {j : ℕ} {x y : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    ‖partialX (partialX (partialX (b2A2LowDyadicShell μ j))) x y‖ ≤
      Real.pi ^ 3 * b2A2LowOuterThirdConstant * ((2 : ℝ) ^ j) ^ 3 := by
  by_cases hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · exact norm_b2A2LowDyadicShell_third_outer_le_of_mem_annulus hμ hx hy hm
  · rw [(b2A2LowDyadicShell_third_support μ j hm).1, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) b2A2LowOuterThirdConstant_nonneg)
      (by positivity)

/-- Global pure-inner third residual bound, including the zero off-annulus case. -/
theorem norm_b2A2LowDyadicShell_third_inner_le {μ : ℝ} (hμ : 0 < μ)
    {j : ℕ} {x y : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    ‖partialY (partialY (partialY (b2A2LowDyadicShell μ j))) x y‖ ≤
      Real.pi ^ 3 * b2A2LowInnerThirdConstant * ((2 : ℝ) ^ j) ^ 3 := by
  by_cases hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · exact norm_b2A2LowDyadicShell_third_inner_le_of_mem_annulus hμ hx hy hm
  · rw [(b2A2LowDyadicShell_third_support μ j hm).2, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) b2A2LowInnerThirdConstant_nonneg)
      (by positivity)

/-- The period-`L1` outer third residual has exactly the physical `2^j` scale. -/
theorem periodicL1Norm_b2A2LowDyadicShell_third_outer_le {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (partialX (partialX (partialX (b2A2LowDyadicShell μ j)))) ≤
      Real.pi ^ 3 * b2A2LowOuterThirdConstant * (2 : ℝ) ^ j := by
  let C : ℝ := Real.pi ^ 3 * b2A2LowOuterThirdConstant * ((2 : ℝ) ^ j) ^ 3
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hp := smoothPeriodicLow_b2A2LowDyadicShell hμ j
  have h1 := contDiff_partialX hp.smooth
  have h2 := contDiff_partialX h1
  have hp1x := periodicX_partialX (hp.smooth.differentiable (by simp)) hp.periodic_x
  have hp1y := periodicY_partialX (hp.smooth.differentiable (by simp)) hp.periodic_y
  have hp2x := periodicX_partialX (h1.differentiable (by simp)) hp1x
  have hp2y := periodicY_partialX (h1.differentiable (by simp)) hp1y
  have hp3x := periodicX_partialX (h2.differentiable (by simp)) hp2x
  have hp3y := periodicY_partialX (h2.differentiable (by simp)) hp2y
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := partialX (partialX (partialX (b2A2LowDyadicShell μ j))))
    hp3x hp3y (b1A2LowCoreAreaRadius_pos j).le (b1A2LowCoreAreaRadius_le_half j)
    (fun _ _ hx hxc => eq_zero_of_radius_le_x_of_zero_off_annulus _ j
      (fun hz => (b2A2LowDyadicShell_third_support μ j hz).1) hx hxc)
    (fun _ _ hy hyc => eq_zero_of_radius_le_y_of_zero_off_annulus _ j
      (fun hz => (b2A2LowDyadicShell_third_support μ j hz).1) hy hyc)
    (fun _ _ hx hy => norm_b2A2LowDyadicShell_third_outer_le hμ
      (hx.trans (b1A2LowCoreAreaRadius_le_half j))
      (hy.trans (b1A2LowCoreAreaRadius_le_half j)))
  calc
    _ ≤ 4 * C * r ^ 2 := h
    _ = Real.pi ^ 3 * b2A2LowOuterThirdConstant * (2 : ℝ) ^ j := by
      dsimp [C, r, b1A2LowCoreAreaRadius]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [hq]
      <;> ring

/-- The period-`L1` inner third residual has the same physical scale. -/
theorem periodicL1Norm_b2A2LowDyadicShell_third_inner_le {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (partialY (partialY (partialY (b2A2LowDyadicShell μ j)))) ≤
      Real.pi ^ 3 * b2A2LowInnerThirdConstant * (2 : ℝ) ^ j := by
  let C : ℝ := Real.pi ^ 3 * b2A2LowInnerThirdConstant * ((2 : ℝ) ^ j) ^ 3
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hp := smoothPeriodicLow_b2A2LowDyadicShell hμ j
  have h1 := contDiff_partialY hp.smooth
  have h2 := contDiff_partialY h1
  have hp1x := periodicX_partialY (hp.smooth.differentiable (by simp)) hp.periodic_x
  have hp1y := periodicY_partialY (hp.smooth.differentiable (by simp)) hp.periodic_y
  have hp2x := periodicX_partialY (h1.differentiable (by simp)) hp1x
  have hp2y := periodicY_partialY (h1.differentiable (by simp)) hp1y
  have hp3x := periodicX_partialY (h2.differentiable (by simp)) hp2x
  have hp3y := periodicY_partialY (h2.differentiable (by simp)) hp2y
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := partialY (partialY (partialY (b2A2LowDyadicShell μ j))))
    hp3x hp3y (b1A2LowCoreAreaRadius_pos j).le (b1A2LowCoreAreaRadius_le_half j)
    (fun _ _ hx hxc => eq_zero_of_radius_le_x_of_zero_off_annulus _ j
      (fun hz => (b2A2LowDyadicShell_third_support μ j hz).2) hx hxc)
    (fun _ _ hy hyc => eq_zero_of_radius_le_y_of_zero_off_annulus _ j
      (fun hz => (b2A2LowDyadicShell_third_support μ j hz).2) hy hyc)
    (fun _ _ hx hy => norm_b2A2LowDyadicShell_third_inner_le hμ
      (hx.trans (b1A2LowCoreAreaRadius_le_half j))
      (hy.trans (b1A2LowCoreAreaRadius_le_half j)))
  calc
    _ ≤ 4 * C * r ^ 2 := h
    _ = Real.pi ^ 3 * b2A2LowInnerThirdConstant * (2 : ℝ) ^ j := by
      dsimp [C, r, b1A2LowCoreAreaRadius]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [hq]
      <;> ring

/-- Normalized pure-outer Fourier estimate for an actual B2A2 shell. -/
theorem norm_periodicKernel2_b2A2LowDyadicShell_outer_le {μ R : ℝ}
    (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 0 ≠ 0) (hscale : R ≤ |(n 0 : ℝ)|) :
    ‖periodicKernel2 (b2A2LowDyadicShell μ j) n‖ ≤
      (Real.pi ^ 3 * b2A2LowOuterThirdConstant) * (2 : ℝ) ^ j / R ^ 3 := by
  have hp := smoothPeriodicLow_b2A2LowDyadicShell hμ j
  rw [periodicKernel2_third_outer_of_smoothPeriodicLow hp n hn,
    norm_div, norm_pow, norm_fourier_denominator]
  have hnum := (norm_periodicKernel2_le_periodicL1Norm
    (contDiff_partialX (contDiff_partialX (contDiff_partialX hp.smooth))).continuous n).trans
    (periodicL1Norm_b2A2LowDyadicShell_third_outer_le hμ j)
  calc
    _ ≤ (Real.pi ^ 3 * b2A2LowOuterThirdConstant * (2 : ℝ) ^ j) /
        (2 * Real.pi * |(n 0 : ℝ)|) ^ 3 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (Real.pi ^ 3 * b2A2LowOuterThirdConstant * (2 : ℝ) ^ j) /
        (2 * Real.pi * R) ^ 3 := by
      apply div_le_div_of_nonneg_left
      · exact mul_nonneg (mul_nonneg (by positivity) b2A2LowOuterThirdConstant_nonneg)
          (by positivity)
      · exact pow_pos (mul_pos (by positivity) hR) 3
      · exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hscale (by positivity)) 3
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left
      · exact mul_nonneg (mul_nonneg (by positivity) b2A2LowOuterThirdConstant_nonneg)
          (by positivity)
      · exact pow_pos hR 3
      · exact pow_le_pow_left₀ hR.le (by nlinarith [Real.pi_gt_three, hR]) 3

/-- Normalized pure-inner Fourier estimate for an actual B2A2 shell. -/
theorem norm_periodicKernel2_b2A2LowDyadicShell_inner_le {μ R : ℝ}
    (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 1 ≠ 0) (hscale : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (b2A2LowDyadicShell μ j) n‖ ≤
      (Real.pi ^ 3 * b2A2LowInnerThirdConstant) * (2 : ℝ) ^ j / R ^ 3 := by
  have hp := smoothPeriodicLow_b2A2LowDyadicShell hμ j
  rw [periodicKernel2_third_inner_of_smoothPeriodicLow hp n hn,
    norm_div, norm_pow, norm_fourier_denominator]
  have hnum := (norm_periodicKernel2_le_periodicL1Norm
    (contDiff_partialY (contDiff_partialY (contDiff_partialY hp.smooth))).continuous n).trans
    (periodicL1Norm_b2A2LowDyadicShell_third_inner_le hμ j)
  calc
    _ ≤ (Real.pi ^ 3 * b2A2LowInnerThirdConstant * (2 : ℝ) ^ j) /
        (2 * Real.pi * |(n 1 : ℝ)|) ^ 3 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (Real.pi ^ 3 * b2A2LowInnerThirdConstant * (2 : ℝ) ^ j) /
        (2 * Real.pi * R) ^ 3 := by
      apply div_le_div_of_nonneg_left
      · exact mul_nonneg (mul_nonneg (by positivity) b2A2LowInnerThirdConstant_nonneg)
          (by positivity)
      · exact pow_pos (mul_pos (by positivity) hR) 3
      · exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hscale (by positivity)) 3
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left
      · exact mul_nonneg (mul_nonneg (by positivity) b2A2LowInnerThirdConstant_nonneg)
          (by positivity)
      · exact pow_pos hR 3
      · exact pow_le_pow_left₀ hR.le (by nlinarith [Real.pi_gt_three, hR]) 3

lemma norm_b2A2LowDyadicCore_le_one {μ : ℝ} (hμ : 0 < μ) (N : ℕ) (x y : ℝ) :
    ‖b2A2LowDyadicCore μ N x y‖ ≤ 1 := by
  rw [b2A2LowDyadicCore, norm_mul]
  calc
    _ ≤ 1 * 1 := mul_le_mul (norm_periodicB2A2Coefficient_le_one hμ x y)
      (norm_b1A2LowDyadicCutoff_le_one N x y) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma b2A2LowDyadicCore_eq_zero_of_radius_le_x {μ : ℝ} {N : ℕ} {x y : ℝ}
    (hr : b1A2LowCoreAreaRadius N ≤ |x|) (hx : |x| ≤ 1 / 2) :
    b2A2LowDyadicCore μ N x y = 0 := by
  by_cases hc : b1A2LowDyadicCutoffReal N x y = 0
  · simp [b2A2LowDyadicCore, b1A2LowDyadicCutoff, hc]
  · exact False.elim ((not_lt_of_ge hr)
      (abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero hx hc))

lemma b2A2LowDyadicCore_eq_zero_of_radius_le_y {μ : ℝ} {N : ℕ} {x y : ℝ}
    (hr : b1A2LowCoreAreaRadius N ≤ |y|) (hy : |y| ≤ 1 / 2) :
    b2A2LowDyadicCore μ N x y = 0 := by
  by_cases hc : b1A2LowDyadicCutoffReal N x y = 0
  · simp [b2A2LowDyadicCore, b1A2LowDyadicCutoff, hc]
  · exact False.elim ((not_lt_of_ge hr)
      (abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero_y hy hc))

/-- Area estimate for every coefficient of the literal B2A2 central core. -/
theorem norm_periodicKernel2_b2A2LowDyadicCore_le {μ : ℝ} (hμ : 0 < μ)
    (N : ℕ) (n : TwoIndex) :
    ‖periodicKernel2 (b2A2LowDyadicCore μ N) n‖ ≤ 1 / ((2 : ℝ) ^ N) ^ 2 := by
  have hr : 0 ≤ b1A2LowCoreAreaRadius N := (b1A2LowCoreAreaRadius_pos N).le
  have h := norm_periodicKernel2_le_four_mul_of_centered_support
    (m := b2A2LowDyadicCore μ N)
    (smoothPeriodicLow_b2A2LowDyadicCore hμ N).periodic_x
    (smoothPeriodicLow_b2A2LowDyadicCore hμ N).periodic_y
    hr (b1A2LowCoreAreaRadius_le_half N)
    (fun _ _ hx hxc => b2A2LowDyadicCore_eq_zero_of_radius_le_x hx hxc)
    (fun _ _ hy hyc => b2A2LowDyadicCore_eq_zero_of_radius_le_y hy hyc)
    (fun _ _ _ _ => norm_b2A2LowDyadicCore_le_one hμ N _ _) n
  calc
    _ ≤ 4 * 1 * (b1A2LowCoreAreaRadius N) ^ 2 := h
    _ = 1 / ((2 : ℝ) ^ N) ^ 2 := by
      unfold b1A2LowCoreAreaRadius
      field_simp [pow_ne_zero 2 (show (2 : ℝ) ≠ 0 by norm_num)]
      <;> ring

/-- Cubic phase estimate for the actual B2A2 central core. -/
theorem norm_periodicKernel2_b2A2LowDyadicCore_sub_le {μ : ℝ} (hμ : 0 < μ)
    (N : ℕ) (n n' : TwoIndex) :
    ‖periodicKernel2 (b2A2LowDyadicCore μ N) n -
      periodicKernel2 (b2A2LowDyadicCore μ N) n'‖ ≤
      4 * Real.pi * dist n n' / ((2 : ℝ) ^ N) ^ 3 := by
  let r := b1A2LowCoreAreaRadius N
  let C := 8 * Real.pi * r * dist n n'
  have hr : 0 ≤ r := (b1A2LowCoreAreaRadius_pos N).le
  have hbound := norm_periodicKernel2_le_four_mul_of_centered_support
    (m := fun x y => (periodicPhasePair (n - n') x y - 1) *
      b2A2LowDyadicCore μ N x y)
    (by
      intro y x
      dsimp only
      rw [show periodicPhasePair (n - n') (x + 1) y = periodicPhasePair (n - n') x y from
        periodic_phasePair_x (n - n') y x,
        show b2A2LowDyadicCore μ N (x + 1) y = b2A2LowDyadicCore μ N x y from
          (smoothPeriodicLow_b2A2LowDyadicCore hμ N).periodic_x y x])
    (by
      intro x y
      dsimp only
      rw [show periodicPhasePair (n - n') x (y + 1) = periodicPhasePair (n - n') x y from
        periodic_phasePair_y (n - n') x y,
        show b2A2LowDyadicCore μ N x (y + 1) = b2A2LowDyadicCore μ N x y from
          (smoothPeriodicLow_b2A2LowDyadicCore hμ N).periodic_y x y])
    hr (b1A2LowCoreAreaRadius_le_half N)
    (by
      intro x y hx hxc
      rw [b2A2LowDyadicCore_eq_zero_of_radius_le_x hx hxc, mul_zero])
    (by
      intro x y hy hyc
      rw [b2A2LowDyadicCore_eq_zero_of_radius_le_y hy hyc, mul_zero])
    (C := C)
    (by
      intro x y hx hy
      have hp := norm_periodicPhasePair_sub_one_le n n' hr hx hy
      have hc := (norm_b2A2LowDyadicCore_le_one hμ N x y).trans (by norm_num : (1 : ℝ) ≤ 2)
      calc
        _ = ‖periodicPhasePair (n - n') x y - 1‖ * ‖b2A2LowDyadicCore μ N x y‖ :=
          norm_mul _ _
        _ ≤ (4 * Real.pi * r * dist n n') * 2 := by
          apply mul_le_mul hp hc (norm_nonneg _) (by positivity)
        _ = C := by dsimp [C]; ring)
    n'
  have hid := periodicKernel2_sub_eq_phasePerturbed_of_continuous
    (smoothPeriodicLow_b2A2LowDyadicCore hμ N).smooth.continuous n n'
  rw [← hid]
  calc
    _ ≤ 4 * C * r ^ 2 := hbound
    _ = 4 * Real.pi * dist n n' / ((2 : ℝ) ^ N) ^ 3 := by
      dsimp [C, r, b1A2LowCoreAreaRadius]
      have hq : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      <;> ring

/-- Common constant for either pure third channel. -/
noncomputable def b2A2LowSpatialShellConstant : ℝ :=
  Real.pi ^ 3 * (b2A2LowOuterThirdConstant + b2A2LowInnerThirdConstant)

lemma b2A2LowSpatialShellConstant_nonneg : 0 ≤ b2A2LowSpatialShellConstant := by
  unfold b2A2LowSpatialShellConstant
  exact mul_nonneg (by positivity)
    (add_nonneg b2A2LowOuterThirdConstant_nonneg b2A2LowInnerThirdConstant_nonneg)

lemma norm_periodicKernel2_b2A2LowDyadicShell_outer_common_le {μ R : ℝ}
    (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 0 ≠ 0) (hscale : R ≤ |(n 0 : ℝ)|) :
    ‖periodicKernel2 (b2A2LowDyadicShell μ j) n‖ ≤
      b2A2LowSpatialShellConstant * (2 : ℝ) ^ j / R ^ 3 := by
  apply (norm_periodicKernel2_b2A2LowDyadicShell_outer_le hμ hR j n hn hscale).trans
  have hfactor : 0 ≤ (2 : ℝ) ^ j / R ^ 3 := by positivity
  have hc : Real.pi ^ 3 * b2A2LowOuterThirdConstant ≤ b2A2LowSpatialShellConstant := by
    unfold b2A2LowSpatialShellConstant
    have hi := b2A2LowInnerThirdConstant_nonneg
    have ho := b2A2LowOuterThirdConstant_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ Real.pi ^ 3 by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hc hfactor
  convert hmul using 1 <;> ring

lemma norm_periodicKernel2_b2A2LowDyadicShell_inner_common_le {μ R : ℝ}
    (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 1 ≠ 0) (hscale : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (b2A2LowDyadicShell μ j) n‖ ≤
      b2A2LowSpatialShellConstant * (2 : ℝ) ^ j / R ^ 3 := by
  apply (norm_periodicKernel2_b2A2LowDyadicShell_inner_le hμ hR j n hn hscale).trans
  have hfactor : 0 ≤ (2 : ℝ) ^ j / R ^ 3 := by positivity
  have hc : Real.pi ^ 3 * b2A2LowInnerThirdConstant ≤ b2A2LowSpatialShellConstant := by
    unfold b2A2LowSpatialShellConstant
    have ho := b2A2LowOuterThirdConstant_nonneg
    have hi := b2A2LowInnerThirdConstant_nonneg
    nlinarith [mul_le_mul_of_nonneg_left ho (show (0 : ℝ) ≤ Real.pi ^ 3 by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hc hfactor
  convert hmul using 1 <;> ring

/-- No-log size assembled from arbitrary normalized B2A2 shell bounds. -/
theorem norm_periodicKernel2_b2A2LowSymbol_of_shell_bound {μ R C : ℝ}
    (hμ : 0 < μ) (hR : 1 ≤ R) (hC : 0 ≤ C) (n : TwoIndex)
    (hshell : ∀ j, ‖periodicKernel2 (b2A2LowDyadicShell μ j) n‖ ≤
      C * (2 : ℝ) ^ j / R ^ 3) :
    ‖periodicKernel2 (b2A2LowSymbol μ) n‖ ≤ 3 * (C + 2) / R ^ 2 := by
  have hR0 : 0 < R := by linarith
  obtain ⟨N, hRN, hNR⟩ := exists_nat_two_pow_spatial_scale
    (R := R) (by linarith : (1 / 2 : ℝ) ≤ R)
  rw [periodicKernel2_b2A2Low_dyadic_telescope hμ N n]
  apply norm_dyadic_shells_add_core_le_three
    (a := fun j => periodicKernel2 (b2A2LowDyadicShell μ j) n)
    (z := periodicKernel2 (b2A2LowDyadicCore μ N) n)
    (C := C + 2) hR0 (by positivity) hRN hNR
  · intro j hj
    apply (hshell j).trans
    have hpow : 0 ≤ (2 : ℝ) ^ j / R ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_right (show C ≤ C + 2 by linarith) hpow
    convert hmul using 1 <;> ring
  · apply (norm_periodicKernel2_b2A2LowDyadicCore_le hμ N n).trans
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- No-log quarter-Hölder difference assembled from normalized shell bounds. -/
theorem norm_periodicKernel2_b2A2LowSymbol_sub_of_shell_bound
    {μ R C : ℝ} (hμ : 0 < μ) (hR : 1 ≤ R) (hC : 0 ≤ C)
    {δ : ℝ} (hδ : 1 ≤ δ) (n n' : TwoIndex)
    (hshell : ∀ j, ‖periodicKernel2 (b2A2LowDyadicShell μ j) n -
      periodicKernel2 (b2A2LowDyadicShell μ j) n'‖ ≤
        (2 * C) * (2 : ℝ) ^ j / R ^ 3)
    (hd : dist n n' = δ) :
    ‖periodicKernel2 (b2A2LowSymbol μ) n - periodicKernel2 (b2A2LowSymbol μ) n'‖ ≤
      (4 * C + 4 * Real.pi) * (δ / R) ^ ((4 : ℝ)⁻¹) / R ^ 2 := by
  let a : ℕ → ℂ := fun j => periodicKernel2 (b2A2LowDyadicShell μ j) n -
    periodicKernel2 (b2A2LowDyadicShell μ j) n'
  let z : ℕ → ℂ := fun N => periodicKernel2 (b2A2LowDyadicCore μ N) n -
    periodicKernel2 (b2A2LowDyadicCore μ N) n'
  obtain ⟨N, hN⟩ := exists_dyadic_shells_add_core_le_quarter_holder
    (a := a) (z := z) (R := R) (δ := δ) (C := 2 * C) (D := 4 * Real.pi)
    hR hδ (mul_nonneg (by norm_num) hC) (by positivity)
    (fun j => hshell j)
    (by
      intro M
      simpa only [z, hd] using norm_periodicKernel2_b2A2LowDyadicCore_sub_le hμ M n n')
  have ht := periodicKernel2_b2A2Low_dyadic_telescope hμ N n
  have ht' := periodicKernel2_b2A2Low_dyadic_telescope hμ N n'
  rw [ht, ht']
  have hid :
      (∑ j ∈ Finset.range N, periodicKernel2 (b2A2LowDyadicShell μ j) n) +
          periodicKernel2 (b2A2LowDyadicCore μ N) n -
        ((∑ j ∈ Finset.range N, periodicKernel2 (b2A2LowDyadicShell μ j) n') +
          periodicKernel2 (b2A2LowDyadicCore μ N) n') =
      (∑ j ∈ Finset.range N, a j) + z N := by
    dsimp [a, z]
    rw [Finset.sum_sub_distrib]
    ring
  rw [hid]
  have hR0 : 0 < R := by linarith
  have hδ0 : 0 < δ := by linarith
  calc
    _ ≤ (2 * (2 * C) + 4 * Real.pi) * δ ^ ((4 : ℝ)⁻¹) /
        (R ^ ((4 : ℝ)⁻¹)) ^ 9 := hN
    _ = (4 * C + 4 * Real.pi) * δ ^ ((4 : ℝ)⁻¹) /
        (R ^ ((4 : ℝ)⁻¹)) ^ 9 := by ring
    _ = _ := quarter_holder_shape hR0 hδ0

/-- Pure-outer size of the exact low B2A2 coefficient at scale `R`. -/
theorem norm_periodicKernel2_b2A2LowSymbol_outer_le {μ R : ℝ}
    (hμ : 0 < μ) (hR : 1 ≤ R) (n : TwoIndex)
    (hn : n 0 ≠ 0) (hscale : R ≤ |(n 0 : ℝ)|) :
    ‖periodicKernel2 (b2A2LowSymbol μ) n‖ ≤
      3 * (b2A2LowSpatialShellConstant + 2) / R ^ 2 :=
  norm_periodicKernel2_b2A2LowSymbol_of_shell_bound hμ hR
    b2A2LowSpatialShellConstant_nonneg n
    (fun j => norm_periodicKernel2_b2A2LowDyadicShell_outer_common_le
      hμ (by linarith) j n hn hscale)

/-- Pure-inner size of the exact low B2A2 coefficient at scale `R`. -/
theorem norm_periodicKernel2_b2A2LowSymbol_inner_le {μ R : ℝ}
    (hμ : 0 < μ) (hR : 1 ≤ R) (n : TwoIndex)
    (hn : n 1 ≠ 0) (hscale : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (b2A2LowSymbol μ) n‖ ≤
      3 * (b2A2LowSpatialShellConstant + 2) / R ^ 2 :=
  norm_periodicKernel2_b2A2LowSymbol_of_shell_bound hμ hR
    b2A2LowSpatialShellConstant_nonneg n
    (fun j => norm_periodicKernel2_b2A2LowDyadicShell_inner_common_le
      hμ (by linarith) j n hn hscale)

/-- Mass-uniform size for every nonzero coefficient of the literal low B2A2 kernel. -/
theorem norm_periodicKernel2_b2A2LowSymbol_ne_zero_le {μ : ℝ}
    (hμ : 0 < μ) {n : TwoIndex} (hn : n ≠ 0) :
    ‖periodicKernel2 (b2A2LowSymbol μ) n‖ ≤
      3 * (b2A2LowSpatialShellConstant + 2) / (dist n 0) ^ 2 := by
  let R := dist n 0
  have hR1 : 1 ≤ R := one_le_twoIndex_dist hn
  have hR0 : 0 < R := by dsimp [R]; positivity
  obtain ⟨⟨i, hi⟩, hall⟩ := (dist_pi_eq_iff hR0).mp (rfl : dist n 0 = R)
  have hcoord : dist (n i) ((0 : TwoIndex) i) = R := hi
  have habs : |(n i : ℝ)| = R := by
    simpa [Int.norm_eq_abs] using hcoord
  have hn_i : n i ≠ 0 := by
    intro hz
    rw [hz] at habs
    norm_num at habs
    linarith
  have hscale : R ≤ |(n i : ℝ)| := le_of_eq habs.symm
  fin_cases i
  · exact norm_periodicKernel2_b2A2LowSymbol_outer_le hμ hR1 n hn_i hscale
  · exact norm_periodicKernel2_b2A2LowSymbol_inner_le hμ hR1 n hn_i hscale

/-- Non-straddling spatial difference for the exact low B2A2 kernel. -/
theorem norm_periodicKernel2_b2A2LowSymbol_sub_nonStraddling {μ : ℝ}
    (hμ : 0 < μ) {n n' : TwoIndex} (hn : n ≠ 0)
    (hsep : 2 * dist n n' ≤ dist n 0) :
    ‖periodicKernel2 (b2A2LowSymbol μ) n - periodicKernel2 (b2A2LowSymbol μ) n'‖ ≤
      (32 * b2A2LowSpatialShellConstant + 32 * Real.pi) *
        (dist n n' / dist n 0) ^ ((4 : ℝ)⁻¹) / (dist n 0) ^ 2 := by
  by_cases hnn' : n = n'
  · subst n'
    simp only [sub_self, norm_zero, dist_self, zero_div]
    have hC := b2A2LowSpatialShellConstant_nonneg
    have hR : 0 < dist n 0 := dist_pos.mpr hn
    positivity
  let R : ℝ := dist n 0
  let δ : ℝ := dist n n'
  have hR1 : 1 ≤ R := one_le_twoIndex_dist hn
  have hδ1 : 1 ≤ δ := one_le_twoIndex_dist hnn'
  have hR0 : 0 < R := by dsimp [R]; positivity
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hsep' : 2 * δ ≤ R := hsep
  obtain ⟨⟨i, hi⟩, hall⟩ := (dist_pi_eq_iff hR0).mp (rfl : dist n 0 = R)
  have hcoord : dist (n i) ((0 : TwoIndex) i) = R := hi
  have habs : |(n i : ℝ)| = R := by
    simpa [Int.dist_eq, Int.norm_eq_abs] using hcoord
  have hn_i : n i ≠ 0 := by
    intro hz
    rw [hz] at habs
    norm_num at habs
    linarith
  have hnear : dist (n i) (n' i) ≤ δ := by
    calc
      _ ≤ dist n n' := dist_le_pi_dist n n' i
      _ = δ := rfl
  have htriangle := dist_triangle (n i) (n' i) ((0 : TwoIndex) i)
  rw [hcoord] at htriangle
  have hfar' : R / 2 ≤ dist (n' i) ((0 : TwoIndex) i) := by
    have hdist : dist (n' i) ((0 : TwoIndex) i) = |(n' i : ℝ)| := by
      simp [Int.dist_eq, Int.norm_eq_abs]
    rw [hdist]
    have habs' := habs
    rw [← habs'] at htriangle
    nlinarith
  have hn_i' : n' i ≠ 0 := by
    intro hz
    rw [hz] at hfar'
    norm_num at hfar'
    have : 0 < R / 2 := by positivity
    linarith
  have habs' : |(n' i : ℝ)| = dist (n' i) ((0 : TwoIndex) i) := by
    simp [Int.dist_eq, Int.norm_eq_abs]
  have hscale : R / 2 ≤ |(n i : ℝ)| := by
    rw [habs]
    linarith
  have hscale' : R / 2 ≤ |(n' i : ℝ)| := by
    rw [habs']
    exact hfar'
  have hS1 : 1 ≤ R / 2 := by linarith
  have hmain (C : ℝ) (hC : 0 ≤ C)
      (hbound : ‖periodicKernel2 (b2A2LowSymbol μ) n -
        periodicKernel2 (b2A2LowSymbol μ) n'‖ ≤
          (4 * C + 4 * Real.pi) * (δ / (R / 2)) ^ ((4 : ℝ)⁻¹) / (R / 2) ^ 2) :
      ‖periodicKernel2 (b2A2LowSymbol μ) n - periodicKernel2 (b2A2LowSymbol μ) n'‖ ≤
        (32 * C + 32 * Real.pi) * (δ / R) ^ ((4 : ℝ)⁻¹) / R ^ 2 := by
    have hh := quarter_holder_half_scale (R := R) (δ := δ) (A := 4 * C + 4 * Real.pi)
      hR0 hδ0 (by positivity)
    have hc : 8 * (4 * C + 4 * Real.pi) = 32 * C + 32 * Real.pi := by ring
    rw [hc] at hh
    exact hbound.trans hh
  have hshell (j : ℕ) :
      ‖periodicKernel2 (b2A2LowDyadicShell μ j) n -
        periodicKernel2 (b2A2LowDyadicShell μ j) n'‖ ≤
        (2 * b2A2LowSpatialShellConstant) * (2 : ℝ) ^ j / (R / 2) ^ 3 := by
    fin_cases i
    · calc
        _ ≤ ‖periodicKernel2 (b2A2LowDyadicShell μ j) n‖ +
            ‖periodicKernel2 (b2A2LowDyadicShell μ j) n'‖ := norm_sub_le _ _
        _ ≤ b2A2LowSpatialShellConstant * (2 : ℝ) ^ j / (R / 2) ^ 3 +
            b2A2LowSpatialShellConstant * (2 : ℝ) ^ j / (R / 2) ^ 3 :=
          add_le_add
            (norm_periodicKernel2_b2A2LowDyadicShell_outer_common_le hμ (by positivity)
              j n hn_i hscale)
            (norm_periodicKernel2_b2A2LowDyadicShell_outer_common_le hμ (by positivity)
              j n' hn_i' hscale')
        _ = _ := by ring
    · calc
        _ ≤ ‖periodicKernel2 (b2A2LowDyadicShell μ j) n‖ +
            ‖periodicKernel2 (b2A2LowDyadicShell μ j) n'‖ := norm_sub_le _ _
        _ ≤ b2A2LowSpatialShellConstant * (2 : ℝ) ^ j / (R / 2) ^ 3 +
            b2A2LowSpatialShellConstant * (2 : ℝ) ^ j / (R / 2) ^ 3 :=
          add_le_add
            (norm_periodicKernel2_b2A2LowDyadicShell_inner_common_le hμ (by positivity)
              j n hn_i hscale)
            (norm_periodicKernel2_b2A2LowDyadicShell_inner_common_le hμ (by positivity)
              j n' hn_i' hscale')
        _ = _ := by ring
  have hbound := norm_periodicKernel2_b2A2LowSymbol_sub_of_shell_bound
    hμ hS1 b2A2LowSpatialShellConstant_nonneg hδ1 n n' hshell rfl
  exact hmain b2A2LowSpatialShellConstant b2A2LowSpatialShellConstant_nonneg hbound

end
end SquareIce.MassiveMultiplier
