import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowModelZeroCutoffHigher
import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowModelZeroInnerUncut

/-!
# The complete mixed `YXX` third residual on a physical dyadic shell

This file differentiates the literal radial cutoff in the mixed orders `Y`,
`YX`, and `YXX`.  The identity `rho_xy = 0` is used through the *proved*
chain-rule formulas, not through an interchange of `YXX` with `XXX`.
The resulting five literal Leibniz correction terms are assembled with the
uncut `Dxxy` term from `InnerUncut`.  No independent-product model, supremum
estimate, or replacement denominator is used.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

/-- Exact radial derivative in the second coordinate. -/
lemma hasDerivAt_b1A2LowCutoffRho_y (x y : ℝ) :
    HasDerivAt (fun t => b1A2LowCutoffRho x t)
      (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y)) y := by
  have h := (hasDerivAt_sin_pi_mul y).mul (hasDerivAt_sin_pi_mul y)
  have hc : HasDerivAt (fun _ : ℝ => Real.sin (Real.pi * x) ^ 2) 0 y :=
    hasDerivAt_const y _
  have hh := hc.add h
  unfold b1A2LowCutoffRho
  convert hh using 1 <;>
    first | rfl | (funext t; simp [pow_two]) | ring

/-- Chain rule for the real dyadic high cutoff in the second coordinate. -/
lemma hasDerivAt_b1A2LowDyadicHighCutoffReal_y (j : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => b1A2LowDyadicHighCutoffReal j x t)
      (deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y)))) y := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hS : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition
        (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)))
      (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) :=
    (hs.differentiable (by simp)).differentiableAt.hasDerivAt
  have hq := ((hasDerivAt_b1A2LowCutoffRho_y x y).const_mul
    (8 * (4 : ℝ) ^ j)).sub_const (1 / 2 : ℝ)
  unfold b1A2LowDyadicHighCutoffReal
  convert hS.comp y hq using 1 <;> rfl

/-- Literal first `Y` derivative of a dyadic low cutoff. -/
lemma partialY_b1A2LowDyadicCutoff_formula (j : ℕ) :
    partialY (b1A2LowDyadicCutoff j) = fun x y =>
      (((-(deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))))) : ℝ) : ℂ) := by
  funext x y
  rw [partialY_eq_deriv ((contDiff_b1A2LowDyadicCutoff j).differentiable (by simp))]
  have hreal := (hasDerivAt_const y (1 : ℝ)).sub
    (hasDerivAt_b1A2LowDyadicHighCutoffReal_y j x y)
  have hc := hreal.ofReal_comp
  unfold b1A2LowDyadicCutoff b1A2LowDyadicCutoffReal
  simp only [Pi.sub_apply] at hc
  rw [hc.deriv]
  push_cast
  ring

lemma partialY_b1A2LowDyadicCutoff_eq_zero_of_outer (j : ℕ) {x y : ℝ}
    (h : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    partialY (b1A2LowDyadicCutoff j) x y = 0 := by
  rw [partialY_b1A2LowDyadicCutoff_formula]
  have ht : 1 < 8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ) := by
    nlinarith
  have heq : Real.smoothTransition =ᶠ[𝓝
      (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))]
      (fun _ => (1 : ℝ)) := by
    filter_upwards [lt_mem_nhds ht] with t ht'
    exact Real.smoothTransition.one_of_one_le ht'.le
  have hd : deriv Real.smoothTransition
      (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) = 0 := by
    rw [heq.deriv_eq]
    exact deriv_const _ 1
  dsimp only
  rw [hd]
  norm_num

/-- The second-coordinate radial sine estimate on a physical shell. -/
lemma abs_scaled_b1A2LowCutoffRho_y_le_of_shell {j : ℕ} {x y : ℝ}
    (hρ : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    |8 * (4 : ℝ) ^ j *
      (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))| ≤
      4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j := by
  apply abs_scaled_b1A2LowCutoffRho_x_le_of_shell (x := y) (y := x)
  simpa only [b1A2LowCutoffRho, add_comm] using hρ

/-- The first `Y` derivative has the same physical dyadic scale as `X`. -/
lemma norm_partialY_b1A2LowDyadicCutoff_le_of_shell {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    (j : ℕ) {x y : ℝ}
    (hρ : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialY (b1A2LowDyadicCutoff j) x y‖ ≤
      4 * Real.sqrt 3 * Real.pi * C * (2 : ℝ) ^ j := by
  have hA := abs_scaled_b1A2LowCutoffRho_y_le_of_shell hρ
  rw [partialY_b1A2LowDyadicCutoff_formula]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  calc
    |(-(deriv Real.smoothTransition _ * _))| =
        |deriv Real.smoothTransition _| * |8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))| := by
      rw [abs_neg, abs_mul]
    _ ≤ C * (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) := by
      gcongr
      exact hC _
    _ = 4 * Real.sqrt 3 * Real.pi * C * (2 : ℝ) ^ j := by ring

/-- Literal mixed `YX` derivative.  Its exact formula has no first-order
term because the two coordinates occur additively in `rho`. -/
lemma partialYX_b1A2LowDyadicCutoff_formula (j : ℕ) :
    partialY (partialX (b1A2LowDyadicCutoff j)) = fun x y =>
      ((-((iteratedDeriv 2 Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))))) : ℝ) : ℂ) := by
  funext x y
  have hj := contDiff_b1A2LowDyadicCutoff j
  have hd : Differentiable ℝ (Function.uncurry (fun u v =>
      (((-(deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho u v - (1 / 2 : ℝ)) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * u) * Real.cos (Real.pi * u))))) : ℝ) : ℂ))) := by
    rw [← partialX_b1A2LowDyadicCutoff_formula]
    exact (contDiff_partialX hj).differentiable (by simp)
  rw [partialX_b1A2LowDyadicCutoff_formula, partialY_eq_deriv hd]
  have hq := ((hasDerivAt_b1A2LowCutoffRho_y x y).const_mul
    (8 * (4 : ℝ) ^ j)).sub_const (1 / 2 : ℝ)
  have hS := (hasDerivAt_iteratedDeriv_smoothTransition 1
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))).comp y hq
  simp only [Function.comp_def, iteratedDeriv_one, Nat.reduceAdd] at hS
  have hA := hasDerivAt_const y (8 * (4 : ℝ) ^ j *
    (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)))
  have hc := (hS.mul hA).neg.ofReal_comp
  simp only [Pi.neg_apply, Pi.mul_apply] at hc
  rw [hc.deriv]
  push_cast
  ring

lemma partialYX_b1A2LowDyadicCutoff_eq_zero_of_outer (j : ℕ) {x y : ℝ}
    (h : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    partialY (partialX (b1A2LowDyadicCutoff j)) x y = 0 := by
  have ht : 1 < 8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ) := by
    nlinarith
  have h2 := iteratedDeriv_smoothTransition_eq_zero_of_one_lt (n := 2) (by norm_num) ht
  rw [partialYX_b1A2LowDyadicCutoff_formula]
  simp only [h2, zero_mul, neg_zero, Complex.ofReal_zero]

/-- Pointwise mixed second cutoff derivative bound. -/
lemma norm_partialYX_b1A2LowDyadicCutoff_le_of_shell {C1 C2 : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (j : ℕ) {x y : ℝ}
    (hρ : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialY (partialX (b1A2LowDyadicCutoff j)) x y‖ ≤
      (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j := by
  have hA := abs_scaled_b1A2LowCutoffRho_x_le_of_shell hρ
  have hB := abs_scaled_b1A2LowCutoffRho_y_le_of_shell hρ
  rw [partialYX_b1A2LowDyadicCutoff_formula]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  calc
    |-(iteratedDeriv 2 Real.smoothTransition _ * _ * _)| ≤
        48 * C2 * Real.pi ^ 2 * (4 : ℝ) ^ j := by
      rw [abs_neg, abs_mul, abs_mul]
      calc
        _ ≤ C2 * (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) *
            (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) := by
          gcongr
          exact hC2 _
        _ = _ := by
          rw [four_pow_eq_two_pow_sq]
          ring_nf
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          ring
    _ ≤ (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j := by
      have hp : 0 < Real.pi ^ 2 * (4 : ℝ) ^ j := by positivity
      nlinarith

/-- Literal mixed third derivative `YXX`.  Only two chain-rule terms occur;
this is not the pure `XXX` formula with renamed variables. -/
lemma partialYXX_b1A2LowDyadicCutoff_formula (j : ℕ) :
    partialY (partialX (partialX (b1A2LowDyadicCutoff j))) = fun x y =>
      ((- (iteratedDeriv 3 Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))) ^ 2 *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))) +
        iteratedDeriv 2 Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi ^ 2 *
            (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2)))) : ℝ) : ℂ) := by
  funext x y
  have hj := contDiff_b1A2LowDyadicCutoff j
  have hd : Differentiable ℝ (Function.uncurry (fun u v =>
      ((-((iteratedDeriv 2 Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho u v - (1 / 2 : ℝ)) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * u) * Real.cos (Real.pi * u))) ^ 2 +
        deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho u v - (1 / 2 : ℝ)) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi ^ 2 *
              (Real.cos (Real.pi * u) ^ 2 - Real.sin (Real.pi * u) ^ 2))))) : ℝ) : ℂ))) := by
    rw [← partialXX_b1A2LowDyadicCutoff_formula]
    exact (contDiff_partialX (contDiff_partialX hj)).differentiable (by simp)
  rw [partialXX_b1A2LowDyadicCutoff_formula, partialY_eq_deriv hd]
  have hq := ((hasDerivAt_b1A2LowCutoffRho_y x y).const_mul
    (8 * (4 : ℝ) ^ j)).sub_const (1 / 2 : ℝ)
  have hS1 := (hasDerivAt_iteratedDeriv_smoothTransition 1
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))).comp y hq
  have hS2 := (hasDerivAt_iteratedDeriv_smoothTransition 2
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))).comp y hq
  simp only [Function.comp_def, iteratedDeriv_one, Nat.reduceAdd] at hS1 hS2
  have hA := hasDerivAt_const y (8 * (4 : ℝ) ^ j *
    (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)))
  have hB := hasDerivAt_const y (8 * (4 : ℝ) ^ j *
    (2 * Real.pi ^ 2 * (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2)))
  have hc := ((hS2.mul (hA.pow 2)).add (hS1.mul hB)).neg.ofReal_comp
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
    pow_one, Nat.cast_ofNat, Nat.reduceSub] at hc
  rw [hc.deriv]
  push_cast
  ring

lemma partialYXX_b1A2LowDyadicCutoff_eq_zero_of_outer (j : ℕ) {x y : ℝ}
    (h : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    partialY (partialX (partialX (b1A2LowDyadicCutoff j))) x y = 0 := by
  have ht : 1 < 8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ) := by
    nlinarith
  have h3 := iteratedDeriv_smoothTransition_eq_zero_of_one_lt (n := 3) (by norm_num) ht
  have h2 := iteratedDeriv_smoothTransition_eq_zero_of_one_lt (n := 2) (by norm_num) ht
  rw [partialYXX_b1A2LowDyadicCutoff_formula]
  simp only [h3, h2, zero_mul, add_zero, neg_zero, Complex.ofReal_zero]

/-- Pointwise mixed third cutoff derivative bound. -/
lemma norm_partialYXX_b1A2LowDyadicCutoff_le_of_shell {C1 C2 C3 : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (j : ℕ) {x y : ℝ}
    (hρ : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialY (partialX (partialX (b1A2LowDyadicCutoff j))) x y‖ ≤
      (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3 := by
  have hA := abs_scaled_b1A2LowCutoffRho_x_le_of_shell hρ
  have hB := abs_scaled_b1A2LowCutoffRho_y_le_of_shell hρ
  have hD := abs_scaled_b1A2LowCutoffRho_xx_le j x
  let s2 : ℝ := iteratedDeriv 2 Real.smoothTransition
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))
  let s3 : ℝ := iteratedDeriv 3 Real.smoothTransition
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))
  let A : ℝ := 8 * (4 : ℝ) ^ j *
    (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))
  let B : ℝ := 8 * (4 : ℝ) ^ j *
    (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))
  let D : ℝ := 8 * (4 : ℝ) ^ j * (2 * Real.pi ^ 2 *
    (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2))
  have hs2 : |s2| ≤ C2 := hC2 _
  have hs3 : |s3| ≤ C3 := hC3 _
  have hA' : |A| ≤ 4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j := hA
  have hB' : |B| ≤ 4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j := hB
  have hD' : |D| ≤ 16 * Real.pi ^ 2 * (4 : ℝ) ^ j := hD
  rw [partialYXX_b1A2LowDyadicCutoff_formula]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  change |-(s3 * A ^ 2 * B + s2 * B * D)| ≤ _
  calc
    _ ≤ |s3 * A ^ 2 * B| + |s2 * B * D| := by
      rw [abs_neg]
      exact abs_add_le _ _
    _ = |s3| * |A| ^ 2 * |B| + |s2| * |B| * |D| := by
      simp only [abs_mul, abs_pow]
    _ ≤ C3 * (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) ^ 2 *
          (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) +
        C2 * (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) *
          (16 * Real.pi ^ 2 * (4 : ℝ) ^ j) := by
      gcongr
    _ = (192 * C3 + 64 * C2) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3 := by
      have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3' : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
        calc
          _ = (Real.sqrt 3) ^ 2 * Real.sqrt 3 := by ring
          _ = 3 * Real.sqrt 3 := by rw [hs]
      rw [four_pow_eq_two_pow_sq]
      ring_nf
      rw [hs3']
      ring
    _ ≤ (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3 := by
      have hp : 0 < Real.sqrt 3 * Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3 := by positivity
      nlinarith

/-! ## Literal cutoff differences -/

lemma partialY_sub_of_contDiff {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialY (fun x y => f x y - g x y) = fun x y => partialY f x y - partialY g x y := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (fun x y => f x y - g x y)) :=
    (hf.sub hg).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  rw [show (fun t => f x t - g x t) = (fun t => f x t) -
      (fun t => g x t) by funext t; rfl]
  exact ((hasDerivAt_partialY (hf.differentiable (by simp)) x y).sub
    (hasDerivAt_partialY (hg.differentiable (by simp)) x y)).deriv

lemma partialY_b1A2LowDyadicCutoff_sub_formula (j : ℕ) :
    partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) = fun x y =>
      partialY (b1A2LowDyadicCutoff j) x y -
        partialY (b1A2LowDyadicCutoff (j + 1)) x y := by
  exact partialY_sub_of_contDiff (contDiff_b1A2LowDyadicCutoff j)
    (contDiff_b1A2LowDyadicCutoff (j + 1))

lemma partialYX_b1A2LowDyadicCutoff_sub_formula (j : ℕ) :
    partialY (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) = fun x y =>
      partialY (partialX (b1A2LowDyadicCutoff j)) x y -
        partialY (partialX (b1A2LowDyadicCutoff (j + 1))) x y := by
  rw [partialX_b1A2LowDyadicCutoff_sub_formula]
  exact partialY_sub_of_contDiff (contDiff_partialX (contDiff_b1A2LowDyadicCutoff j))
    (contDiff_partialX (contDiff_b1A2LowDyadicCutoff (j + 1)))

lemma partialYXX_b1A2LowDyadicCutoff_sub_formula (j : ℕ) :
    partialY (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) = fun x y =>
      partialY (partialX (partialX (b1A2LowDyadicCutoff j))) x y -
        partialY (partialX (partialX (b1A2LowDyadicCutoff (j + 1)))) x y := by
  rw [partialXX_b1A2LowDyadicCutoff_sub_formula]
  exact partialY_sub_of_contDiff
    (contDiff_partialX (contDiff_partialX (contDiff_b1A2LowDyadicCutoff j)))
    (contDiff_partialX (contDiff_partialX (contDiff_b1A2LowDyadicCutoff (j + 1))))

lemma norm_partialY_b1A2LowDyadicCutoff_sub_le_of_mem_annulus {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    (j : ℕ) {x y : ℝ} (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y‖ ≤
      12 * Real.sqrt 3 * Real.pi * C * (2 : ℝ) ^ j := by
  rw [partialY_b1A2LowDyadicCutoff_sub_formula j]
  have hj := norm_partialY_b1A2LowDyadicCutoff_le_of_shell hC0 hC j hm.1
  have hnext : ‖partialY (b1A2LowDyadicCutoff (j + 1)) x y‖ ≤
      8 * Real.sqrt 3 * Real.pi * C * (2 : ℝ) ^ j := by
    by_cases hn : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
    · have h := norm_partialY_b1A2LowDyadicCutoff_le_of_shell hC0 hC (j + 1) hn
      rw [pow_succ] at h
      nlinarith [Real.sqrt_nonneg (3 : ℝ), Real.pi_pos]
    · have hzero := partialY_b1A2LowDyadicCutoff_eq_zero_of_outer (j + 1)
        (lt_of_not_ge hn)
      rw [hzero, norm_zero]
      positivity
  calc
    _ ≤ ‖partialY (b1A2LowDyadicCutoff j) x y‖ +
        ‖partialY (b1A2LowDyadicCutoff (j + 1)) x y‖ := norm_sub_le _ _
    _ ≤ 12 * Real.sqrt 3 * Real.pi * C * (2 : ℝ) ^ j := by
      nlinarith [Real.sqrt_nonneg (3 : ℝ), Real.pi_pos]

lemma norm_partialYX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus {C1 C2 : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (j : ℕ) {x y : ℝ} (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖partialY (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y‖ ≤
      5 * (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j := by
  rw [partialYX_b1A2LowDyadicCutoff_sub_formula j]
  have hj := norm_partialYX_b1A2LowDyadicCutoff_le_of_shell
    hC10 hC20 hC1 hC2 j hm.1
  have hK : 0 ≤ (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j := by positivity
  have hnext : ‖partialY (partialX (b1A2LowDyadicCutoff (j + 1))) x y‖ ≤
      4 * ((48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j) := by
    by_cases hn : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
    · have h := norm_partialYX_b1A2LowDyadicCutoff_le_of_shell
        hC10 hC20 hC1 hC2 (j + 1) hn
      rw [show (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j by rw [pow_succ]; ring] at h
      convert h using 1 <;> ring
    · have hzero := partialYX_b1A2LowDyadicCutoff_eq_zero_of_outer (j + 1)
        (lt_of_not_ge hn)
      rw [hzero, norm_zero]
      positivity
  calc
    _ ≤ ‖partialY (partialX (b1A2LowDyadicCutoff j)) x y‖ +
        ‖partialY (partialX (b1A2LowDyadicCutoff (j + 1))) x y‖ := norm_sub_le _ _
    _ ≤ 5 * (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j := by
      nlinarith [sq_nonneg Real.pi]

lemma norm_partialYXX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus {C1 C2 C3 : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (j : ℕ) {x y : ℝ} (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖partialY (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) x y‖ ≤
      9 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3 := by
  rw [partialYXX_b1A2LowDyadicCutoff_sub_formula j]
  have hj := norm_partialYXX_b1A2LowDyadicCutoff_le_of_shell
    hC10 hC20 hC30 hC1 hC2 hC3 j hm.1
  have hnext : ‖partialY (partialX (partialX (b1A2LowDyadicCutoff (j + 1)))) x y‖ ≤
      8 * ((192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3) := by
    by_cases hn : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
    · have h := norm_partialYXX_b1A2LowDyadicCutoff_le_of_shell
        hC10 hC20 hC30 hC1 hC2 hC3 (j + 1) hn
      rw [show (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j by rw [pow_succ]; ring] at h
      convert h using 1 <;> ring
    · have hzero := partialYXX_b1A2LowDyadicCutoff_eq_zero_of_outer (j + 1)
        (lt_of_not_ge hn)
      rw [hzero, norm_zero]
      positivity
  exact (norm_sub_le _ _).trans (by nlinarith [hj, hnext])

/-! ## The five literal `YXX` correction terms -/

/-- A quadratic angular estimate gives the annular inverse-square radius bound. -/
lemma norm_localRiesz_quadratic_le_of_mem_annulus {D : ℝ → ℝ → ℂ} {K : ℝ}
    {j : ℕ} {x y : ℝ} (hxc : |x| ≤ (1 / 2 : ℝ)) (hyc : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j)
    (hquad : (x ^ 2 + y ^ 2) * ‖D x y‖ ≤ K) :
    ‖D x y‖ ≤ K / (b1A2UncutRieszSingularRadius j) ^ 2 := by
  have hbpos := b1A2UncutRieszSingularRadius_pos j
  obtain ⟨hqlo, _⟩ := quadratic_bounds_of_mem_b1A2LowModelZeroDyadicAnnulus
    hxc hyc hm
  have hb2 : (b1A2UncutRieszSingularRadius j) ^ 2 ≤ x ^ 2 + y ^ 2 := by
    rw [b1A2UncutRieszSingularRadius_sq]
    exact hqlo
  apply (le_div_iff₀ (pow_pos hbpos 2)).2
  calc
    ‖D x y‖ * (b1A2UncutRieszSingularRadius j) ^ 2 ≤
        ‖D x y‖ * (x ^ 2 + y ^ 2) :=
      mul_le_mul_of_nonneg_left hb2 (norm_nonneg _)
    _ = (x ^ 2 + y ^ 2) * ‖D x y‖ := mul_comm _ _
    _ ≤ K := hquad

/-- An `l1`-radius angular estimate gives the inverse-radius annular bound. -/
lemma norm_localRiesz_l1Radius_le_of_mem_annulus {D : ℝ → ℝ → ℂ} {K : ℝ}
    {j : ℕ} {x y : ℝ} (hxc : |x| ≤ (1 / 2 : ℝ)) (hyc : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j)
    (hL : (|x| + |y|) * ‖D x y‖ ≤ K) :
    ‖D x y‖ ≤ K / b1A2UncutRieszSingularRadius j := by
  have hbpos := b1A2UncutRieszSingularRadius_pos j
  obtain ⟨hqlo, _⟩ := quadratic_bounds_of_mem_b1A2LowModelZeroDyadicAnnulus
    hxc hyc hm
  have hb : b1A2UncutRieszSingularRadius j ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
    apply (Real.le_sqrt hbpos.le (by positivity)).2
    rw [b1A2UncutRieszSingularRadius_sq]
    exact hqlo
  have hs : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y,
      mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  apply (le_div_iff₀ hbpos).2
  calc
    ‖D x y‖ * b1A2UncutRieszSingularRadius j ≤
        (|x| + |y|) * ‖D x y‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hb.trans hs) (norm_nonneg _)
    _ ≤ K := hL

lemma norm_b1A2LocalRieszDxy_le_of_mem_annulus {μ : ℝ} (hμ : 0 < μ)
    {j : ℕ} {x y : ℝ} (hxc : |x| ≤ (1 / 2 : ℝ)) (hyc : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖b1A2LocalRieszDxy μ x y‖ ≤
      3 * (2 * Real.pi) ^ 2 / (b1A2UncutRieszSingularRadius j) ^ 2 := by
  have hρ0 : 0 ≤ b1A2LowCutoffRho x y := by unfold b1A2LowCutoffRho; positivity
  have hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ) := by
    calc
      _ ≤ (4 : ℝ) ^ j * b1A2LowCutoffRho x y := by
        have hone : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      _ ≤ _ := hm.1
  have hD := b1A2LocalDenominator_support_lower hμ hxc hyc hρ
  exact norm_localRiesz_quadratic_le_of_mem_annulus hxc hyc hm
    (quadratic_mul_norm_b1A2LocalRieszDxy_le_of_denominator hμ hD)

lemma norm_b1A2LocalRieszDxx_le_of_mem_annulus {μ : ℝ} (hμ : 0 < μ)
    {j : ℕ} {x y : ℝ} (hxc : |x| ≤ (1 / 2 : ℝ)) (hyc : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖b1A2LocalRieszDxx μ x y‖ ≤
      (5 / 2 : ℝ) * (2 * Real.pi) ^ 2 /
        (b1A2UncutRieszSingularRadius j) ^ 2 := by
  have hρ0 : 0 ≤ b1A2LowCutoffRho x y := by unfold b1A2LowCutoffRho; positivity
  have hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ) := by
    calc
      _ ≤ (4 : ℝ) ^ j * b1A2LowCutoffRho x y := by
        have hone : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      _ ≤ _ := hm.1
  have hD := b1A2LocalDenominator_support_lower hμ hxc hyc hρ
  exact norm_localRiesz_quadratic_le_of_mem_annulus hxc hyc hm
    (quadratic_mul_norm_b1A2LocalRieszDxx_le_of_denominator hμ hD)

lemma norm_b1A2LocalRieszDy_le_of_mem_annulus {μ : ℝ} (hμ : 0 < μ)
    {j : ℕ} {x y : ℝ} (hxc : |x| ≤ (1 / 2 : ℝ)) (hyc : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖b1A2LocalRieszDy μ x y‖ ≤ (2 * Real.pi) ^ 2 /
      b1A2UncutRieszSingularRadius j := by
  have hρ0 : 0 ≤ b1A2LowCutoffRho x y := by unfold b1A2LowCutoffRho; positivity
  have hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ) := by
    calc
      _ ≤ (4 : ℝ) ^ j * b1A2LowCutoffRho x y := by
        have hone : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      _ ≤ _ := hm.1
  have hD := b1A2LocalDenominator_support_lower hμ hxc hyc hρ
  exact norm_localRiesz_l1Radius_le_of_mem_annulus hxc hyc hm
    (l1Radius_mul_norm_b1A2LocalRieszDy_le_of_denominator hμ hD)

/-- First literal correction term: `Dxx R` times `DY χ`. -/
def b1A2YXXCutoffDxxYResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRieszDxx μ x y) *
    partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y

/-- Second literal correction term: `2 Dxy R` times `DX χ`. -/
def b1A2YXXCutoffDxyXResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  2 * (2 * b1A2LocalRieszDxy μ x y) *
    partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y

/-- Third literal correction term: `2 Dx R` times `DYX χ`. -/
def b1A2YXXCutoffDxYXResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  2 * (2 * b1A2LocalRieszDx μ x y) *
    partialY (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y

/-- Fourth literal correction term: `Dy R` times `DXX χ`. -/
def b1A2YXXCutoffDyXXResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRieszDy μ x y) *
    partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y

/-- Fifth literal correction term: undifferentiated `R` times `DYXX χ`. -/
def b1A2YXXCutoffRYXXResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRiesz μ x y) *
    partialY (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) x y

/-- The defined five terms are exactly the original mixed correction. -/
theorem b1A2CutoffCorrectionYXXDyadicResidual_eq_five_terms
    (μ : ℝ) (j : ℕ) (x y : ℝ) :
    b1A2CutoffCorrectionYXXDyadicResidual μ j x y =
      b1A2YXXCutoffDxxYResidual μ j x y +
      b1A2YXXCutoffDxyXResidual μ j x y +
      b1A2YXXCutoffDxYXResidual μ j x y +
      b1A2YXXCutoffDyXXResidual μ j x y +
      b1A2YXXCutoffRYXXResidual μ j x y := by
  unfold b1A2CutoffCorrectionYXXDyadicResidual
    b1A2YXXCutoffDxxYResidual b1A2YXXCutoffDxyXResidual
    b1A2YXXCutoffDxYXResidual b1A2YXXCutoffDyXXResidual
    b1A2YXXCutoffRYXXResidual
  ring

/-- Pointwise control of all five mixed cutoff terms on the physical shell. -/
theorem norm_b1A2CutoffCorrectionYXXDyadicResidual_le {C1 C2 C3 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (hμ : 0 < μ) (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j) (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖b1A2CutoffCorrectionYXXDyadicResidual μ j x y‖ ≤
      3840 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
        (4 : ℝ) ^ j * (2 : ℝ) ^ j +
      9216 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
        (4 : ℝ) ^ j * (2 : ℝ) ^ j +
      240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        ((2 : ℝ) ^ j) ^ 3 +
      18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3 := by
  by_cases hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · have hxc := hx.trans (b1A2LowCoreAreaRadius_le_half j)
    have hyc := hy.trans (b1A2LowCoreAreaRadius_le_half j)
    have hRDxx := norm_b1A2LocalRieszDxx_le_of_mem_annulus hμ hxc hyc hm
    have hRDxy := norm_b1A2LocalRieszDxy_le_of_mem_annulus hμ hxc hyc hm
    have hRDx := norm_b1A2LocalRieszDx_le_of_mem_annulus hμ hxc hyc hm
    have hRDy := norm_b1A2LocalRieszDy_le_of_mem_annulus hμ hxc hyc hm
    have hR := norm_b1A2LocalRiesz_le_one hμ x y
    have hbpos := b1A2UncutRieszSingularRadius_pos j
    have hdY := norm_partialY_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
      hC10 hC1 j hm
    have hdX := norm_partialX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
      hC10 hC1 j hm
    have hdYX := norm_partialYX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
      hC10 hC20 hC1 hC2 j hm
    have hdXX := norm_partialXX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
      hC10 hC20 hC1 hC2 j hm
    have hdYXX := norm_partialYXX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
      hC10 hC20 hC30 hC1 hC2 hC3 j hm
    have hT1 : ‖b1A2YXXCutoffDxxYResidual μ j x y‖ ≤
        3840 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
          (4 : ℝ) ^ j * (2 : ℝ) ^ j := by
      unfold b1A2YXXCutoffDxxYResidual
      calc
        _ = 2 * ‖b1A2LocalRieszDxx μ x y‖ *
            ‖partialY (fun u v => b1A2LowDyadicCutoff j u v -
              b1A2LowDyadicCutoff (j + 1) u v) x y‖ := by
          simp only [norm_mul, norm_ofNat]
        _ ≤ 2 * ((5 / 2 : ℝ) * (2 * Real.pi) ^ 2 /
            (b1A2UncutRieszSingularRadius j) ^ 2) *
            (12 * Real.sqrt 3 * Real.pi * C1 * (2 : ℝ) ^ j) := by gcongr
        _ = _ := by
          rw [b1A2UncutRieszSingularRadius_sq]
          have hq : (4 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
          field_simp [Real.pi_ne_zero, hq]
          ring
    have hT2 : ‖b1A2YXXCutoffDxyXResidual μ j x y‖ ≤
        9216 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
          (4 : ℝ) ^ j * (2 : ℝ) ^ j := by
      unfold b1A2YXXCutoffDxyXResidual
      calc
        _ = 4 * ‖b1A2LocalRieszDxy μ x y‖ *
            ‖partialX (fun u v => b1A2LowDyadicCutoff j u v -
              b1A2LowDyadicCutoff (j + 1) u v) x y‖ := by
          simp only [norm_mul, norm_ofNat]
          ring
        _ ≤ 4 * (3 * (2 * Real.pi) ^ 2 /
            (b1A2UncutRieszSingularRadius j) ^ 2) *
            (12 * Real.sqrt 3 * Real.pi * C1 * (2 : ℝ) ^ j) := by gcongr
        _ = _ := by
          rw [b1A2UncutRieszSingularRadius_sq]
          have hq : (4 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
          field_simp [Real.pi_ne_zero, hq]
          ring
    have hT3 : ‖b1A2YXXCutoffDxYXResidual μ j x y‖ ≤
        160 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
          ((2 : ℝ) ^ j) ^ 3 := by
      unfold b1A2YXXCutoffDxYXResidual
      calc
        _ = 4 * ‖b1A2LocalRieszDx μ x y‖ *
            ‖partialY (partialX (fun u v => b1A2LowDyadicCutoff j u v -
              b1A2LowDyadicCutoff (j + 1) u v)) x y‖ := by
          simp only [norm_mul, norm_ofNat]
          ring
        _ ≤ 4 * ((2 * Real.pi) ^ 2 / b1A2UncutRieszSingularRadius j) *
            (5 * (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j) := by gcongr
        _ = _ := by
          rw [b1A2UncutRieszSingularRadius, four_pow_eq_two_pow_sq]
          have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
          field_simp [Real.pi_ne_zero, hq]
          ring
    have hT4 : ‖b1A2YXXCutoffDyXXResidual μ j x y‖ ≤
        80 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
          ((2 : ℝ) ^ j) ^ 3 := by
      unfold b1A2YXXCutoffDyXXResidual
      calc
        _ = 2 * ‖b1A2LocalRieszDy μ x y‖ *
            ‖partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
              b1A2LowDyadicCutoff (j + 1) u v)) x y‖ := by
          simp only [norm_mul, norm_ofNat]
        _ ≤ 2 * ((2 * Real.pi) ^ 2 / b1A2UncutRieszSingularRadius j) *
            (5 * (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j) := by gcongr
        _ = _ := by
          rw [b1A2UncutRieszSingularRadius, four_pow_eq_two_pow_sq]
          have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
          field_simp [Real.pi_ne_zero, hq]
          ring
    have hT5 : ‖b1A2YXXCutoffRYXXResidual μ j x y‖ ≤
        18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
          ((2 : ℝ) ^ j) ^ 3 := by
      unfold b1A2YXXCutoffRYXXResidual
      calc
        _ = 2 * ‖b1A2LocalRiesz μ x y‖ *
            ‖partialY (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
              b1A2LowDyadicCutoff (j + 1) u v))) x y‖ := by
          simp only [norm_mul, norm_ofNat]
        _ ≤ 2 * 1 * (9 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 *
            Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3) := by gcongr
        _ = _ := by ring
    rw [b1A2CutoffCorrectionYXXDyadicResidual_eq_five_terms]
    have h0 := norm_add_le
      (b1A2YXXCutoffDxxYResidual μ j x y + b1A2YXXCutoffDxyXResidual μ j x y +
        b1A2YXXCutoffDxYXResidual μ j x y + b1A2YXXCutoffDyXXResidual μ j x y)
      (b1A2YXXCutoffRYXXResidual μ j x y)
    have h1 := norm_add_le
      (b1A2YXXCutoffDxxYResidual μ j x y + b1A2YXXCutoffDxyXResidual μ j x y +
        b1A2YXXCutoffDxYXResidual μ j x y)
      (b1A2YXXCutoffDyXXResidual μ j x y)
    have h2 := norm_add_le
      (b1A2YXXCutoffDxxYResidual μ j x y + b1A2YXXCutoffDxyXResidual μ j x y)
      (b1A2YXXCutoffDxYXResidual μ j x y)
    have h3 := norm_add_le (b1A2YXXCutoffDxxYResidual μ j x y)
      (b1A2YXXCutoffDxyXResidual μ j x y)
    linarith
  · have hzero : b1A2UncutRieszYXXDyadicResidual μ j x y +
        b1A2CutoffCorrectionYXXDyadicResidual μ j x y = 0 := by
      have hp := congrFun (congrFun
        (b1A2LowModelZeroDyadicShell_third_YXX_eq_uncut_add_correction hμ j) x) y
      rw [← hp]
      exact (b1A2LowModelZeroDyadicShell_third_support μ j hm).2.2.1
    rw [b1A2UncutRieszYXXDyadicResidual_eq_zero_of_not_mem_annulus μ j hm,
      zero_add] at hzero
    rw [hzero, norm_zero]
    positivity

/-! ## Full literal shell and its `n₀² n₁` oscillation -/

/-- Pointwise bound for the uncut-plus-five-term mixed shell. -/
theorem norm_partialYXX_b1A2LowModelZeroDyadicShell_le {C1 C2 C3 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (hμ : 0 < μ) (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j) (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖partialY (partialX (partialX (b1A2LowModelZeroDyadicShell μ j))) x y‖ ≤
      38 * (2 * Real.pi) ^ 3 / (b1A2UncutRieszSingularRadius j) ^ 3 +
      3840 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
        (4 : ℝ) ^ j * (2 : ℝ) ^ j +
      9216 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
        (4 : ℝ) ^ j * (2 : ℝ) ^ j +
      240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        ((2 : ℝ) ^ j) ^ 3 +
      18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3 := by
  have hU : ‖b1A2UncutRieszYXXDyadicResidual μ j x y‖ ≤
      38 * (2 * Real.pi) ^ 3 / (b1A2UncutRieszSingularRadius j) ^ 3 := by
    have h := norm_two_mul_localThird_mul_dyadicCutoff_sub_le
      (D := b1A2LocalRieszDxxy) (C := (19 / 2 : ℝ) * (2 * Real.pi) ^ 3)
      hμ (by positivity)
      (fun {_x _y} _hq1 hD => cubic_mul_norm_b1A2LocalRieszDxxy_le_of_denominator hμ
        (by positivity) hD) j hx hy
    change ‖(2 * b1A2LocalRieszDxxy μ x y) *
      (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)‖ ≤ _
    convert h using 1 <;> ring
  have hC := norm_b1A2CutoffCorrectionYXXDyadicResidual_le
    hC10 hC20 hC30 hC1 hC2 hC3 hμ j hx hy
  rw [b1A2LowModelZeroDyadicShell_third_YXX_eq_uncut_add_correction hμ j]
  change ‖b1A2UncutRieszYXXDyadicResidual μ j x y +
    b1A2CutoffCorrectionYXXDyadicResidual μ j x y‖ ≤ _
  have ht := norm_add_le (b1A2UncutRieszYXXDyadicResidual μ j x y)
    (b1A2CutoffCorrectionYXXDyadicResidual μ j x y)
  linarith

/-- **Full mixed `YXX` shell `L1` estimate.**  The right side contains the
actual uncut `Dxxy` term followed by all five literal cutoff corrections. -/
theorem periodicL1Norm_partialYXX_b1A2LowModelZeroDyadicShell_le {C1 C2 C3 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (partialY (partialX (partialX
      (b1A2LowModelZeroDyadicShell μ j)))) ≤
      19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
      3840 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * (2 : ℝ) ^ j +
      9216 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * (2 : ℝ) ^ j +
      240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * (2 : ℝ) ^ j +
      18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        (2 : ℝ) ^ j := by
  let C : ℝ := 38 * (2 * Real.pi) ^ 3 / (b1A2UncutRieszSingularRadius j) ^ 3 +
    3840 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
      (4 : ℝ) ^ j * (2 : ℝ) ^ j +
    9216 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
      (4 : ℝ) ^ j * (2 : ℝ) ^ j +
    240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
      ((2 : ℝ) ^ j) ^ 3 +
    18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
      ((2 : ℝ) ^ j) ^ 3
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hp := smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j
  have h1 := contDiff_partialX hp.smooth
  have h2 := contDiff_partialX h1
  have hp1x := periodicX_partialX (hp.smooth.differentiable (by simp)) hp.periodic_x
  have hp1y := periodicY_partialX (hp.smooth.differentiable (by simp)) hp.periodic_y
  have hp2x := periodicX_partialX (h1.differentiable (by simp)) hp1x
  have hp2y := periodicY_partialX (h1.differentiable (by simp)) hp1y
  have hp3x := periodicX_partialY (h2.differentiable (by simp)) hp2x
  have hp3y := periodicY_partialY (h2.differentiable (by simp)) hp2y
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := partialY (partialX (partialX (b1A2LowModelZeroDyadicShell μ j))))
    hp3x hp3y (b1A2LowCoreAreaRadius_pos j).le (b1A2LowCoreAreaRadius_le_half j)
    (fun _ _ hx hxc => eq_zero_of_radius_le_x_of_zero_off_annulus _ j
      (fun hz => (b1A2LowModelZeroDyadicShell_third_support μ j hz).2.2.1) hx hxc)
    (fun _ _ hy hyc => eq_zero_of_radius_le_y_of_zero_off_annulus _ j
      (fun hz => (b1A2LowModelZeroDyadicShell_third_support μ j hz).2.2.1) hy hyc)
    (fun _ _ hx hy => norm_partialYXX_b1A2LowModelZeroDyadicShell_le
      hC10 hC20 hC30 hC1 hC2 hC3 hμ j hx hy)
  calc
    _ ≤ 4 * C * r ^ 2 := h
    _ = _ := by
      dsimp [C, r, b1A2LowCoreAreaRadius, b1A2UncutRieszSingularRadius]
      rw [four_pow_eq_two_pow_sq]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      ring

/-- Specialization to the proved compactness majorants for the scalar cutoff. -/
theorem periodicL1Norm_partialYXX_b1A2LowModelZeroDyadicShell_le_proved
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (partialY (partialX (partialX
      (b1A2LowModelZeroDyadicShell μ j)))) ≤
      19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
      3840 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j +
      9216 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j +
      240 * (48 * b1A2SmoothTransitionSecondDerivBound +
        16 * b1A2SmoothTransitionDerivBound) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        (2 : ℝ) ^ j +
      18 * (192 * b1A2SmoothTransitionThirdDerivBound +
        192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
        Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j := by
  exact periodicL1Norm_partialYXX_b1A2LowModelZeroDyadicShell_le
    b1A2SmoothTransitionDerivBound_nonneg b1A2SmoothTransitionSecondDerivBound_nonneg
    b1A2SmoothTransitionThirdDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le
    abs_iteratedDeriv_two_smoothTransition_le abs_iteratedDeriv_three_smoothTransition_le
    hμ j

/-- Full `YXX` shell after its actual third oscillation, with denominator
`n₀² n₁`; neither axes nor cutoff derivative order are interchanged. -/
theorem norm_periodicKernel2_partialYXX_b1A2LowModelZeroDyadicShell_div_le_proved
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0)
    (hscale0 : R ≤ |(n 0 : ℝ)|) (hscale1 : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (partialY (partialX (partialX
      (b1A2LowModelZeroDyadicShell μ j)))) n /
        ((2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 2 *
          (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)))‖ ≤
      (2432 * (2 * Real.pi) ^ 3 +
        480 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * b1A2SmoothTransitionDerivBound +
        1152 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * b1A2SmoothTransitionDerivBound +
        30 * (48 * b1A2SmoothTransitionSecondDerivBound +
          16 * b1A2SmoothTransitionDerivBound) * (2 * Real.pi) ^ 2 +
        (9 / 4 : ℝ) * (192 * b1A2SmoothTransitionThirdDerivBound +
          192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
          Real.sqrt 3) * (2 : ℝ) ^ j / R ^ 3 := by
  have hnum := (norm_periodicKernel2_le_periodicL1Norm
    (contDiff_partialY (contDiff_partialX (contDiff_partialX
      (smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j).smooth))).continuous n).trans
    (periodicL1Norm_partialYXX_b1A2LowModelZeroDyadicShell_le_proved hμ j)
  have hd1 := b1A2SmoothTransitionDerivBound_nonneg
  have hd2 := b1A2SmoothTransitionSecondDerivBound_nonneg
  have hd3 := b1A2SmoothTransitionThirdDerivBound_nonneg
  rw [norm_div, norm_mul, norm_pow, norm_fourier_denominator, norm_fourier_denominator]
  calc
    _ ≤ (19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
        3840 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
          b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j +
        9216 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
          b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j +
        240 * (48 * b1A2SmoothTransitionSecondDerivBound +
          16 * b1A2SmoothTransitionDerivBound) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
          (2 : ℝ) ^ j +
        18 * (192 * b1A2SmoothTransitionThirdDerivBound +
          192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
          Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j) /
        ((2 * Real.pi * |(n 0 : ℝ)|) ^ 2 * (2 * Real.pi * |(n 1 : ℝ)|)) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
        3840 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
          b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j +
        9216 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
          b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j +
        240 * (48 * b1A2SmoothTransitionSecondDerivBound +
          16 * b1A2SmoothTransitionDerivBound) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
          (2 : ℝ) ^ j +
        18 * (192 * b1A2SmoothTransitionThirdDerivBound +
          192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
          Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j) / (2 * Real.pi * R) ^ 3 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [show ((2 * Real.pi * R) ^ 3) =
        (2 * Real.pi * R) ^ 2 * (2 * Real.pi * R) by ring]
      gcongr
    _ = _ := by
      field_simp [Real.pi_ne_zero, hR.ne']
      ring

end
end SquareIce.MassiveMultiplier
