import SquareIce.Analysis.B1A2LowModelZeroCZ
import SquareIce.Analysis.LowModelYWeakShift

/-!
# Weak-(1,1) transport from LowModelZero to LowModelX

The literal X symbol is `(2*i*sin(x))` times the local Riesz factor, hence is
`(exp(2*pi*i*x)-exp(-2*pi*i*x))/2` times the zero symbol. Its Fourier kernel
is consequently a half difference of two horizontal translates. This identity
does not transpose the local Riesz variables and preserves its `x` numerator
exactly.

The weak-(1,1) transport below uses only lattice translation invariance and
the threshold-splitting sum rule. If the zero model has weak type with
constant `c`, the literal X model has weak type with constant `2*c`. Thus no
CZ hypothesis on X is introduced; the sole remaining analytic input is the
original zero-model estimate.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Exact horizontal character formula for the literal X symbol. No exchange
of the local Riesz variables occurs. -/
lemma b1A2LowModelX_eq_half_character_zero_x (μ x y : ℝ) :
    b1A2LowModelX μ x y = (2 : ℂ)⁻¹ *
      ((Transverse.unitExp (2 * Real.pi * x) -
        Transverse.unitExp (-(2 * Real.pi * x))) * b1A2LowModelZero μ x y) := by
  rw [unitExp_sub_neg_eq_two_I_sin_y]
  unfold b1A2LowModelX b1A2LowModelZero b1A2LocalSine
  ring

/-- Multiplication by the negative horizontal character raises the first
Fourier index. -/
lemma periodicKernel2_negUnitExpX_mul_x (m : ℝ → ℝ → ℂ) (n : TwoIndex) :
    periodicKernel2 (fun x y => Transverse.unitExp (-(2 * Real.pi * x)) * m x y) n =
      periodicKernel2 m (n + ![1, 0]) := by
  rw [periodicKernel2_eq_iterated, periodicKernel2_eq_iterated]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_zero]
  have hx : periodicPhase (n 0) x * Transverse.unitExp (-(2 * Real.pi * x)) =
      periodicPhase (n 0 + 1) x := by
    unfold periodicPhase Transverse.unitExp
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    periodicPhase (n 0) x * (periodicPhase (n 1) y *
        (Transverse.unitExp (-(2 * Real.pi * x)) * m x y)) =
      (periodicPhase (n 0) x * Transverse.unitExp (-(2 * Real.pi * x))) *
        (periodicPhase (n 1) y * m x y) := by ring
    _ = periodicPhase (n 0 + 1) x * (periodicPhase (n 1) y * m x y) := by rw [hx]

/-- Exact two-coefficient formula for the literal low X Fourier kernel. -/
theorem periodicKernel2_b1A2LowModelX_eq_half_shifts_x {μ : ℝ} (hμ : 0 < μ)
    (n : TwoIndex) :
    periodicKernel2 (b1A2LowModelX μ) n = (2 : ℂ)⁻¹ *
      (periodicKernel2 (b1A2LowModelZero μ) (n - ![1, 0]) -
       periodicKernel2 (b1A2LowModelZero μ) (n + ![1, 0])) := by
  let m := b1A2LowModelZero μ
  let ep (x y : ℝ) : ℂ := Transverse.unitExp (2 * Real.pi * x) * m x y
  let en (x y : ℝ) : ℂ := Transverse.unitExp (-(2 * Real.pi * x)) * m x y
  have hm : Continuous (Function.uncurry m) :=
    (smoothPeriodicLow_b1A2LowModelZero hμ).smooth.continuous
  have hpcont : Continuous (Function.uncurry ep) := by
    apply Continuous.mul _ hm
    exact (contDiff_unitExp.comp (by fun_prop :
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => 2 * Real.pi * p.1))).continuous
  have hncont : Continuous (Function.uncurry en) := by
    apply Continuous.mul _ hm
    exact (contDiff_unitExp.comp (by fun_prop :
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => -(2 * Real.pi * p.1)))).continuous
  rw [show b1A2LowModelX μ = fun x y => (2 : ℂ)⁻¹ * (ep x y - en x y) by
    funext x y
    rw [b1A2LowModelX_eq_half_character_zero_x]
    dsimp only [ep, en, m]
    ring]
  rw [show (fun x y => (2 : ℂ)⁻¹ * (ep x y - en x y)) =
      (fun x y => (2 : ℂ)⁻¹ * (fun x y => ep x y - en x y) x y) by rfl,
    periodicKernel2_const_mul, periodicKernel2_sub hpcont hncont,
    periodicKernel2_unitExpX_mul, periodicKernel2_negUnitExpX_mul_x]

/-- Exact action of the X convolution on any `ℓ¹` input. The auxiliary
translation operation is the coordinate-independent one introduced for Y. -/
theorem kernelConvolution_b1A2LowModelX_eq_half_translate_x
    {μ : ℝ} (hμ : 0 < μ) {f : TwoIndex → ℂ}
    (hf : MemLp f 1 Measure.count) (x : TwoIndex) :
    kernelConvolution (periodicKernel2 (b1A2LowModelX μ)) f x =
      (2 : ℂ)⁻¹ *
        (kernelConvolution (periodicKernel2 (b1A2LowModelZero μ))
            (lowYTranslateInput ![1, 0] f) x -
         kernelConvolution (periodicKernel2 (b1A2LowModelZero μ))
            (lowYTranslateInput (-![1, 0]) f) x) := by
  let K := periodicKernel2 (b1A2LowModelZero μ)
  have hKs : Summable K := (summable_b1A2LowPieces hμ).2.1
  have hm : Summable (fun n => K (n - ![1, 0])) :=
    hKs.comp_injective (lowYSubRightInjective ![1, 0])
  have hpi : Function.Injective (fun n : TwoIndex => n + ![1, 0]) := by
    intro a b hab
    have h := congrArg (fun z : TwoIndex => z - ![1, 0]) hab
    simpa only [add_sub_cancel_right] using h
  have hp : Summable (fun n => K (n + ![1, 0])) :=
    hKs.comp_injective hpi
  have hmf : Summable (fun y => K (x - y - ![1, 0]) * f y) :=
    summable_kernelConvolution_terms_of_memLp_or (p₀ := 1) (p₁ := 1)
      (by norm_num) (by norm_num) hm (Or.inl hf) x
  have hpf : Summable (fun y => K (x - y + ![1, 0]) * f y) :=
    summable_kernelConvolution_terms_of_memLp_or (p₀ := 1) (p₁ := 1)
      (by norm_num) (by norm_num) hp (Or.inl hf) x
  rw [show periodicKernel2 (b1A2LowModelX μ) = fun n => (2 : ℂ)⁻¹ *
      (K (n - ![1, 0]) - K (n + ![1, 0])) by
    funext n
    exact periodicKernel2_b1A2LowModelX_eq_half_shifts_x hμ n]
  change (∑' y, (2 : ℂ)⁻¹ *
    (K (x - y - ![1, 0]) - K (x - y + ![1, 0])) * f y) = _
  calc
    (∑' y, (2 : ℂ)⁻¹ *
        (K (x - y - ![1, 0]) - K (x - y + ![1, 0])) * f y) =
      ∑' y, (2 : ℂ)⁻¹ * (K (x - y - ![1, 0]) * f y -
        K (x - y + ![1, 0]) * f y) := by
      apply tsum_congr
      intro y
      ring
    _ = (2 : ℂ)⁻¹ * ((∑' y, K (x - y - ![1, 0]) * f y) -
        (∑' y, K (x - y + ![1, 0]) * f y)) := by
      rw [tsum_mul_left, hmf.tsum_sub hpf]
    _ = _ := by
      have hpos : (∑' y, K (x - y - ![1, 0]) * f y) =
          kernelConvolution K (lowYTranslateInput ![1, 0] f) x :=
        kernelConvolution_shift_eq_translateInput_y K ![1, 0] f x
      have hneg : ∑' y, K (x - y + ![1, 0]) * f y =
          kernelConvolution K (lowYTranslateInput (-![1, 0]) f) x := by
        calc
          (∑' y, K (x - y + ![1, 0]) * f y) =
              kernelConvolution (fun n => K (n + ![1, 0])) f x := rfl
          _ = _ := kernelConvolution_add_eq_translateInput_y K ![1, 0] f x
      rw [hpos, hneg]

/-- **Main X shift transport.** An actual weak-(1,1) estimate for the zero
model gives one for X. The factor two is exactly the cost of the proved weak
sum rule applied to the two coefficients of size `1/2`. -/
theorem hasWeakType_one_one_b1A2LowModelX_of_zero_x
    {μ : ℝ} (hμ : 0 < μ) {c : ℝ≥0∞}
    (hzero : HasWeakType
      (kernelConvolution (periodicKernel2 (b1A2LowModelZero μ))) 1 1
      Measure.count Measure.count c) :
    HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelX μ))) 1 1
      Measure.count Measure.count (2 * c) := by
  let T := kernelConvolution (periodicKernel2 (b1A2LowModelZero μ))
  let Tp : (TwoIndex → ℂ) → (TwoIndex → ℂ) := fun f => T (lowYTranslateInput ![1, 0] f)
  let Tn : (TwoIndex → ℂ) → (TwoIndex → ℂ) := fun f => T (lowYTranslateInput (-![1, 0]) f)
  have hp0 : HasWeakType Tp 1 1 Measure.count Measure.count c :=
    hasWeakType_one_one_translateInput_y hzero ![1, 0]
  have hn0 : HasWeakType Tn 1 1 Measure.count Measure.count c :=
    hasWeakType_one_one_translateInput_y hzero (-![1, 0])
  have hp := hp0.const_smul' (by norm_num : (1 : ℝ≥0∞) ≠ 0) (2 : ℂ)⁻¹
  have hn := hn0.const_smul' (by norm_num : (1 : ℝ≥0∞) ≠ 0) (-(2 : ℂ)⁻¹)
  have hadd := hasWeakType_one_one_add_low hp hn
  have haddc : HasWeakType (fun f x => (((2 : ℂ)⁻¹) • Tp) f x +
      ((-(2 : ℂ)⁻¹) • Tn) f x) 1 1 Measure.count Measure.count (2 * c) := by
    apply hasWeakType_twoIndex_mono_const hadd
    norm_num only [enorm_inv, enorm_neg]
    rw [← two_mul, ← mul_assoc]
    norm_num only []
    rw [show ‖(1 / 2 : ℂ)‖ₑ = (2 : ℝ≥0∞)⁻¹ by
      rw [enorm_eq_nnnorm]
      norm_num [ENNReal.coe_inv]]
    have h42 : (4 : ℝ≥0∞) * 2⁻¹ = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    rw [← mul_assoc, h42]
  intro f hf
  have heq : kernelConvolution (periodicKernel2 (b1A2LowModelX μ)) f =
      fun x => (((2 : ℂ)⁻¹) • Tp) f x + ((-(2 : ℂ)⁻¹) • Tn) f x := by
    funext x
    rw [kernelConvolution_b1A2LowModelX_eq_half_translate_x hμ hf x]
    simp only [Pi.smul_apply, smul_eq_mul, Tp, Tn]
    ring
  rw [heq]
  exact haddc f hf

/-- The existing zero-model CZ reduction is the only analytic input. -/
theorem hasWeakType_one_one_b1A2LowModelX_of_zero_cz_x {μ : ℝ} (hμ : 0 < μ)
    [Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4)]
    [IsTwoSidedKernel 4 (convolutionCZKernel
      (periodicKernel2 (b1A2LowModelZero μ)))] :
    HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelX μ))) 1 1
      Measure.count Measure.count (2 * (2 * ((C10_0_3 4 : ℝ≥0∞) + 2))) :=
  hasWeakType_one_one_b1A2LowModelX_of_zero_x hμ
    (hasWeakType_one_one_b1A2LowModelZero_of_cz hμ)

/-- Weak-(1,1) for the literal low X model with lattice doubling proved and
only the original zero-model CZ input remaining. -/
theorem hasWeakType_one_one_b1A2LowModelX_of_zero_cz_final {μ : ℝ} (hμ : 0 < μ)
    [IsTwoSidedKernel 4 (convolutionCZKernel
      (periodicKernel2 (b1A2LowModelZero μ)))] :
    HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelX μ))) 1 1
      Measure.count Measure.count (2 * (2 * ((C10_0_3 4 : ℝ≥0∞) + 2))) := by
  letI : Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4) :=
    twoIndexCountIsDoubling
  exact hasWeakType_one_one_b1A2LowModelX_of_zero_cz_x hμ

#print axioms b1A2LowModelX_eq_half_character_zero_x
#print axioms periodicKernel2_b1A2LowModelX_eq_half_shifts_x
#print axioms kernelConvolution_b1A2LowModelX_eq_half_translate_x
#print axioms hasWeakType_one_one_b1A2LowModelX_of_zero_x
#print axioms hasWeakType_one_one_b1A2LowModelX_of_zero_cz_final

end
end SquareIce.MassiveMultiplier
