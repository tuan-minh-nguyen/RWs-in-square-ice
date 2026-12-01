import SquareIce.Analysis.B1A1RawL2
import SquareIce.Analysis.B2A2RawL2
import SquareIce.Analysis.MixedSymbolDirectionalObstruction

set_option warningAsError true

/-!
# The literal mass-zero B2A2 multiplier on raw `ℓ²`

The positive-mass B2A2 Fourier multiplier has a directionally singular
zero-mass symbol.  This file uses that literal symbol (with Lean's quotient
value zero at the origin), proves its measurability and sharp uniform bound,
and constructs the resulting operator on all of raw `ℓ²(TwoIndex)`.  Matrix
coefficients are the Fourier coefficients of the same mass-zero symbol.
No continuous extension, summable-kernel replacement, or positive-mass
hypothesis is used.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal
open Filter MeasureTheory Set Complex AddCircle

noncomputable local instance b2A2MassZeroMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance b2A2MassZeroHaar : Measure.IsAddHaarMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance b2A2MassZeroProbability : IsProbabilityMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin

set_option maxHeartbeats 800000

/-- The sharp B1A1 bound also holds at nonnegative mass.  At a zero
resolvent denominator the numerator vanishes as well, and Lean's quotient is
zero. -/
theorem norm_firstMassiveSymbol_le_one_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (x y : ℝ) :
    ‖firstMassiveSymbol μ x y‖ ≤ 1 := by
  by_cases hq : massiveDenominator μ x y = 0
  · simp [firstMassiveSymbol, hq]
  have hden_nonneg : 0 ≤ massiveDenominator μ x y := by
    exact add_nonneg hμ (massiveLambda_nonneg x y)
  have hqpos : 0 < massiveDenominator μ x y :=
    lt_of_le_of_ne hden_nonneg (Ne.symm hq)
  unfold firstMassiveSymbol
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqpos]
  apply (div_le_one hqpos).2
  calc
    ‖massiveNumerator x y‖ ≤ massiveLambda x y :=
      norm_massiveNumerator_le_massiveLambda x y
    _ ≤ massiveDenominator μ x y := by
      unfold massiveDenominator
      linarith

/-- The literal B2A2 symbol is bounded by one for every nonnegative mass. -/
theorem norm_firstFamilyB2A2_le_one_of_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (x y : ℝ) :
    ‖firstFamilyB2A2 μ x y‖ ≤ 1 := by
  rw [firstFamilyB2A2_eq_neg_swap, norm_neg]
  exact norm_firstMassiveSymbol_le_one_of_nonneg hμ y x

/-- Period-one version of the mass-zero B2A2 bound. -/
theorem norm_periodicB2A2Coefficient_zero_le_one (x y : ℝ) :
    ‖periodicB2A2Coefficient 0 x y‖ ≤ 1 :=
  norm_firstFamilyB2A2_le_one_of_nonneg le_rfl _ _

/-- The mass-zero symbol remains measurable; no continuous extension at the
origin is asserted or needed. -/
lemma measurable_periodicB2A2Coefficient_zero :
    Measurable (Function.uncurry (periodicB2A2Coefficient 0)) := by
  have hx : Measurable (fun p : ℝ × ℝ => unitExp (2 * Real.pi * p.1)) :=
    contDiff_unitExp.continuous.measurable.comp (by fun_prop)
  have hy : Measurable (fun p : ℝ × ℝ => unitExp (2 * Real.pi * p.2)) :=
    contDiff_unitExp.continuous.measurable.comp (by fun_prop)
  have hden : Measurable (fun p : ℝ × ℝ =>
      ((massiveDenominator 0 (2 * Real.pi * p.1) (2 * Real.pi * p.2) : ℝ) : ℂ)) := by
    apply Complex.measurable_ofReal.comp
    unfold massiveDenominator massiveLambda
    fun_prop
  exact ((hy.sub measurable_const).mul
    (((hx.sub measurable_const).neg).mul (hy.add measurable_const))).div hden

lemma measurable_b2A2SymbolTorus_zero : Measurable (b2A2SymbolTorus 0) := by
  change Measurable (fun z : TwoTorus =>
    periodicB2A2Coefficient 0 (representative z 0) (representative z 1))
  have hp : Measurable (fun z : TwoTorus =>
      (representative z 0, representative z 1)) :=
    (measurable_representative 0).prodMk (measurable_representative 1)
  have h := measurable_periodicB2A2Coefficient_zero.comp hp
  exact h

lemma norm_b2A2SymbolTorus_zero_le_one (z : TwoTorus) :
    ‖b2A2SymbolTorus 0 z‖ ≤ 1 :=
  norm_periodicB2A2Coefficient_zero_le_one _ _

lemma memLp_b2A2SymbolTorus_zero_top :
    MemLp (b2A2SymbolTorus 0) ∞ (volume : Measure TwoTorus) :=
  memLp_top_of_bound measurable_b2A2SymbolTorus_zero.aestronglyMeasurable 1
    (Filter.Eventually.of_forall norm_b2A2SymbolTorus_zero_le_one)

/-- The literal mass-zero B2A2 symbol as an `L∞` vector. -/
def massZeroB2A2SymbolLp : Lp ℂ ∞ (volume : Measure TwoTorus) :=
  memLp_b2A2SymbolTorus_zero_top.toLp (b2A2SymbolTorus 0)

lemma norm_massZeroB2A2SymbolLp_le_one : ‖massZeroB2A2SymbolLp‖ ≤ 1 := by
  have hbound : ∀ᵐ z ∂(volume : Measure TwoTorus),
      ‖massZeroB2A2SymbolLp z‖ ≤ 1 := by
    filter_upwards [memLp_b2A2SymbolTorus_zero_top.coeFn_toLp] with z hz
    calc
      ‖massZeroB2A2SymbolLp z‖ = ‖b2A2SymbolTorus 0 z‖ := congrArg norm hz
      _ ≤ 1 := norm_b2A2SymbolTorus_zero_le_one z
  simpa using Lp.norm_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 1) hbound

/-- Multiplication by the literal singular mass-zero B2A2 symbol. -/
def massZeroB2A2TorusMultiplication : TwoL2 →L[ℂ] TwoL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 massZeroB2A2SymbolLp

lemma coeFn_massZeroB2A2TorusMultiplication (f : TwoL2) :
    ⇑(massZeroB2A2TorusMultiplication f) =ᵐ[volume]
      fun z => b2A2SymbolTorus 0 z * f z := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
      (r := (2 : ℝ≥0∞)) massZeroB2A2SymbolLp f,
    memLp_b2A2SymbolTorus_zero_top.coeFn_toLp] with z h hz
  calc
    massZeroB2A2TorusMultiplication f z = massZeroB2A2SymbolLp z * f z := by
      simpa [massZeroB2A2TorusMultiplication,
        ContinuousLinearMap.holderL_apply_apply] using h
    _ = b2A2SymbolTorus 0 z * f z := congrArg (fun w => w * f z) hz

lemma norm_massZeroB2A2TorusMultiplication_apply_le (f : TwoL2) :
    ‖massZeroB2A2TorusMultiplication f‖ ≤ ‖f‖ := by
  rw [massZeroB2A2TorusMultiplication, ContinuousLinearMap.holderL_apply_apply]
  calc
    ‖ContinuousLinearMap.holder 2 (ContinuousLinearMap.mul ℂ ℂ)
        massZeroB2A2SymbolLp f‖ ≤
        ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖massZeroB2A2SymbolLp‖ * ‖f‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * ‖massZeroB2A2SymbolLp‖ * ‖f‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le _ _
    _ = ‖massZeroB2A2SymbolLp‖ * ‖f‖ := by ring
    _ ≤ 1 * ‖f‖ :=
      mul_le_mul_of_nonneg_right norm_massZeroB2A2SymbolLp_le_one (norm_nonneg _)
    _ = ‖f‖ := one_mul _

local notation "ℱ₀" => (HilbertBasis.repr unitTwoFourierBasis)

/-- The literal singular mass-zero B2A2 Fourier multiplier on all raw `ℓ²`. -/
def massZeroB2A2MultiplierOperator :
    lp (fun _ : TwoIndex => ℂ) 2 →L[ℂ] lp (fun _ : TwoIndex => ℂ) 2 :=
  (ℱ₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (massZeroB2A2TorusMultiplication.comp
      (ℱ₀).symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma massZeroB2A2MultiplierOperator_apply (a : lp (fun _ : TwoIndex => ℂ) 2) :
    massZeroB2A2MultiplierOperator a =
      (ℱ₀) (massZeroB2A2TorusMultiplication ((ℱ₀).symm a)) := rfl

lemma norm_massZeroB2A2MultiplierOperator_apply_le
    (a : lp (fun _ : TwoIndex => ℂ) 2) :
    ‖massZeroB2A2MultiplierOperator a‖ ≤ ‖a‖ := by
  rw [massZeroB2A2MultiplierOperator_apply, (ℱ₀).norm_map]
  calc
    ‖massZeroB2A2TorusMultiplication ((ℱ₀).symm a)‖ ≤ ‖(ℱ₀).symm a‖ :=
      norm_massZeroB2A2TorusMultiplication_apply_le _
    _ = ‖a‖ := (ℱ₀).symm.norm_map a

/-- The mass-zero raw multiplier is a contraction. -/
theorem norm_massZeroB2A2MultiplierOperator_le_one :
    ‖massZeroB2A2MultiplierOperator‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  simpa using norm_massZeroB2A2MultiplierOperator_apply_le a

/-- Every matrix coefficient is the Fourier coefficient of the literal
mass-zero symbol, with the raw displacement `n-m`. -/
theorem massZeroB2A2MultiplierOperator_single (n m : TwoIndex) :
    massZeroB2A2MultiplierOperator (lp.single 2 m (1 : ℂ)) n =
      periodicB2A2Kernel 0 (n - m) := by
  rw [massZeroB2A2MultiplierOperator_apply]
  change unitTwoFourierBasis.repr (massZeroB2A2TorusMultiplication
    (unitTwoFourierBasis.repr.symm (lp.single 2 m (1 : ℂ)))) n = _
  rw [unitTwoFourierBasis.repr_symm_single, unitTwoFourierBasis_apply,
    unitTwoFourierBasis_repr_apply]
  unfold UnitAddTorus.mFourierCoeff periodicB2A2Kernel
  apply integral_congr_ae
  filter_upwards [coeFn_massZeroB2A2TorusMultiplication
      (UnitAddTorus.mFourierLp 2 m),
    UnitAddTorus.coeFn_mFourierLp 2 m] with z hmul hm
  rw [hmul, hm]
  simp only [smul_eq_mul]
  rw [show -(n - m) = -n + m by abel, UnitAddTorus.mFourier_add]
  ring

/-- On every raw `ℓ²` vector, the singular mass-zero multiplier is literal
raw convolution.  The proof does not assume absolute summability of the
kernel. -/
theorem kernelConvolution_periodicB2A2_zero_eq
    (a : lp (fun _ : TwoIndex => ℂ) 2) (n : TwoIndex) :
    kernelConvolution (periodicB2A2Kernel 0) (fun m => a m) n =
      massZeroB2A2MultiplierOperator a n := by
  let T := massZeroB2A2MultiplierOperator
  have ha : HasSum (fun m => lp.single 2 m (a m)) a :=
    lp.hasSum_single (by norm_num) a
  have hT : HasSum (fun m => T (lp.single 2 m (a m))) (T a) :=
    ha.map T T.continuous
  have hEval : HasSum
      (fun m => lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n
        (T (lp.single 2 m (a m))))
      (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T a)) :=
    hT.map (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n)
      (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n).continuous
  calc
    kernelConvolution (periodicB2A2Kernel 0) (fun m => a m) n =
        ∑' m, lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n
          (T (lp.single 2 m (a m))) := by
      apply tsum_congr
      intro m
      change periodicB2A2Kernel 0 (n - m) * a m =
        lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T (lp.single 2 m (a m)))
      let E := lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n
      have hs : lp.single (E := fun _ : TwoIndex => ℂ) 2 m (a m) =
          a m • lp.single (E := fun _ : TwoIndex => ℂ) 2 m (1 : ℂ) := by
        simpa using (lp.single_smul (E := fun _ : TwoIndex => ℂ) 2 m (a m) (1 : ℂ))
      symm
      calc
        E (T (lp.single 2 m (a m))) = E (T (a m • lp.single 2 m (1 : ℂ))) :=
          congrArg (fun v : lp (fun _ : TwoIndex => ℂ) 2 => E (T v)) hs
        _ = a m * E (T (lp.single 2 m (1 : ℂ))) := by simp [E]
        _ = a m * periodicB2A2Kernel 0 (n - m) := by
          rw [show E (T (lp.single 2 m (1 : ℂ))) =
            massZeroB2A2MultiplierOperator (lp.single 2 m (1 : ℂ)) n from rfl,
            massZeroB2A2MultiplierOperator_single]
        _ = periodicB2A2Kernel 0 (n - m) * a m := mul_comm _ _
    _ = lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T a) := hEval.tsum_eq
    _ = massZeroB2A2MultiplierOperator a n := rfl

/-- Strong `(2,2)` endpoint of the literal singular mass-zero raw B2A2
convolution, with constant one and no summability premise. -/
theorem hasStrongType_two_kernelConvolution_periodicB2A2_zero :
    HasStrongType (kernelConvolution (periodicB2A2Kernel 0)) 2 2
      Measure.count Measure.count 1 := by
  intro f hf
  let v := memLpTwoToLp hf
  let T := massZeroB2A2MultiplierOperator
  have hconv : kernelConvolution (periodicB2A2Kernel 0) f =
      (T v : TwoIndex → ℂ) := by
    funext n
    exact kernelConvolution_periodicB2A2_zero_eq v n
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hnorm_out : eLpNorm (kernelConvolution (periodicB2A2Kernel 0) f) 2
      Measure.count ^ 2 = ENNReal.ofReal (‖T v‖ ^ 2) := by
    rw [hconv, eLpNorm_two_count_eq_ofReal_norm_sq]
  have hnorm_in : eLpNorm f 2 Measure.count ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [← coe_memLpTwoToLp hf, eLpNorm_two_count_eq_ofReal_norm_sq]
  apply ENNReal.le_of_rpow_le (by norm_num : (0 : ℝ) < 2)
  simp only [ENNReal.rpow_ofNat]
  have hTC : ‖T v‖ ≤ ‖v‖ := norm_massZeroB2A2MultiplierOperator_apply_le v
  have hreal : ‖T v‖ ^ 2 ≤ (1 : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [norm_nonneg v, norm_nonneg (T v)]
  have he := ENNReal.ofReal_le_ofReal hreal
  calc
    eLpNorm (kernelConvolution (periodicB2A2Kernel 0) f) 2 Measure.count ^ 2 =
        ENNReal.ofReal (‖T v‖ ^ 2) := hnorm_out
    _ ≤ ENNReal.ofReal ((1 : ℝ) ^ 2 * ‖v‖ ^ 2) := he
    _ = (((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm f 2 Measure.count) ^ 2 := by
      rw [mul_pow, hnorm_in]
      calc
        ENNReal.ofReal ((1 : ℝ) ^ 2 * ‖v‖ ^ 2) =
            ENNReal.ofReal ((1 : ℝ) ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) :=
          ENNReal.ofReal_mul (sq_nonneg 1)
        _ = (((1 : ℝ≥0) : ℝ≥0∞) ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) := by
          norm_num

end
end SquareIce.MassiveMultiplier
