import SquareIce.Analysis.LowModelCZReduction
import SquareIce.Analysis.SecondOrderPeriodicKernel

/-!
# Bounded periodic Fourier symbols have mass-independent `L²` convolution bounds

This is the generic bounded-symbol step needed by all three low Riesz models.
The operator is built by Fourier conjugation with multiplication on the torus,
and is then identified pointwise with the literal raw `kernelConvolution`.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

/-- Use the same normalized Haar measure as `MassiveMultiplierL2`. -/
noncomputable local instance lowModelUnitAddCircleMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance lowModelUnitAddCircleIsAddHaarMeasure :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance lowModelUnitAddCircleIsProbabilityMeasure :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- A bounded continuous periodic symbol as an `L∞` torus vector. -/
def lowModelSymbolLp (m : ℝ → ℝ → ℂ) (hm : Continuous (Function.uncurry m))
    (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B) :
    Lp ℂ ∞ (volume : Measure TwoTorus) :=
  (memLp_top_of_bound (measurable_secondOrderTorusLift hm).aestronglyMeasurable B
    (Filter.Eventually.of_forall (norm_secondOrderTorusLift_le hB))).toLp
    (secondOrderTorusLift m)

lemma coeFn_lowModelSymbolLp (m : ℝ → ℝ → ℂ)
    (hm : Continuous (Function.uncurry m)) (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B) :
    ⇑(lowModelSymbolLp m hm B hB) =ᵐ[volume] secondOrderTorusLift m := by
  exact (memLp_top_of_bound (measurable_secondOrderTorusLift hm).aestronglyMeasurable B
    (Filter.Eventually.of_forall (norm_secondOrderTorusLift_le hB))).coeFn_toLp

lemma norm_lowModelSymbolLp_le (m : ℝ → ℝ → ℂ)
    (hm : Continuous (Function.uncurry m)) (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B) :
    ‖lowModelSymbolLp m hm B hB‖ ≤ B := by
  have hb : ∀ᵐ z ∂(volume : Measure TwoTorus),
      ‖lowModelSymbolLp m hm B hB z‖ ≤ B := by
    filter_upwards [coeFn_lowModelSymbolLp m hm B hB] with z hz
    rw [hz]
    exact norm_secondOrderTorusLift_le hB z
  simpa using Lp.norm_le_of_ae_bound B.coe_nonneg hb

/-- Multiplication by the bounded symbol on torus `L²`. -/
def lowModelTorusMultiplication (m : ℝ → ℝ → ℂ)
    (hm : Continuous (Function.uncurry m)) (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B) :
    TwoL2 →L[ℂ] TwoL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (lowModelSymbolLp m hm B hB)

lemma norm_lowModelTorusMultiplication_apply_le (m : ℝ → ℝ → ℂ)
    (hm : Continuous (Function.uncurry m)) (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B)
    (f : TwoL2) : ‖lowModelTorusMultiplication m hm B hB f‖ ≤ B * ‖f‖ := by
  rw [lowModelTorusMultiplication, ContinuousLinearMap.holderL_apply_apply]
  calc
    ‖ContinuousLinearMap.holder 2 (ContinuousLinearMap.mul ℂ ℂ)
        (lowModelSymbolLp m hm B hB) f‖ ≤
        ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖lowModelSymbolLp m hm B hB‖ * ‖f‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * ‖lowModelSymbolLp m hm B hB‖ * ‖f‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le _ _
    _ = ‖lowModelSymbolLp m hm B hB‖ * ‖f‖ := by ring
    _ ≤ B * ‖f‖ := mul_le_mul_of_nonneg_right (norm_lowModelSymbolLp_le m hm B hB)
      (norm_nonneg _)

lemma coeFn_lowModelTorusMultiplication (m : ℝ → ℝ → ℂ)
    (hm : Continuous (Function.uncurry m)) (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B)
    (f : TwoL2) : ⇑(lowModelTorusMultiplication m hm B hB f) =ᵐ[volume]
      fun z => secondOrderTorusLift m z * f z := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
      (r := (2 : ℝ≥0∞)) (lowModelSymbolLp m hm B hB) f,
    coeFn_lowModelSymbolLp m hm B hB] with z hmul hz
  calc
    lowModelTorusMultiplication m hm B hB f z = lowModelSymbolLp m hm B hB z * f z := by
      simpa [lowModelTorusMultiplication, ContinuousLinearMap.holderL_apply_apply] using hmul
    _ = secondOrderTorusLift m z * f z := congrArg (fun w : ℂ => w * f z) hz

/-- Fourier conjugation of bounded-symbol multiplication. -/
def lowModelMultiplierOperator (m : ℝ → ℝ → ℂ)
    (hm : Continuous (Function.uncurry m)) (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B) :
    lp (fun _ : TwoIndex => ℂ) 2 →L[ℂ] lp (fun _ : TwoIndex => ℂ) 2 :=
  (unitTwoFourierBasis.repr).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lowModelTorusMultiplication m hm B hB).comp
      (unitTwoFourierBasis.repr).symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma lowModelMultiplierOperator_apply (m : ℝ → ℝ → ℂ)
    (hm : Continuous (Function.uncurry m)) (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B)
    (a : lp (fun _ : TwoIndex => ℂ) 2) :
    lowModelMultiplierOperator m hm B hB a =
      unitTwoFourierBasis.repr (lowModelTorusMultiplication m hm B hB
        (unitTwoFourierBasis.repr.symm a)) := rfl

lemma norm_lowModelMultiplierOperator_apply_le (m : ℝ → ℝ → ℂ)
    (hm : Continuous (Function.uncurry m)) (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B)
    (a : lp (fun _ : TwoIndex => ℂ) 2) :
    ‖lowModelMultiplierOperator m hm B hB a‖ ≤ B * ‖a‖ := by
  rw [lowModelMultiplierOperator_apply, (unitTwoFourierBasis.repr).norm_map]
  calc
    ‖lowModelTorusMultiplication m hm B hB (unitTwoFourierBasis.repr.symm a)‖ ≤
        B * ‖unitTwoFourierBasis.repr.symm a‖ :=
      norm_lowModelTorusMultiplication_apply_le m hm B hB _
    _ = B * ‖a‖ := by rw [(unitTwoFourierBasis.repr).symm.norm_map]

/-- Matrix coefficients of the generic Fourier multiplier are the genuine
`periodicKernel2` coefficients of `m`. -/
theorem lowModelMultiplierOperator_single (m : ℝ → ℝ → ℂ)
    (hm : Continuous (Function.uncurry m)) (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B)
    (n k : TwoIndex) :
    lowModelMultiplierOperator m hm B hB (lp.single 2 k (1 : ℂ)) n =
      periodicKernel2 m (n - k) := by
  rw [periodicKernel2_eq_mFourierCoeff_secondOrderTorusLift hm]
  rw [lowModelMultiplierOperator_apply]
  change unitTwoFourierBasis.repr (lowModelTorusMultiplication m hm B hB
    (unitTwoFourierBasis.repr.symm (lp.single 2 k (1 : ℂ)))) n = _
  rw [unitTwoFourierBasis.repr_symm_single, unitTwoFourierBasis_apply,
    unitTwoFourierBasis_repr_apply]
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  filter_upwards [coeFn_lowModelTorusMultiplication m hm B hB
      (UnitAddTorus.mFourierLp 2 k), UnitAddTorus.coeFn_mFourierLp 2 k] with z hmul hz
  rw [hmul, hz]
  simp only [smul_eq_mul]
  rw [show -(n - k) = -n + k by abel, UnitAddTorus.mFourier_add]
  ring

/-- The generic bounded-symbol operator is literal raw kernel convolution on
all of `ℓ²`, with no finite-support restriction. -/
theorem kernelConvolution_periodicKernel2_eq_lowModelMultiplierOperator
    (m : ℝ → ℝ → ℂ) (hm : Continuous (Function.uncurry m)) (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B)
    (a : lp (fun _ : TwoIndex => ℂ) 2) (n : TwoIndex) :
    kernelConvolution (periodicKernel2 m) (fun k => a k) n =
      lowModelMultiplierOperator m hm B hB a n := by
  let T := lowModelMultiplierOperator m hm B hB
  have ha : HasSum (fun k => lp.single 2 k (a k)) a := lp.hasSum_single (by norm_num) a
  have hT : HasSum (fun k => T (lp.single 2 k (a k))) (T a) := ha.map T T.continuous
  have hEval : HasSum
      (fun k => lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T (lp.single 2 k (a k))))
      (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T a)) :=
    hT.map (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n)
      (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n).continuous
  calc
    kernelConvolution (periodicKernel2 m) (fun k => a k) n =
        ∑' k, lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T (lp.single 2 k (a k))) := by
      apply tsum_congr
      intro k
      change periodicKernel2 m (n - k) * a k =
        lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T (lp.single 2 k (a k)))
      let E := lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n
      have hs : lp.single (E := fun _ : TwoIndex => ℂ) 2 k (a k) =
          a k • lp.single (E := fun _ : TwoIndex => ℂ) 2 k (1 : ℂ) := by
        simpa using lp.single_smul (E := fun _ : TwoIndex => ℂ) 2 k (a k) (1 : ℂ)
      symm
      calc
        E (T (lp.single 2 k (a k))) = E (T (a k • lp.single 2 k (1 : ℂ))) :=
          congrArg (fun v : lp (fun _ : TwoIndex => ℂ) 2 => E (T v)) hs
        _ = a k * E (T (lp.single 2 k (1 : ℂ))) := by simp [E]
        _ = a k * periodicKernel2 m (n - k) := by
          rw [show E (T (lp.single 2 k (1 : ℂ))) = T (lp.single 2 k (1 : ℂ)) n from rfl,
            lowModelMultiplierOperator_single m hm B hB]
        _ = periodicKernel2 m (n - k) * a k := mul_comm _ _
    _ = lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T a) := hEval.tsum_eq
    _ = lowModelMultiplierOperator m hm B hB a n := rfl

/-- **Uniform strong `(2,2)` bound for raw convolution by a bounded
continuous periodic Fourier symbol.** -/
theorem hasStrongType_two_kernelConvolution_periodicKernel2
    (m : ℝ → ℝ → ℂ) (hm : Continuous (Function.uncurry m)) (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B) :
    HasStrongType (kernelConvolution (periodicKernel2 m)) 2 2
      Measure.count Measure.count (B : ℝ≥0∞) := by
  intro f hf
  let v := memLpTwoToLp hf
  let T := lowModelMultiplierOperator m hm B hB
  have hconv : kernelConvolution (periodicKernel2 m) f = (T v : TwoIndex → ℂ) := by
    funext n
    exact kernelConvolution_periodicKernel2_eq_lowModelMultiplierOperator m hm B hB v n
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hnorm_out : eLpNorm (kernelConvolution (periodicKernel2 m) f) 2
      Measure.count ^ 2 = ENNReal.ofReal (‖T v‖ ^ 2) := by
    rw [hconv, eLpNorm_two_count_eq_ofReal_norm_sq]
  have hnorm_in : eLpNorm f 2 Measure.count ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [← coe_memLpTwoToLp hf, eLpNorm_two_count_eq_ofReal_norm_sq]
  apply ENNReal.le_of_rpow_le (by norm_num : (0 : ℝ) < 2)
  simp only [ENNReal.rpow_ofNat]
  have hTC : ‖T v‖ ≤ (B : ℝ) * ‖v‖ := norm_lowModelMultiplierOperator_apply_le m hm B hB v
  have hreal : ‖T v‖ ^ 2 ≤ (B : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [norm_nonneg v, norm_nonneg (T v), B.coe_nonneg]
  calc
    eLpNorm (kernelConvolution (periodicKernel2 m) f) 2 Measure.count ^ 2 =
        ENNReal.ofReal (‖T v‖ ^ 2) := hnorm_out
    _ ≤ ENNReal.ofReal ((B : ℝ) ^ 2 * ‖v‖ ^ 2) := ENNReal.ofReal_le_ofReal hreal
    _ = (((B : ℝ≥0∞) * eLpNorm f 2 Measure.count) ^ 2) := by
      rw [mul_pow, hnorm_in]
      calc
        ENNReal.ofReal ((B : ℝ) ^ 2 * ‖v‖ ^ 2) =
            ENNReal.ofReal ((B : ℝ) ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) :=
          ENNReal.ofReal_mul (sq_nonneg _)
        _ = (B : ℝ≥0∞) ^ 2 * ENNReal.ofReal (‖v‖ ^ 2) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow B.coe_nonneg]

#print axioms lowModelMultiplierOperator_single
#print axioms kernelConvolution_periodicKernel2_eq_lowModelMultiplierOperator
#print axioms hasStrongType_two_kernelConvolution_periodicKernel2

end
end SquareIce.MassiveMultiplier
