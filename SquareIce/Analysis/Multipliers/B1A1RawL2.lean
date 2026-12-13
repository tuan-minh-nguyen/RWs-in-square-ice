import SquareIce.Analysis.Multipliers.LowFrequency.LowModelL2
import SquareIce.InfiniteVolume.MassiveStreamGradientCoefficients

/-!
# Mass-uniform raw `L²` bound for the literal `b₁A₁` channel

The pointwise estimate is global: the numerator of `firstMassiveSymbol` is
bounded by `massiveLambda`, so the literal symbol has norm at most one.  We
then construct its Fourier multiplier on `ℓ²(TwoIndex)` and identify it with
`kernelConvolution` of the exact period-one B1A1 coefficients.

This is a raw counting-measure strong `(2,2)` theorem.  It is not a weak
`(1,1)` theorem, a finite-`p` theorem away from `p = 2`, or an action-space
transference theorem.  No `64 / μ` kernel estimate is used.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal
open Filter MeasureTheory Set Complex AddCircle

/-- The same normalized Haar measure used by `MassiveMultiplierL2`. -/
noncomputable local instance b1A1RawL2MeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance b1A1RawL2Haar : Measure.IsAddHaarMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance b1A1RawL2Probability : IsProbabilityMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Exact squared-norm formula for the literal B1A1 numerator. -/
lemma normSq_massiveNumerator_b1A1 (x y : ℝ) :
    Complex.normSq (massiveNumerator x y) =
      (4 * Real.sin (x / 2) ^ 2) *
        ((4 * Real.sin (y / 2) ^ 2) * (4 * Real.cos (x / 2) ^ 2)) := by
  unfold massiveNumerator gradientComponent Transverse.A1
  rw [map_mul, map_mul, Transverse.normSq_unitExp_sub_one,
    Transverse.normSq_unitExp_sub_one, Transverse.normSq_unitExp_add_one]

/-- Sine-square form of the denominator's massless part. -/
lemma massiveLambda_eq_sin_sq_b1A1 (x y : ℝ) :
    massiveLambda x y = 4 * Real.sin (x / 2) ^ 2 + 4 * Real.sin (y / 2) ^ 2 := by
  unfold massiveLambda
  rw [Transverse.cos_eq_one_sub_two_sin_sq, Transverse.cos_eq_one_sub_two_sin_sq]
  ring

/-- The literal B1A1 numerator is bounded by the massless denominator.
This uses `2ab ≤ a²+b²` and `‖e^(ix)+1‖ ≤ 2`; there is no restriction to a
fundamental frequency square. -/
theorem norm_massiveNumerator_le_massiveLambda (x y : ℝ) :
    ‖massiveNumerator x y‖ ≤ massiveLambda x y := by
  have ha : 0 ≤ Real.sin (x / 2) ^ 2 := sq_nonneg _
  have hb : 0 ≤ Real.sin (y / 2) ^ 2 := sq_nonneg _
  have hc : Real.cos (x / 2) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (x / 2), sq_nonneg (Real.sin (x / 2))]
  have hprod : 4 * (Real.sin (x / 2) ^ 2 * Real.sin (y / 2) ^ 2) *
      Real.cos (x / 2) ^ 2 ≤
      4 * (Real.sin (x / 2) ^ 2 * Real.sin (y / 2) ^ 2) := by
    have hnonneg : 0 ≤ 4 * (Real.sin (x / 2) ^ 2 * Real.sin (y / 2) ^ 2) := by
      positivity
    nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hc)]
  have hamgm : 4 * (Real.sin (x / 2) ^ 2 * Real.sin (y / 2) ^ 2) ≤
      (Real.sin (x / 2) ^ 2 + Real.sin (y / 2) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (Real.sin (x / 2) ^ 2 - Real.sin (y / 2) ^ 2)]
  have hsq : ‖massiveNumerator x y‖ ^ 2 ≤ massiveLambda x y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_massiveNumerator_b1A1,
      massiveLambda_eq_sin_sq_b1A1]
    nlinarith
  nlinarith [norm_nonneg (massiveNumerator x y), massiveLambda_nonneg x y]

/-- Global mass-uniform bound `1` for the literal B1A1 symbol. -/
theorem norm_firstMassiveSymbol_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖firstMassiveSymbol μ x y‖ ≤ 1 := by
  have hq : 0 < massiveDenominator μ x y := massiveDenominator_pos hμ
  unfold firstMassiveSymbol
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  apply (div_le_one hq).2
  calc
    ‖massiveNumerator x y‖ ≤ massiveLambda x y :=
      norm_massiveNumerator_le_massiveLambda x y
    _ ≤ massiveDenominator μ x y := by
      unfold massiveDenominator
      linarith

/-- The literal period-one B1A1 symbol evaluated on the standard torus
representatives. -/
def massiveB1A1SymbolTorus (μ : ℝ) : TwoTorus → ℂ :=
  secondOrderTorusLift (periodicB1A1Coefficient μ)

lemma measurable_massiveB1A1SymbolTorus {μ : ℝ} (hμ : 0 < μ) :
    Measurable (massiveB1A1SymbolTorus μ) := by
  exact measurable_secondOrderTorusLift
    (contDiff_periodicB1A1Coefficient hμ).continuous

lemma norm_massiveB1A1SymbolTorus_le {μ : ℝ} (hμ : 0 < μ) (z : TwoTorus) :
    ‖massiveB1A1SymbolTorus μ z‖ ≤ 1 := by
  exact norm_firstMassiveSymbol_le_one hμ _ _

lemma memLp_massiveB1A1SymbolTorus_top {μ : ℝ} (hμ : 0 < μ) :
    MemLp (massiveB1A1SymbolTorus μ) ∞ (volume : Measure TwoTorus) :=
  memLp_top_of_bound (measurable_massiveB1A1SymbolTorus hμ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_massiveB1A1SymbolTorus_le hμ))

/-- The literal B1A1 symbol as an `L∞` vector. -/
def massiveB1A1SymbolLp (μ : ℝ) (hμ : 0 < μ) :
    Lp ℂ ∞ (volume : Measure TwoTorus) :=
  (memLp_massiveB1A1SymbolTorus_top hμ).toLp (massiveB1A1SymbolTorus μ)

private lemma periodicB1A1Coefficient_bound_on_cell {μ : ℝ} (hμ : 0 < μ) :
    ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖periodicB1A1Coefficient μ x y‖ ≤ 1 :=
  fun _ _ _ _ => norm_firstMassiveSymbol_le_one hμ _ _

lemma norm_massiveB1A1SymbolLp_le {μ : ℝ} (hμ : 0 < μ) :
    ‖massiveB1A1SymbolLp μ hμ‖ ≤ 1 :=
  norm_lowModelSymbolLp_le (periodicB1A1Coefficient μ)
    (contDiff_periodicB1A1Coefficient hμ).continuous 1 (periodicB1A1Coefficient_bound_on_cell hμ)

/-- Multiplication by the actual B1A1 symbol on torus `L²`. -/
def massiveB1A1TorusMultiplication (μ : ℝ) (hμ : 0 < μ) : TwoL2 →L[ℂ] TwoL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (massiveB1A1SymbolLp μ hμ)

lemma coeFn_massiveB1A1TorusMultiplication {μ : ℝ} (hμ : 0 < μ) (f : TwoL2) :
    ⇑(massiveB1A1TorusMultiplication μ hμ f) =ᵐ[volume]
      fun z => massiveB1A1SymbolTorus μ z * f z :=
  coeFn_lowModelTorusMultiplication (periodicB1A1Coefficient μ)
    (contDiff_periodicB1A1Coefficient hμ).continuous 1 (periodicB1A1Coefficient_bound_on_cell hμ) f

lemma norm_massiveB1A1TorusMultiplication_apply_le {μ : ℝ} (hμ : 0 < μ)
    (f : TwoL2) : ‖massiveB1A1TorusMultiplication μ hμ f‖ ≤ ‖f‖ := by
  have h := norm_lowModelTorusMultiplication_apply_le (periodicB1A1Coefficient μ)
    (contDiff_periodicB1A1Coefficient hμ).continuous 1 (periodicB1A1Coefficient_bound_on_cell hμ) f
  rw [NNReal.coe_one, one_mul] at h
  exact h

local notation "ℱ₁₁" => (HilbertBasis.repr unitTwoFourierBasis)

/-- The genuine B1A1 Fourier multiplier on all of `ℓ²(TwoIndex)`. -/
def massiveB1A1MultiplierOperator (μ : ℝ) (hμ : 0 < μ) :
    lp (fun _ : TwoIndex => ℂ) 2 →L[ℂ] lp (fun _ : TwoIndex => ℂ) 2 :=
  (ℱ₁₁).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((massiveB1A1TorusMultiplication μ hμ).comp
      (ℱ₁₁).symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma massiveB1A1MultiplierOperator_apply {μ : ℝ} (hμ : 0 < μ)
    (a : lp (fun _ : TwoIndex => ℂ) 2) :
    massiveB1A1MultiplierOperator μ hμ a =
      (ℱ₁₁) (massiveB1A1TorusMultiplication μ hμ ((ℱ₁₁).symm a)) := rfl

lemma norm_massiveB1A1MultiplierOperator_apply_le {μ : ℝ} (hμ : 0 < μ)
    (a : lp (fun _ : TwoIndex => ℂ) 2) :
    ‖massiveB1A1MultiplierOperator μ hμ a‖ ≤ ‖a‖ := by
  have h := norm_lowModelMultiplierOperator_apply_le (periodicB1A1Coefficient μ)
    (contDiff_periodicB1A1Coefficient hμ).continuous 1 (periodicB1A1Coefficient_bound_on_cell hμ) a
  rw [NNReal.coe_one, one_mul] at h
  exact h

/-- Mass-uniform operator-norm bound for the literal B1A1 multiplier. -/
theorem norm_massiveB1A1MultiplierOperator_le {μ : ℝ} (hμ : 0 < μ) :
    ‖massiveB1A1MultiplierOperator μ hμ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  simpa using norm_massiveB1A1MultiplierOperator_apply_le hμ a

/-- Exact Fourier-coefficient kernel of the literal B1A1 symbol. -/
def massiveB1A1Kernel (μ : ℝ) (k : TwoIndex) : ℂ :=
  UnitAddTorus.mFourierCoeff (massiveB1A1SymbolTorus μ) k

/-- Exact identification with the project's period-one B1A1 coefficients. -/
theorem massiveB1A1Kernel_eq_periodicKernel2 {μ : ℝ} (hμ : 0 < μ)
    (k : TwoIndex) :
    massiveB1A1Kernel μ k = periodicKernel2 (periodicB1A1Coefficient μ) k := by
  symm
  exact periodicKernel2_eq_mFourierCoeff_lift
    (contDiff_periodicB1A1Coefficient hμ).continuous k

/-- Every matrix entry has the intended displacement and Fourier sign. -/
theorem massiveB1A1MultiplierOperator_single {μ : ℝ} (hμ : 0 < μ)
    (n m : TwoIndex) :
    massiveB1A1MultiplierOperator μ hμ (lp.single 2 m (1 : ℂ)) n =
      massiveB1A1Kernel μ (n - m) := by
  rw [massiveB1A1Kernel_eq_periodicKernel2 hμ]
  exact lowModelMultiplierOperator_single (periodicB1A1Coefficient μ)
    (contDiff_periodicB1A1Coefficient hμ).continuous 1 (periodicB1A1Coefficient_bound_on_cell hμ) n m

theorem summable_massiveB1A1Kernel {μ : ℝ} (hμ : 0 < μ) :
    Summable (massiveB1A1Kernel μ) := by
  apply (summable_periodicKernel2_periodicB1A1Coefficient hμ).congr
  intro k
  exact (massiveB1A1Kernel_eq_periodicKernel2 hμ k).symm

/-- The reflected lattice coefficient used by the actual stream response is
exactly the raw B1A1 kernel, with the stated reflection and reindexing. -/
theorem reflectedB1A1_eq_massiveB1A1Kernel_reindexed {μ : ℝ} (hμ : 0 < μ)
    (z : InfiniteVolume.Lattice) :
    InfiniteVolume.PhaseAugmented.StreamResolvent.reflectedB1A1 μ z =
      massiveB1A1Kernel μ ((finTwoArrowEquiv ℤ).symm (-z)) := by
  change periodicKernel2 (periodicB1A1Coefficient μ)
    ((finTwoArrowEquiv ℤ).symm (-z)) = _
  exact (massiveB1A1Kernel_eq_periodicKernel2 hμ _).symm

/-- The Fourier multiplier is literal raw B1A1 convolution on every `ℓ²`
vector, with no finite-support assumption. -/
theorem kernelConvolution_massiveB1A1_eq {μ : ℝ} (hμ : 0 < μ)
    (a : lp (fun _ : TwoIndex => ℂ) 2) (n : TwoIndex) :
    kernelConvolution (massiveB1A1Kernel μ) (fun m => a m) n =
      massiveB1A1MultiplierOperator μ hμ a n := by
  rw [funext (massiveB1A1Kernel_eq_periodicKernel2 hμ)]
  exact kernelConvolution_periodicKernel2_eq_lowModelMultiplierOperator (periodicB1A1Coefficient μ)
    (contDiff_periodicB1A1Coefficient hμ).continuous 1 (periodicB1A1Coefficient_bound_on_cell hμ) a n

/-- **Raw mass-uniform strong `(2,2)` bound for literal B1A1.** -/
theorem hasStrongType_two_kernelConvolution_massiveB1A1 {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (massiveB1A1Kernel μ)) 2 2
      Measure.count Measure.count 1 := by
  rw [funext (massiveB1A1Kernel_eq_periodicKernel2 hμ)]
  exact hasStrongType_two_kernelConvolution_periodicKernel2 (periodicB1A1Coefficient μ)
    (contDiff_periodicB1A1Coefficient hμ).continuous 1 (periodicB1A1Coefficient_bound_on_cell hμ)

/-- The corresponding weak `(2,2)` input, without changing the constant. -/
theorem hasWeakType_two_kernelConvolution_massiveB1A1 {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (massiveB1A1Kernel μ)) 2 2
      Measure.count Measure.count 1 :=
  (hasStrongType_two_kernelConvolution_massiveB1A1 hμ).hasWeakType (by norm_num)

end
end SquareIce.MassiveMultiplier
