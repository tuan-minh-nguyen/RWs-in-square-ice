import SquareIce.Analysis.O2SecondScalarMassMatchedSaturation
import SquareIce.Analysis.SecondFamilyMassZeroScalarStrong

set_option warningAsError true
set_option maxHeartbeats 800000

/-!
# The second scaled scalar multiplier and its moving-frequency obstruction

This file treats the literal second coordinate `√μ A₂/(μ+Λ)` of `eq:mul2`.
We construct its multiplication operator on torus `L²`, conjugate it by the
native two-dimensional Fourier basis, identify every matrix coefficient with
the untruncated square-lattice kernel, and prove that its raw `ℓ²` operator
norm is exactly one for `0 < μ ≤ 4`.

The saturating frequency moves with the mass. Consequently no positive mass
sequence tending to zero gives operator-norm convergence to the zero operator.
This is a high-frequency obstruction to uniform approximation, not a denial of
the separately proved strong fixed-vector limit on the nonperiodic augmented
action. No mass-zero summable kernel, periodic physical model, or alternate
norm is introduced.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal
open Filter MeasureTheory Set Complex AddCircle

/-- Use normalized Haar measure, exactly as in the native Fourier multiplier. -/
noncomputable local instance secondScalar2UnitAddCircleMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance secondScalar2UnitAddCircleHaar :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance secondScalar2UnitAddCircleProbability :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace SquareIce.MassiveMultiplier.SecondScalar2MassMatchedSaturation

open SquareIce MassiveMultiplier Transverse DiscreteMikhlin
open MassiveMultiplier.MassZeroSecondScalarStrong
open MassiveMultiplier.SecondScalarMassMatchedSaturation

noncomputable section

/-- The second scaled scalar symbol is continuous on the native two-torus for
every positive mass. -/
lemma continuous_secondScalarSymbol2Torus {μ : ℝ} (hμ : 0 < μ) :
    Continuous (secondScalarSymbol2Torus μ) := by
  let F := secondScalarContinuousSymbol2 μ hμ
  have heq : secondScalarSymbol2Torus μ = fun z => F z := by
    funext z
    rw [secondScalarContinuousSymbol2_apply]
  rw [heq]
  exact F.continuous

lemma measurable_secondScalarSymbol2Torus {μ : ℝ} (hμ : 0 < μ) :
    Measurable (secondScalarSymbol2Torus μ) :=
  (continuous_secondScalarSymbol2Torus hμ).measurable

/-- The existing mass-uniform pointwise bound for the literal second symbol. -/
lemma norm_secondScalarSymbol2Torus_le {μ : ℝ} (hμ : 0 < μ) (z : TwoTorus) :
    ‖secondScalarSymbol2Torus μ z‖ ≤ 1 :=
  norm_periodicSecondSymbol2_le hμ _ _

lemma memLp_secondScalarSymbol2Torus_top {μ : ℝ} (hμ : 0 < μ) :
    MemLp (secondScalarSymbol2Torus μ) ∞ (volume : Measure TwoTorus) :=
  memLp_top_of_bound (measurable_secondScalarSymbol2Torus hμ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_secondScalarSymbol2Torus_le hμ))

/-- The second scaled scalar symbol as an `L∞` vector. -/
def secondScalarSymbol2Lp (μ : ℝ) (hμ : 0 < μ) :
    Lp ℂ ∞ (volume : Measure TwoTorus) :=
  (memLp_secondScalarSymbol2Torus_top hμ).toLp (secondScalarSymbol2Torus μ)

lemma norm_secondScalarSymbol2Lp_le {μ : ℝ} (hμ : 0 < μ) :
    ‖secondScalarSymbol2Lp μ hμ‖ ≤ 1 := by
  have hbound : ∀ᵐ z ∂(volume : Measure TwoTorus),
      ‖secondScalarSymbol2Lp μ hμ z‖ ≤ 1 := by
    filter_upwards [(memLp_secondScalarSymbol2Torus_top hμ).coeFn_toLp] with z hz
    calc
      ‖secondScalarSymbol2Lp μ hμ z‖ = ‖secondScalarSymbol2Torus μ z‖ :=
        congrArg norm hz
      _ ≤ 1 := norm_secondScalarSymbol2Torus_le hμ z
  simpa using Lp.norm_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 1) hbound

/-- Multiplication by the literal second scaled scalar symbol on torus `L²`. -/
def secondScalar2TorusMultiplication (μ : ℝ) (hμ : 0 < μ) : TwoL2 →L[ℂ] TwoL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (secondScalarSymbol2Lp μ hμ)

lemma coeFn_secondScalar2TorusMultiplication {μ : ℝ} (hμ : 0 < μ) (f : TwoL2) :
    ⇑(secondScalar2TorusMultiplication μ hμ f) =ᵐ[volume]
      fun z => secondScalarSymbol2Torus μ z * f z := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
      (r := (2 : ℝ≥0∞)) (secondScalarSymbol2Lp μ hμ) f,
    (memLp_secondScalarSymbol2Torus_top hμ).coeFn_toLp] with z h hz
  calc
    secondScalar2TorusMultiplication μ hμ f z = secondScalarSymbol2Lp μ hμ z * f z := by
      simpa [secondScalar2TorusMultiplication, ContinuousLinearMap.holderL_apply_apply] using h
    _ = secondScalarSymbol2Torus μ z * f z := congrArg (fun w => w * f z) hz

lemma norm_secondScalar2TorusMultiplication_apply_le {μ : ℝ} (hμ : 0 < μ) (f : TwoL2) :
    ‖secondScalar2TorusMultiplication μ hμ f‖ ≤ ‖f‖ := by
  rw [secondScalar2TorusMultiplication, ContinuousLinearMap.holderL_apply_apply]
  calc
    ‖ContinuousLinearMap.holder 2 (ContinuousLinearMap.mul ℂ ℂ)
        (secondScalarSymbol2Lp μ hμ) f‖ ≤
        ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖secondScalarSymbol2Lp μ hμ‖ * ‖f‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * ‖secondScalarSymbol2Lp μ hμ‖ * ‖f‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le _ _
    _ = ‖secondScalarSymbol2Lp μ hμ‖ * ‖f‖ := by ring
    _ ≤ 1 * ‖f‖ :=
      mul_le_mul_of_nonneg_right (norm_secondScalarSymbol2Lp_le hμ) (norm_nonneg _)
    _ = ‖f‖ := one_mul _

/-- The native two-dimensional Fourier unitary. -/
local notation "ℱ₂" => (HilbertBasis.repr unitTwoFourierBasis)

/-- The literal `√μ A₂/(μ+Λ)` Fourier multiplier on all of raw `ℓ²(ℤ²)`. -/
def secondFamilyMultiplierOperator2 (μ : ℝ) (hμ : 0 < μ) :
    lp (fun _ : TwoIndex => ℂ) 2 →L[ℂ] lp (fun _ : TwoIndex => ℂ) 2 :=
  (ℱ₂).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((secondScalar2TorusMultiplication μ hμ).comp
      (ℱ₂).symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma secondFamilyMultiplierOperator2_apply {μ : ℝ} (hμ : 0 < μ)
    (a : lp (fun _ : TwoIndex => ℂ) 2) :
    secondFamilyMultiplierOperator2 μ hμ a =
      (ℱ₂) (secondScalar2TorusMultiplication μ hμ ((ℱ₂).symm a)) := rfl

/-- The literal second scaled scalar multiplier is a contraction on raw `ℓ²`,
uniformly in every positive mass. -/
theorem norm_secondFamilyMultiplierOperator2_le {μ : ℝ} (hμ : 0 < μ) :
    ‖secondFamilyMultiplierOperator2 μ hμ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  rw [secondFamilyMultiplierOperator2_apply, (ℱ₂).norm_map]
  calc
    ‖secondScalar2TorusMultiplication μ hμ ((ℱ₂).symm a)‖ ≤ ‖(ℱ₂).symm a‖ :=
      norm_secondScalar2TorusMultiplication_apply_le hμ _
    _ = ‖a‖ := (ℱ₂).symm.norm_map a
    _ = 1 * ‖a‖ := by ring

/-- Every matrix coefficient is the coefficient of the literal untruncated
second square-lattice kernel at displacement `n-m`. -/
theorem secondFamilyMultiplierOperator2_single {μ : ℝ} (hμ : 0 < μ)
    (n m : TwoIndex) :
    secondFamilyMultiplierOperator2 μ hμ (lp.single 2 m (1 : ℂ)) n =
      periodicSecondSymbol2Kernel μ (n - m) := by
  rw [secondFamilyMultiplierOperator2_apply]
  change unitTwoFourierBasis.repr (secondScalar2TorusMultiplication μ hμ
    (unitTwoFourierBasis.repr.symm (lp.single 2 m (1 : ℂ)))) n = _
  rw [unitTwoFourierBasis.repr_symm_single, unitTwoFourierBasis_apply,
    unitTwoFourierBasis_repr_apply]
  unfold UnitAddTorus.mFourierCoeff periodicSecondSymbol2Kernel
  apply integral_congr_ae
  filter_upwards [coeFn_secondScalar2TorusMultiplication hμ (UnitAddTorus.mFourierLp 2 m),
    UnitAddTorus.coeFn_mFourierLp 2 m] with z hmul hm
  unfold secondScalarSymbol2Torus at hmul
  rw [hmul, hm]
  simp only [smul_eq_mul]
  rw [show -(n - m) = -n + m by abel, UnitAddTorus.mFourier_add]
  ring

/-- The exact source sign in the coordinate swap between the two scalar
symbols, retained rather than treating the coordinates as identical. -/
lemma periodicSecondSymbol2_eq_neg_swap (μ x y : ℝ) :
    periodicSecondSymbol2 μ x y = -periodicSecondSymbol1 μ y x := by
  unfold periodicSecondSymbol2 periodicSecondSymbol1
  exact secondMassiveSymbol2_swap μ _ _

/-- Sharpness of the uniform bound for the second scalar symbol at the swapped
mass-matched frequency. -/
theorem norm_periodicSecondSymbol2_massMatched {μ : ℝ}
    (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    ‖periodicSecondSymbol2 μ (massMatchedFrequency μ) 1‖ = 1 := by
  rw [periodicSecondSymbol2_eq_neg_swap, norm_neg]
  exact norm_periodicSecondSymbol1_massMatched hμ hμ4

/-- The swapped mass-matched point on the native two-torus. -/
def massMatchedTorus2 (μ : ℝ) : TwoTorus :=
  ![((massMatchedFrequency μ : ℝ) : UnitAddCircle), ((1 : ℝ) : UnitAddCircle)]

lemma representative_massMatchedTorus2_zero {μ : ℝ}
    (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    representative (massMatchedTorus2 μ) 0 = massMatchedFrequency μ := by
  have hx : massMatchedFrequency μ ∈ Set.Ioc (0 : ℝ) (0 + 1) := by
    exact ⟨massMatchedFrequency_pos hμ,
      by simpa using massMatchedFrequency_le_one hμ hμ4⟩
  unfold representative massMatchedTorus2
  simp only [Matrix.cons_val_zero]
  change (((AddCircle.equivIoc (1 : ℝ) 0
    ((massMatchedFrequency μ : ℝ) : UnitAddCircle)) : Set.Ioc (0 : ℝ) (0 + 1)) : ℝ) =
      massMatchedFrequency μ
  rw [AddCircle.equivIoc_coe_eq hx]

lemma representative_massMatchedTorus2_one (μ : ℝ) :
    representative (massMatchedTorus2 μ) 1 = 1 := by
  unfold representative massMatchedTorus2
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [AddCircle.equivIoc_coe_eq (by norm_num : (1 : ℝ) ∈ Set.Ioc 0 (0 + 1))]

theorem norm_secondScalarSymbol2Torus_massMatched {μ : ℝ}
    (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    ‖secondScalarSymbol2Torus μ (massMatchedTorus2 μ)‖ = 1 := by
  unfold secondScalarSymbol2Torus
  rw [representative_massMatchedTorus2_zero hμ hμ4,
    representative_massMatchedTorus2_one]
  exact norm_periodicSecondSymbol2_massMatched hμ hμ4

/-- Positive-measure neighbourhood test for multiplication by the literal
second symbol. Continuity converts pointwise saturation into an operator-norm
lower bound. -/
private lemma le_norm_secondScalar2TorusMultiplication_of_lt {μ : ℝ} (hμ : 0 < μ)
    {z : TwoTorus} {c : ℝ} (hc : c < ‖secondScalarSymbol2Torus μ z‖) :
    c ≤ ‖secondScalar2TorusMultiplication μ hμ‖ := by
  by_cases hc0 : 0 ≤ c
  · have hev : ∀ᶠ y in 𝓝 z, c < ‖secondScalarSymbol2Torus μ y‖ :=
      (continuous_secondScalarSymbol2Torus hμ).continuousAt.norm.eventually
        (Ioi_mem_nhds hc)
    rcases mem_nhds_iff.mp hev with ⟨U, hUsub, hUopen, hzU⟩
    have hUmeas : MeasurableSet U := hUopen.measurableSet
    have hUpos : 0 < (volume : Measure TwoTorus) U :=
      hUopen.measure_pos volume ⟨z, hzU⟩
    have hUne : (volume : Measure TwoTorus) U ≠ 0 := hUpos.ne'
    let f : TwoL2 := indicatorConstLp 2 hUmeas (measure_ne_top _ _) (1 : ℂ)
    have hreal : 0 < (volume : Measure TwoTorus).real U :=
      ENNReal.toReal_pos hUne (measure_ne_top _ _)
    have hfpos : 0 < ‖f‖ := by
      rw [show ‖f‖ = ‖(1 : ℂ)‖ * (volume : Measure TwoTorus).real U ^
        (1 / (2 : ℝ≥0∞).toReal) from norm_indicatorConstLp' (by norm_num) hUne]
      simpa using Real.rpow_pos_of_pos hreal (1 / (2 : ℝ≥0∞).toReal)
    have hpoint : ∀ᵐ y ∂(volume : Measure TwoTorus),
        ‖((c : ℂ) • f) y‖ ≤ ‖secondScalar2TorusMultiplication μ hμ f y‖ := by
      filter_upwards [coeFn_secondScalar2TorusMultiplication hμ f,
        indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (s := U)
          (c := (1 : ℂ)) (hs := hUmeas) (hμs := measure_ne_top _ _),
        Lp.coeFn_smul (c : ℂ) f] with y hmlt hfy hsy
      dsimp [f] at hsy hfy ⊢
      rw [hsy, hmlt, hfy]
      by_cases hyU : y ∈ U
      · rw [Set.indicator_of_mem hyU]
        simp only [mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
        exact (hUsub hyU).le
      · simp [Set.indicator_of_notMem hyU]
    have hnorm : c * ‖f‖ ≤ ‖secondScalar2TorusMultiplication μ hμ‖ * ‖f‖ := by
      calc
        c * ‖f‖ = ‖(c : ℂ) • f‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
        _ ≤ ‖secondScalar2TorusMultiplication μ hμ f‖ := Lp.norm_le_norm_of_ae_le hpoint
        _ ≤ ‖secondScalar2TorusMultiplication μ hμ‖ * ‖f‖ :=
          (secondScalar2TorusMultiplication μ hμ).le_opNorm f
    exact le_of_mul_le_mul_right hnorm hfpos
  · exact (le_of_not_ge hc0).trans (norm_nonneg _)

lemma one_le_norm_secondScalar2TorusMultiplication {μ : ℝ}
    (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    1 ≤ ‖secondScalar2TorusMultiplication μ hμ‖ := by
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  apply le_norm_secondScalar2TorusMultiplication_of_lt hμ (z := massMatchedTorus2 μ)
  rw [norm_secondScalarSymbol2Torus_massMatched hμ hμ4]
  exact hc

/-- The second torus multiplication operator has sharp norm one. -/
theorem norm_secondScalar2TorusMultiplication {μ : ℝ}
    (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    ‖secondScalar2TorusMultiplication μ hμ‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro f
    simpa using norm_secondScalar2TorusMultiplication_apply_le hμ f
  · exact one_le_norm_secondScalar2TorusMultiplication hμ hμ4

/-- Fourier conjugation transports the lower norm bound to the raw lattice. -/
lemma norm_secondScalar2TorusMultiplication_le_multiplierOperator2 {μ : ℝ}
    (hμ : 0 < μ) :
    ‖secondScalar2TorusMultiplication μ hμ‖ ≤ ‖secondFamilyMultiplierOperator2 μ hμ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  let a := HilbertBasis.repr unitTwoFourierBasis f
  have hnorm := (secondFamilyMultiplierOperator2 μ hμ).le_opNorm a
  rw [secondFamilyMultiplierOperator2_apply] at hnorm
  change ‖unitTwoFourierBasis.repr (secondScalar2TorusMultiplication μ hμ
    (unitTwoFourierBasis.repr.symm a))‖ ≤ _ at hnorm
  simp only [a, LinearIsometryEquiv.symm_apply_apply,
    (HilbertBasis.repr unitTwoFourierBasis).norm_map] at hnorm
  exact hnorm

theorem one_le_norm_secondFamilyMultiplierOperator2 {μ : ℝ}
    (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    1 ≤ ‖secondFamilyMultiplierOperator2 μ hμ‖ :=
  (one_le_norm_secondScalar2TorusMultiplication hμ hμ4).trans
    (norm_secondScalar2TorusMultiplication_le_multiplierOperator2 hμ)

/-- **Sharp raw `ℓ²` norm of the literal second scalar multiplier.** -/
theorem norm_secondFamilyMultiplierOperator2 {μ : ℝ}
    (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    ‖secondFamilyMultiplierOperator2 μ hμ‖ = 1 :=
  le_antisymm (norm_secondFamilyMultiplierOperator2_le hμ)
    (one_le_norm_secondFamilyMultiplierOperator2 hμ hμ4)

/-- Along every positive mass sequence tending to zero, the sharp norm-one
formula applies at every sufficiently large index. -/
theorem eventually_norm_secondFamilyMultiplierOperator2
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ‖secondFamilyMultiplierOperator2 (μ n) (hμpos n)‖ = 1 := by
  have hsmall : ∀ᶠ n in atTop, μ n < 4 :=
    hμ.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hsmall] with n hn
  exact norm_secondFamilyMultiplierOperator2 (hμpos n) hn.le

/-- The moving mass-matched frequencies rule out operator-norm convergence to
zero along every admissible mass sequence. -/
theorem not_tendsto_secondFamilyMultiplierOperator2_zero
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ¬ Tendsto (fun n => secondFamilyMultiplierOperator2 (μ n) (hμpos n)) atTop (𝓝 0) := by
  intro ht
  have hnorm : Tendsto (fun n => ‖secondFamilyMultiplierOperator2 (μ n) (hμpos n)‖)
      atTop (𝓝 0) := by simpa using ht.norm
  have hsmall : ∀ᶠ n in atTop, μ n < 4 :=
    hμ.eventually (Iio_mem_nhds (by norm_num))
  have hone : ∀ᶠ n in atTop,
      1 ≤ ‖secondFamilyMultiplierOperator2 (μ n) (hμpos n)‖ := by
    filter_upwards [hsmall] with n hn
    exact one_le_norm_secondFamilyMultiplierOperator2 (hμpos n) hn.le
  have : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm hone
  norm_num at this

end

end SquareIce.MassiveMultiplier.SecondScalar2MassMatchedSaturation
