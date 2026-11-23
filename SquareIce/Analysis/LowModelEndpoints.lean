import SquareIce.Analysis.LowModelL2

/-!
# Literal low-model bounds and the remaining CZ kernel input

For each of `b1A2LowModelZero/X/Y` we prove the mass-independent symbol bound,
the fixed-mass summability and the raw-convolution strong `(2,2)` estimate.
A uniform bound `B` also controls the coefficient at zero.  Applying the CZ
adapter leaves only the literal two-sided kernel class and lattice doubling.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

lemma b1A2LowCutoffReal_nonneg (x y : ℝ) : 0 ≤ b1A2LowCutoffReal x y := by
  unfold b1A2LowCutoffReal b1A2LowHighCutoffReal
  linarith [Real.smoothTransition.le_one (8 * b1A2LowCutoffRho x y - (1 / 2 : ℝ))]

lemma b1A2LowCutoffReal_le_one (x y : ℝ) : b1A2LowCutoffReal x y ≤ 1 := by
  unfold b1A2LowCutoffReal b1A2LowHighCutoffReal
  linarith [Real.smoothTransition.nonneg (8 * b1A2LowCutoffRho x y - (1 / 2 : ℝ))]

lemma norm_b1A2LowCutoff_le_one (x y : ℝ) : ‖b1A2LowCutoff x y‖ ≤ 1 := by
  rw [b1A2LowCutoff, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (b1A2LowCutoffReal_nonneg x y)]
  exact b1A2LowCutoffReal_le_one x y

lemma norm_b1A2LocalRiesz_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LocalRiesz μ x y‖ ≤ 1 := by
  simpa only [b1A2LocalRiesz, Complex.norm_real, Real.norm_eq_abs] using
    abs_b1A2LocalRieszReal_le_one hμ x y

lemma norm_b1A2LocalSine_ofReal_le_one (x : ℝ) :
    ‖(b1A2LocalSine x : ℂ)‖ ≤ 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, b1A2LocalSine] using
    Real.abs_sin_le_one (2 * Real.pi * x)

lemma norm_b1A2LowModelZero_le_two {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LowModelZero μ x y‖ ≤ 2 := by
  rw [b1A2LowModelZero, norm_mul, norm_mul]
  norm_num only [Complex.norm_ofNat]
  calc
    ‖b1A2LowCutoff x y‖ * (2 * ‖b1A2LocalRiesz μ x y‖) ≤ 1 * (2 * 1) := by
      gcongr
      · exact norm_b1A2LowCutoff_le_one x y
      · exact norm_b1A2LocalRiesz_le_one hμ x y
    _ = 2 := by norm_num

lemma norm_b1A2LowModelX_le_two {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LowModelX μ x y‖ ≤ 2 := by
  rw [b1A2LowModelX]
  calc
    ‖b1A2LowCutoff x y *
        ((2 * Complex.I * (b1A2LocalSine x : ℂ)) * b1A2LocalRiesz μ x y)‖ =
        ‖b1A2LowCutoff x y‖ * (2 * ‖(b1A2LocalSine x : ℂ)‖ *
          ‖b1A2LocalRiesz μ x y‖) := by
      simp only [norm_mul, Complex.norm_I, Complex.norm_ofNat]
      ring
    _ ≤ 1 * (2 * 1 * 1) := by
      gcongr
      · exact norm_b1A2LowCutoff_le_one x y
      · exact norm_b1A2LocalSine_ofReal_le_one x
      · exact norm_b1A2LocalRiesz_le_one hμ x y
    _ = 2 := by norm_num

lemma norm_b1A2LowModelY_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LowModelY μ x y‖ ≤ 1 := by
  rw [b1A2LowModelY]
  calc
    ‖b1A2LowCutoff x y *
        ((Complex.I * (b1A2LocalSine y : ℂ)) * b1A2LocalRiesz μ x y)‖ =
        ‖b1A2LowCutoff x y‖ * (‖(b1A2LocalSine y : ℂ)‖ *
          ‖b1A2LocalRiesz μ x y‖) := by
      simp only [norm_mul, Complex.norm_I, one_mul]
    _ ≤ 1 * (1 * 1) := by
      gcongr
      · exact norm_b1A2LowCutoff_le_one x y
      · exact norm_b1A2LocalSine_ofReal_le_one y
      · exact norm_b1A2LocalRiesz_le_one hμ x y
    _ = 1 := by norm_num

/-- Strong `L²` bounds for all three literal models, with explicit
mass-independent constants. -/
theorem hasStrongType_two_b1A2LowModelZero {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (periodicKernel2 (b1A2LowModelZero μ))) 2 2
      Measure.count Measure.count (2 : ℝ≥0∞) :=
  hasStrongType_two_kernelConvolution_periodicKernel2 _
    (smoothPeriodicLow_b1A2LowModelZero hμ).smooth.continuous 2
    (fun x _ y _ => norm_b1A2LowModelZero_le_two hμ x y)

theorem hasStrongType_two_b1A2LowModelX {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (periodicKernel2 (b1A2LowModelX μ))) 2 2
      Measure.count Measure.count (2 : ℝ≥0∞) :=
  hasStrongType_two_kernelConvolution_periodicKernel2 _
    (smoothPeriodicLow_b1A2LowModelX hμ).smooth.continuous 2
    (fun x _ y _ => norm_b1A2LowModelX_le_two hμ x y)

theorem hasStrongType_two_b1A2LowModelY {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (periodicKernel2 (b1A2LowModelY μ))) 2 2
      Measure.count Measure.count (1 : ℝ≥0∞) :=
  hasStrongType_two_kernelConvolution_periodicKernel2 _
    (smoothPeriodicLow_b1A2LowModelY hμ).smooth.continuous 1
    (fun x _ y _ => norm_b1A2LowModelY_le_one hμ x y)

/-- Scalar diagonal multiplication is strong-`(p,p)` with its exact scalar
constant. -/
theorem hasStrongType_twoIndex_diagonal (K : TwoIndex → ℂ) (p : ℝ≥0∞) :
    HasStrongType (fun f : TwoIndex → ℂ => fun n => K 0 * f n) p p
      Measure.count Measure.count ‖K 0‖ₑ := by
  intro f hf
  change AEStronglyMeasurable (K 0 • f) Measure.count ∧
    eLpNorm (K 0 • f) p Measure.count ≤ ‖K 0‖ₑ * eLpNorm f p Measure.count
  exact ⟨hf.1.const_smul (K 0),
    eLpNorm_const_smul_le (c := K 0) (f := f) (p := p) (μ := Measure.count)⟩

lemma boundedTwoIndexSupport_finite {f : TwoIndex → ℂ}
    (hf : BoundedFiniteSupport f Measure.count) : (Function.support f).Finite :=
  (Measure.count_apply_lt_top).1 hf.measure_support_lt

lemma offDiagonal_row_summable_of_bounded {K : TwoIndex → ℂ} {f : TwoIndex → ℂ}
    (hf : BoundedFiniteSupport f Measure.count) (n : TwoIndex) :
    Summable (fun y => offDiagonalKernel K (n - y) * f y) := by
  apply summable_of_hasFiniteSupport
  apply (boundedTwoIndexSupport_finite hf).subset
  intro y hy
  exact fun hfy => hy (by simp [hfy])

/-- The genuine full-convolution `L²` estimate supplies the truncated CZ
`L²` estimate after subtracting diagonal multiplication. -/
theorem hasBoundedStrongType_czOperator_of_full_l2
    (K : TwoIndex → ℂ)
    [Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4)]
    [IsTwoSidedKernel 4 (convolutionCZKernel K)] {c : ℝ≥0∞}
    (hfull : HasStrongType (kernelConvolution K) 2 2 Measure.count Measure.count c)
    (hc : c + ‖K 0‖ₑ ≤ (C_Ts 4 : ℝ≥0∞)) :
    HasBoundedStrongType (czOperator (convolutionCZKernel K) 2⁻¹)
      2 2 volume volume (C_Ts 4) := by
  letI : DoublingMeasure TwoIndex (defaultA 4) := {
    toCompleteSpace := inferInstance
    toLocallyCompactSpace := inferInstance
    toMeasureSpace := twoIndexCountMeasureSpace
    toBorelSpace := inferInstance
    toIsLocallyFiniteMeasure := twoIndexCountLocallyFinite
    toIsDoubling := by infer_instance
    toNeZero := twoIndexCountNeZero }
  intro f hf
  have hfc : BoundedFiniteSupport f Measure.count := by
    simpa only [twoIndex_volume_eq_count_measure] using hf
  have hfLp := hf.memLp 2
  have hfK := hfull f hfLp
  have hfD := hasStrongType_twoIndex_diagonal K 2 f hfLp
  have heq : czOperator (convolutionCZKernel K) 2⁻¹ f = fun n =>
      kernelConvolution K f n - K 0 * f n := by
    funext n
    rw [czOperator_half_eq_offDiagonal_kernelConvolution K f hfc n]
    have hdecomp := kernelConvolution_eq_offDiagonal_add_diagonal K f n
      (offDiagonal_row_summable_of_bounded hfc n)
    exact eq_sub_of_add_eq hdecomp.symm
  rw [heq]
  refine ⟨hfK.1.sub hfD.1, ?_⟩
  calc
    eLpNorm (fun n => kernelConvolution K f n - K 0 * f n) 2 volume ≤
        eLpNorm (kernelConvolution K f) 2 volume +
          eLpNorm (fun n => K 0 * f n) 2 volume := by
      change eLpNorm (kernelConvolution K f - fun n => K 0 * f n) 2 volume ≤ _
      simpa only [twoIndex_volume_eq_count_measure] using
        eLpNorm_sub_le hfK.1 hfD.1 (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    _ ≤ c * eLpNorm f 2 volume + ‖K 0‖ₑ * eLpNorm f 2 volume := by
      simpa only [twoIndex_volume_eq_count_measure] using add_le_add hfK.2 hfD.2
    _ = (c + ‖K 0‖ₑ) * eLpNorm f 2 volume := by ring
    _ ≤ (C_Ts 4 : ℝ≥0∞) * eLpNorm f 2 volume :=
      mul_le_mul_of_nonneg_right hc (by positivity)

/-- Weak constants can be enlarged without changing the operator. -/
lemma hasWeakType_twoIndex_mono_const {T : (TwoIndex → ℂ) → (TwoIndex → ℂ)}
    {c d : ℝ≥0∞} (h : HasWeakType T 1 1 Measure.count Measure.count c)
    (hcd : c ≤ d) : HasWeakType T 1 1 Measure.count Measure.count d := by
  intro f hf
  refine ⟨(h f hf).1, (h f hf).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hcd (by positivity)

/-- Full weak estimate from summability, full raw-convolution `L²`, and the
literal CZ kernel class. -/
theorem hasWeakType_one_one_kernelConvolution_of_full_l2
    (K : TwoIndex → ℂ) (hK : Summable K)
    [Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4)]
    [IsTwoSidedKernel 4 (convolutionCZKernel K)] {c : ℝ≥0∞}
    (hfull : HasStrongType (kernelConvolution K) 2 2 Measure.count Measure.count c)
    (hc : c + ‖K 0‖ₑ ≤ (C_Ts 4 : ℝ≥0∞)) :
    HasWeakType (kernelConvolution K) 1 1 Measure.count Measure.count
      (2 * ((C10_0_3 4 : ℝ≥0∞) + ‖K 0‖ₑ)) :=
  hasWeakType_one_one_kernelConvolution_of_cz K hK
    (hasBoundedStrongType_czOperator_of_full_l2 K hfull hc)

lemma enorm_periodicKernel2_zero_le {m : ℝ → ℝ → ℂ} (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B) :
    ‖periodicKernel2 m 0‖ₑ ≤ (B : ℝ≥0∞) := by
  have h := DiscreteMikhlin.norm_periodicKernel2_le_of_bound (B : ℝ)
    (fun x hx y hy => hB x hx y hy) 0
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal h

/-- A single uniform symbol bound supplies the Carleson `L²` capacity
condition whenever `2*B ≤ C_Ts 4`. -/
theorem hasWeakType_one_one_periodicKernel2_of_cz
    (m : ℝ → ℝ → ℂ) (hm : Continuous (Function.uncurry m))
    (hKs : Summable (periodicKernel2 m)) (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B)
    [Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4)]
    [IsTwoSidedKernel 4 (convolutionCZKernel (periodicKernel2 m))]
    (hcapacity : (B : ℝ≥0∞) + (B : ℝ≥0∞) ≤ (C_Ts 4 : ℝ≥0∞)) :
    HasWeakType (kernelConvolution (periodicKernel2 m)) 1 1 Measure.count Measure.count
      (2 * ((C10_0_3 4 : ℝ≥0∞) + (B : ℝ≥0∞))) := by
  have hz := enorm_periodicKernel2_zero_le B hB
  have hw := hasWeakType_one_one_kernelConvolution_of_full_l2
    (periodicKernel2 m) hKs
    (hasStrongType_two_kernelConvolution_periodicKernel2 m hm B hB)
    ((add_le_add_right hz (B : ℝ≥0∞)).trans hcapacity)
  apply hasWeakType_twoIndex_mono_const hw
  gcongr

/-- **Literal remaining-input form for all three low models.**  No analytic
hypothesis other than lattice doubling and the displayed model's two-sided CZ
kernel class remains; all `L²`, summability, diagonal, and capacity inputs are
proved here. -/
theorem hasWeakType_one_one_b1A2LowModelZero_of_cz {μ : ℝ} (hμ : 0 < μ)
    [Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4)]
    [IsTwoSidedKernel 4 (convolutionCZKernel
      (periodicKernel2 (b1A2LowModelZero μ)))] :
    HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelZero μ))) 1 1
      Measure.count Measure.count (2 * ((C10_0_3 4 : ℝ≥0∞) + 2)) := by
  apply hasWeakType_one_one_periodicKernel2_of_cz _
    (smoothPeriodicLow_b1A2LowModelZero hμ).smooth.continuous
    (summable_b1A2LowPieces hμ).2.1 2
    (fun x _ y _ => norm_b1A2LowModelZero_le_two hμ x y)
  norm_num [C_Ts]

theorem hasWeakType_one_one_b1A2LowModelX_of_cz {μ : ℝ} (hμ : 0 < μ)
    [Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4)]
    [IsTwoSidedKernel 4 (convolutionCZKernel
      (periodicKernel2 (b1A2LowModelX μ)))] :
    HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelX μ))) 1 1
      Measure.count Measure.count (2 * ((C10_0_3 4 : ℝ≥0∞) + 2)) := by
  apply hasWeakType_one_one_periodicKernel2_of_cz _
    (smoothPeriodicLow_b1A2LowModelX hμ).smooth.continuous
    (summable_b1A2LowPieces hμ).2.2.1 2
    (fun x _ y _ => norm_b1A2LowModelX_le_two hμ x y)
  norm_num [C_Ts]

theorem hasWeakType_one_one_b1A2LowModelY_of_cz {μ : ℝ} (hμ : 0 < μ)
    [Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4)]
    [IsTwoSidedKernel 4 (convolutionCZKernel
      (periodicKernel2 (b1A2LowModelY μ)))] :
    HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelY μ))) 1 1
      Measure.count Measure.count (2 * ((C10_0_3 4 : ℝ≥0∞) + 1)) := by
  apply hasWeakType_one_one_periodicKernel2_of_cz _
    (smoothPeriodicLow_b1A2LowModelY hμ).smooth.continuous
    (summable_b1A2LowPieces hμ).2.2.2.1 1
    (fun x _ y _ => norm_b1A2LowModelY_le_one hμ x y)
  norm_num [C_Ts]

#print axioms hasStrongType_two_b1A2LowModelZero
#print axioms hasStrongType_two_b1A2LowModelX
#print axioms hasStrongType_two_b1A2LowModelY
#print axioms hasBoundedStrongType_czOperator_of_full_l2
#print axioms hasWeakType_one_one_periodicKernel2_of_cz
#print axioms hasWeakType_one_one_b1A2LowModelZero_of_cz
#print axioms hasWeakType_one_one_b1A2LowModelX_of_cz
#print axioms hasWeakType_one_one_b1A2LowModelY_of_cz

end
end SquareIce.MassiveMultiplier
