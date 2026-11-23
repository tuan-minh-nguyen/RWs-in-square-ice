import SquareIce.InfiniteVolume.PhaseCorrectorL2

/-!
# Corrector-face entries: genuine stationary-phase `L²` estimates

This file specializes `PhaseCorrectorL2` to the four literal gradient rows in
direction (B).  All conclusions are on `Lp ℂ 2 (law D)` for the supplied
`StationaryModel D`; none is merely a raw lattice estimate or a finite-cutoff
statement.  The common entry constant is exactly `2 * faceScale`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.CorrectorL2

open SquareIce InfiniteVolume MassiveMultiplier
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Transference SquareIce.Transference.Untruncated
open MassiveMultiplier.StreamGradientAssembly

noncomputable section

/-- Exact phase-orientation dictionary for `streamGradientKernelTwo`, row zero.
The raw positive shift is sent to the literal translated reflection. -/
lemma reflected_scaledRawShift_b1A2_eq_streamGradientTwo_zero
    {μ : ℝ} (hμ : 0 < μ) :
    reflectedRawLatticeKernel
      (scaledRawShift (-(SquareIce.Stream.faceScale : ℂ)) rawStepZero
        (massiveB1A2Kernel μ)) = streamGradientKernelTwo μ 0 := by
  funext w
  let n : TwoIndex := (finTwoArrowEquiv ℤ).symm w
  have hn : (finTwoArrowEquiv ℤ) n = w := Equiv.apply_symm_apply _ _
  have hrow := streamGradientKernelTwo_zero_reindex hμ n
  rw [← hn]
  simp only [reflectedRawLatticeKernel, Equiv.symm_apply_apply, scaledRawShift]
  rw [hrow]
  have hidx : -n + rawStepZero = -(n - rawStepZero) := by abel
  rw [hidx]

/-- Exact dictionary for `streamGradientKernelTwo`, row two. -/
lemma reflected_scaledRawShift_b1A2_eq_streamGradientTwo_two
    {μ : ℝ} (hμ : 0 < μ) :
    reflectedRawLatticeKernel
      (scaledRawShift (SquareIce.Stream.faceScale : ℂ) rawStepZeroOne
        (massiveB1A2Kernel μ)) = streamGradientKernelTwo μ 2 := by
  funext w
  let n : TwoIndex := (finTwoArrowEquiv ℤ).symm w
  have hn : (finTwoArrowEquiv ℤ) n = w := Equiv.apply_symm_apply _ _
  have hrow := streamGradientKernelTwo_two_reindex hμ n
  rw [← hn]
  simp only [reflectedRawLatticeKernel, Equiv.symm_apply_apply, scaledRawShift]
  rw [hrow]
  have hidx : -n + rawStepZeroOne = -(n - rawStepZeroOne) := by abel
  rw [hidx]

/-- Exact dictionary for `streamGradientKernelOne`, row one, including the
literal `b₂A₁` coordinate-swapped raw kernel. -/
lemma reflected_scaledRawShift_b2A1_eq_streamGradientOne_one
    {μ : ℝ} (hμ : 0 < μ) :
    reflectedRawLatticeKernel
      (scaledRawShift (-(SquareIce.Stream.faceScale : ℂ)) rawStepZeroOne
        (periodicB2A1Kernel μ)) = streamGradientKernelOne μ 1 := by
  funext w
  let n : TwoIndex := (finTwoArrowEquiv ℤ).symm w
  have hn : (finTwoArrowEquiv ℤ) n = w := Equiv.apply_symm_apply _ _
  have hrow := streamGradientKernelOne_one_reindex hμ n
  rw [← hn]
  simp only [reflectedRawLatticeKernel, Equiv.symm_apply_apply, scaledRawShift]
  rw [hrow]
  have hidx : -n + rawStepZeroOne = -(n - rawStepZeroOne) := by abel
  rw [hidx]

/-- Exact dictionary for `streamGradientKernelOne`, row three. -/
lemma reflected_scaledRawShift_b2A1_eq_streamGradientOne_three
    {μ : ℝ} (hμ : 0 < μ) :
    reflectedRawLatticeKernel
      (scaledRawShift (SquareIce.Stream.faceScale : ℂ) rawStepOne
        (periodicB2A1Kernel μ)) = streamGradientKernelOne μ 3 := by
  funext w
  let n : TwoIndex := (finTwoArrowEquiv ℤ).symm w
  have hn : (finTwoArrowEquiv ℤ) n = w := Equiv.apply_symm_apply _ _
  have hrow := streamGradientKernelOne_three_reindex hμ n
  rw [← hn]
  simp only [reflectedRawLatticeKernel, Equiv.symm_apply_apply, scaledRawShift]
  rw [hrow]
  have hidx : -n + rawStepOne = -(n - rawStepOne) := by abel
  rw [hidx]

/-- Actual untruncated action-operator bound for the first `b₁A₂` face row. -/
theorem norm_convolutionOperator_streamGradientTwo_zero_L2
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D 2 (streamGradientKernelTwo μ 0)‖ ≤
      2 * SquareIce.Stream.faceScale := by
  rw [← reflected_scaledRawShift_b1A2_eq_streamGradientTwo_zero hμ]
  simpa only [norm_neg, complex_norm_faceScale, NNReal.coe_ofNat, mul_comm] using
    norm_convolutionOperator_scaledRawShift_le (C := (2 : ℝ≥0)) D
      (summable_massiveB1A2Kernel hμ) (hasStrongType_two_kernelConvolution_massiveB1A2 hμ)
      (-(SquareIce.Stream.faceScale : ℂ)) rawStepZero

/-- Actual untruncated action-operator bound for the second `b₁A₂` face row. -/
theorem norm_convolutionOperator_streamGradientTwo_two_L2
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D 2 (streamGradientKernelTwo μ 2)‖ ≤
      2 * SquareIce.Stream.faceScale := by
  rw [← reflected_scaledRawShift_b1A2_eq_streamGradientTwo_two hμ]
  simpa only [complex_norm_faceScale, NNReal.coe_ofNat, mul_comm] using
    norm_convolutionOperator_scaledRawShift_le (C := (2 : ℝ≥0)) D
      (summable_massiveB1A2Kernel hμ) (hasStrongType_two_kernelConvolution_massiveB1A2 hμ)
      (SquareIce.Stream.faceScale : ℂ) rawStepZeroOne

/-- Actual untruncated action-operator bound for the first `b₂A₁` face row. -/
theorem norm_convolutionOperator_streamGradientOne_one_L2
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D 2 (streamGradientKernelOne μ 1)‖ ≤
      2 * SquareIce.Stream.faceScale := by
  rw [← reflected_scaledRawShift_b2A1_eq_streamGradientOne_one hμ]
  simpa only [norm_neg, complex_norm_faceScale, NNReal.coe_ofNat, mul_comm] using
    norm_convolutionOperator_scaledRawShift_le (C := (2 : ℝ≥0)) D
      (summable_periodicB2A1Kernel hμ) (hasStrongType_two_kernelConvolution_periodicB2A1 hμ)
      (-(SquareIce.Stream.faceScale : ℂ)) rawStepZeroOne

/-- Actual untruncated action-operator bound for the second `b₂A₁` face row. -/
theorem norm_convolutionOperator_streamGradientOne_three_L2
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D 2 (streamGradientKernelOne μ 3)‖ ≤
      2 * SquareIce.Stream.faceScale := by
  rw [← reflected_scaledRawShift_b2A1_eq_streamGradientOne_three hμ]
  simpa only [complex_norm_faceScale, NNReal.coe_ofNat, mul_comm] using
    norm_convolutionOperator_scaledRawShift_le (C := (2 : ℝ≥0)) D
      (summable_periodicB2A1Kernel hμ) (hasStrongType_two_kernelConvolution_periodicB2A1 hμ)
      (SquareIce.Stream.faceScale : ℂ) rawStepOne

/-- **Genuine corrector entry:** `D u₂`, row zero, on the actual phase `L²`. -/
theorem norm_phaseComponentLp_streamCorrectorTwo_zero_L2
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ 2 (law D)) :
    ‖phaseComponentLp D 2 0 (streamCorrectorTwo D 2 μ ψ)‖ ≤
      (2 * SquareIce.Stream.faceScale) * ‖ψ‖ := by
  rw [← ContinuousLinearMap.comp_apply,
    phaseComponentLp_comp_streamCorrectorTwo D 2 hμ 0]
  exact (convolutionOperator D 2 (streamGradientKernelTwo μ 0)).le_of_opNorm_le
    (norm_convolutionOperator_streamGradientTwo_zero_L2 D hμ) ψ

/-- **Genuine corrector entry:** `D u₂`, row two. -/
theorem norm_phaseComponentLp_streamCorrectorTwo_two_L2
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ 2 (law D)) :
    ‖phaseComponentLp D 2 2 (streamCorrectorTwo D 2 μ ψ)‖ ≤
      (2 * SquareIce.Stream.faceScale) * ‖ψ‖ := by
  rw [← ContinuousLinearMap.comp_apply,
    phaseComponentLp_comp_streamCorrectorTwo D 2 hμ 2]
  exact (convolutionOperator D 2 (streamGradientKernelTwo μ 2)).le_of_opNorm_le
    (norm_convolutionOperator_streamGradientTwo_two_L2 D hμ) ψ

/-- **Genuine corrector entry:** `D u₁`, row one. -/
theorem norm_phaseComponentLp_streamCorrectorOne_one_L2
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ 2 (law D)) :
    ‖phaseComponentLp D 2 1 (streamCorrectorOne D 2 μ ψ)‖ ≤
      (2 * SquareIce.Stream.faceScale) * ‖ψ‖ := by
  rw [← ContinuousLinearMap.comp_apply,
    phaseComponentLp_comp_streamCorrectorOne D 2 hμ 1]
  exact (convolutionOperator D 2 (streamGradientKernelOne μ 1)).le_of_opNorm_le
    (norm_convolutionOperator_streamGradientOne_one_L2 D hμ) ψ

/-- **Genuine corrector entry:** `D u₁`, row three. -/
theorem norm_phaseComponentLp_streamCorrectorOne_three_L2
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ 2 (law D)) :
    ‖phaseComponentLp D 2 3 (streamCorrectorOne D 2 μ ψ)‖ ≤
      (2 * SquareIce.Stream.faceScale) * ‖ψ‖ := by
  rw [← ContinuousLinearMap.comp_apply,
    phaseComponentLp_comp_streamCorrectorOne D 2 hμ 3]
  exact (convolutionOperator D 2 (streamGradientKernelOne μ 3)).le_of_opNorm_le
    (norm_convolutionOperator_streamGradientOne_three_L2 D hμ) ψ

/-- Exact two-entry corrector budget for the `b₁A₂` rows.  This is a sum of the
two named entry norms, not a `PiLp` seminorm and not a full four-row budget. -/
theorem phaseCorrectorTwo_b1A2_entry_budget_L2
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ 2 (law D)) :
    ‖phaseComponentLp D 2 0 (streamCorrectorTwo D 2 μ ψ)‖ +
      ‖phaseComponentLp D 2 2 (streamCorrectorTwo D 2 μ ψ)‖ ≤
        (4 * SquareIce.Stream.faceScale) * ‖ψ‖ := by
  calc
    _ ≤ (2 * SquareIce.Stream.faceScale) * ‖ψ‖ +
        (2 * SquareIce.Stream.faceScale) * ‖ψ‖ :=
      add_le_add (norm_phaseComponentLp_streamCorrectorTwo_zero_L2 D hμ ψ)
        (norm_phaseComponentLp_streamCorrectorTwo_two_L2 D hμ ψ)
    _ = (4 * SquareIce.Stream.faceScale) * ‖ψ‖ := by ring

/-- Exact two-entry corrector budget for the `b₂A₁` rows. -/
theorem phaseCorrectorOne_b2A1_entry_budget_L2
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ 2 (law D)) :
    ‖phaseComponentLp D 2 1 (streamCorrectorOne D 2 μ ψ)‖ +
      ‖phaseComponentLp D 2 3 (streamCorrectorOne D 2 μ ψ)‖ ≤
        (4 * SquareIce.Stream.faceScale) * ‖ψ‖ := by
  calc
    _ ≤ (2 * SquareIce.Stream.faceScale) * ‖ψ‖ +
        (2 * SquareIce.Stream.faceScale) * ‖ψ‖ :=
      add_le_add (norm_phaseComponentLp_streamCorrectorOne_one_L2 D hμ ψ)
        (norm_phaseComponentLp_streamCorrectorOne_three_L2 D hμ ψ)
    _ = (4 * SquareIce.Stream.faceScale) * ‖ψ‖ := by ring

end

end SquareIce.InfiniteVolume.PhaseAugmented.CorrectorL2
