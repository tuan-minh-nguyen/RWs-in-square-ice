import SquareIce.Analysis.FirstFamilyB1A2Mikhlin
import SquareIce.Analysis.StreamGradientPhaseCorrectorL2
import SquareIce.Analysis.StreamGradientEqMul1L2Assembly

/-!
# A physical `L²` consumer of the ordered B1A2 Mikhlin certificate

The ordered torus record for the literal positive-mass `b₁A₂` symbol supplies
both inputs to regular Fourier transference: smooth periodicity supplies an
absolutely summable kernel, and its order-zero estimate supplies the raw
strong-`(2,2)` constant two.  The existing exact phase dictionaries then give
the two off-diagonal rows of `D u₂`, with their signs, translations and
`faceScale` normalization unchanged.

The final estimate is for the genuine two-entry `PiLp 2` block of the second
stream corrector on every actual stationary phase law.  Its constant is two,
not the larger four-entry `eq:mul1` constant.  This is a positive-mass,
`L²` off-diagonal block estimate; it is not mass-zero transfer, general-`p`
Mikhlin transference, scalar `eq:mul2`, QIP or `thm:main`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.MikhlinComparator
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open SquareIce.InfiniteVolume.PhaseAugmented.CorrectorL2
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1L2
open DiscreteMikhlin

noncomputable section

set_option maxHeartbeats 800000

/-- Smoothness and periodicity in the literal ordered Mikhlin record give the
summability needed by untruncated phase transference. -/
theorem summable_massiveB1A2Kernel_of_orderedMikhlin {μ : ℝ} (hμ : 0 < μ) :
    Summable (massiveB1A2Kernel μ) := by
  have hM := periodicB1A2_orderedTorusMikhlin3 hμ
  have hs := summable_periodicKernel2_contDiff hM.regular.smooth
    hM.regular.periodic_x hM.regular.periodic_y
  apply hs.congr
  intro k
  exact (massiveB1A2Kernel_eq_periodicKernel2 hμ k).symm

/-- The order-zero clause of the literal Mikhlin record, rather than a second
Fourier-symbol estimate, gives the raw `L²` constant two. -/
theorem hasStrongType_two_kernelConvolution_massiveB1A2_of_orderedMikhlin
    {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) 2 2
      Measure.count Measure.count ((2 : ℝ≥0) : ℝ≥0∞) := by
  have hM := periodicB1A2_orderedTorusMikhlin3 hμ
  have hs : HasStrongType
      (kernelConvolution (periodicKernel2 (periodicB1A2 μ))) 2 2
      Measure.count Measure.count ((2 : ℝ≥0) : ℝ≥0∞) :=
    hasStrongType_two_kernelConvolution_periodicKernel2 _
      hM.regular.smooth.continuous 2 (fun x _ y _ => by
        simpa only [periodicB1A2TorusConstants, firstFamilyB1A2C0,
          NNReal.coe_ofNat] using hM.order0 x y)
  have heq : massiveB1A2Kernel μ = periodicKernel2 (periodicB1A2 μ) :=
    funext (massiveB1A2Kernel_eq_periodicKernel2 hμ)
  rw [heq]
  exact hs

/-- The east B1A2 row of `D u₂` on the physical augmented `L²` space, proved
from the ordered Mikhlin certificate and the exact signed/shifted dictionary. -/
theorem norm_convolutionOperator_streamGradientTwo_zero_L2_of_orderedMikhlin
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D 2 (streamGradientKernelTwo μ 0)‖ ≤
      2 * SquareIce.Stream.faceScale := by
  rw [← reflected_scaledRawShift_b1A2_eq_streamGradientTwo_zero hμ]
  simpa only [norm_neg, complex_norm_faceScale, NNReal.coe_ofNat, mul_comm] using
    norm_convolutionOperator_scaledRawShift_le (C := (2 : ℝ≥0)) D
      (summable_massiveB1A2Kernel_of_orderedMikhlin hμ)
      (hasStrongType_two_kernelConvolution_massiveB1A2_of_orderedMikhlin hμ)
      (-(SquareIce.Stream.faceScale : ℂ)) rawStepZero

/-- The diagonal B1A2 row of `D u₂`, with its positive sign and `(1,1)` raw
translation preserved by the same physical transference route. -/
theorem norm_convolutionOperator_streamGradientTwo_two_L2_of_orderedMikhlin
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D 2 (streamGradientKernelTwo μ 2)‖ ≤
      2 * SquareIce.Stream.faceScale := by
  rw [← reflected_scaledRawShift_b1A2_eq_streamGradientTwo_two hμ]
  simpa only [complex_norm_faceScale, NNReal.coe_ofNat, mul_comm] using
    norm_convolutionOperator_scaledRawShift_le (C := (2 : ℝ≥0)) D
      (summable_massiveB1A2Kernel_of_orderedMikhlin hμ)
      (hasStrongType_two_kernelConvolution_massiveB1A2_of_orderedMikhlin hμ)
      (SquareIce.Stream.faceScale : ℂ) rawStepZeroOne

/-- Physical east entry of the second corrector, consumed directly from the
native matrix-kernel row. -/
theorem norm_streamCorrectorTwo_zero_L2_of_orderedMikhlin
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ 2 (law D)) :
    ‖phaseComponentLp D 2 0 (streamCorrectorTwo D 2 μ ψ)‖ ≤
      (2 * SquareIce.Stream.faceScale) * ‖ψ‖ := by
  rw [← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorTwo D 2 hμ 0]
  exact (convolutionOperator D 2 (streamGradientKernelTwo μ 0)).le_of_opNorm_le
    (norm_convolutionOperator_streamGradientTwo_zero_L2_of_orderedMikhlin D hμ) ψ

/-- Physical diagonal entry of the second corrector from the Mikhlin route. -/
theorem norm_streamCorrectorTwo_two_L2_of_orderedMikhlin
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ 2 (law D)) :
    ‖phaseComponentLp D 2 2 (streamCorrectorTwo D 2 μ ψ)‖ ≤
      (2 * SquareIce.Stream.faceScale) * ‖ψ‖ := by
  rw [← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorTwo D 2 hμ 2]
  exact (convolutionOperator D 2 (streamGradientKernelTwo μ 2)).le_of_opNorm_le
    (norm_convolutionOperator_streamGradientTwo_two_L2_of_orderedMikhlin D hμ) ψ

/-- The literal two-row B1A2 block of `D u₂`, ordered as east then diagonal,
as a continuous linear map on the physical source space.  Its two entries are
the native matrix-kernel compositions, not an independently defined model. -/
noncomputable def streamCorrectorTwoB1A2Block
    (D : StationaryModel) (μ : ℝ) :
    Lp ℂ 2 (law D) →L[ℂ] PiLp 2 (fun _ : Fin 2 => Lp ℂ 2 (law D)) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => Lp ℂ 2 (law D))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![
      (phaseComponentLp D 2 0).comp (streamCorrectorTwo D 2 μ),
      (phaseComponentLp D 2 2).comp (streamCorrectorTwo D 2 μ)])

/-- Evaluation of the native two-row block on one physical source. -/
noncomputable def streamCorrectorTwoB1A2Pair
    (D : StationaryModel) (μ : ℝ) (ψ : Lp ℂ 2 (law D)) :
    PiLp 2 (fun _ : Fin 2 => Lp ℂ 2 (law D)) :=
  streamCorrectorTwoB1A2Block D μ ψ

@[simp] lemma streamCorrectorTwoB1A2Pair_zero
    (D : StationaryModel) (μ : ℝ) (ψ : Lp ℂ 2 (law D)) :
    streamCorrectorTwoB1A2Pair D μ ψ 0 =
      phaseComponentLp D 2 0 (streamCorrectorTwo D 2 μ ψ) := rfl

@[simp] lemma streamCorrectorTwoB1A2Pair_one
    (D : StationaryModel) (μ : ℝ) (ψ : Lp ℂ 2 (law D)) :
    streamCorrectorTwoB1A2Pair D μ ψ 1 =
      phaseComponentLp D 2 2 (streamCorrectorTwo D 2 μ ψ) := rfl

/-- **Physical vector consumer of the ordered B1A2 Mikhlin certificate.**  For
every positive mass and every augmented `L²` source, the exact two-row B1A2
corrector block has norm at most twice the source norm.  The normalization is
checked by `2 * faceScale² = 1`; no sum of entry norms replaces `PiLp`. -/
theorem norm_streamCorrectorTwoB1A2Pair_le_two
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ 2 (law D)) :
    ‖streamCorrectorTwoB1A2Pair D μ ψ‖ ≤ 2 * ‖ψ‖ := by
  have h := norm_piLp_two_le_sqrt_sum_sq (streamCorrectorTwoB1A2Pair D μ ψ)
    ![2 * SquareIce.Stream.faceScale, 2 * SquareIce.Stream.faceScale]
    ‖ψ‖ (fun k => by
      fin_cases k
      · simpa using norm_streamCorrectorTwo_zero_L2_of_orderedMikhlin D hμ ψ
      · simpa using norm_streamCorrectorTwo_two_L2_of_orderedMikhlin D hμ ψ)
    (norm_nonneg ψ)
  have hc : (∑ k, (![2 * SquareIce.Stream.faceScale,
      2 * SquareIce.Stream.faceScale] : Fin 2 → ℝ) k ^ 2) = 4 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [SquareIce.Stream.faceScale_sq]
  rw [hc] at h
  norm_num at h
  exact h

/-- Operator-norm form of the physical B1A2 block estimate. -/
theorem norm_streamCorrectorTwoB1A2Block_le_two
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorTwoB1A2Block D μ‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 2)
  intro ψ
  exact norm_streamCorrectorTwoB1A2Pair_le_two D hμ ψ

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin
