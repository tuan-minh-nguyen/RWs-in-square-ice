import SquareIce.InfiniteVolume.StreamGradientEqMul1MassUniform
import SquareIce.InfiniteVolume.AugmentedResolventDefect
import SquareIce.Analysis.MassiveGreenCoefficients

/-!
# O2: first-difference resolvent and low-frequency estimates

The sign of the coefficient difference is opposite to the direction of
the augmented translation. The rate-one-half walk uses mass 2/T and a
factor two in its resolvent. Pending elaboration and audit.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2LowFrequency

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect
open InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.MassiveHeat

noncomputable section

/-- First difference of the actual resolvent, with the literal translation sign. -/
theorem translate_sub_walkResolvent_eq_firstDifference
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (a : CardinalDirection)
    (v : Lp ℂ p (law D)) :
    translateLp D p (-directionVector a) (walkResolvent D p μ v) -
      walkResolvent D p μ v =
      convolutionOperator D p (complexMassiveWalkKernelFirstDifference μ a) v := by
  have hG := summable_complexWalkKernel hμ
  have ht := congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v)
    (translate_comp_convolutionOperator D p (-directionVector a) hG)
  change translateLp D p (-directionVector a) (walkResolvent D p μ v) =
      convolutionOperator D p (translatedCoefficient (-directionVector a)
        (complexWalkKernel μ)) v at ht
  rw [ht, walkResolvent]
  have hc := congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v)
    (convolutionOperator_sub D p
      (summable_translatedCoefficient hG (-directionVector a)) hG)
  simp only [sub_apply] at hc
  rw [← hc]
  congr 1
  funext z
  simp only [translatedCoefficient, complexWalkKernel,
    complexMassiveWalkKernelFirstDifference, difference, sub_neg_eq_add,
    Complex.ofReal_sub]

/-- First-difference heat estimate on the actual augmented action. -/
theorem norm_translate_sub_walkResolvent_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (a : CardinalDirection)
    (v : Lp ℂ p (law D)) :
    ‖translateLp D p (-directionVector a) (walkResolvent D p μ v) -
      walkResolvent D p μ v‖ ≤
      (4 * Real.sqrt (Real.pi / μ)) * ‖v‖ := by
  rw [translate_sub_walkResolvent_eq_firstDifference D p hμ a]
  exact (convolutionOperator D p
    (complexMassiveWalkKernelFirstDifference μ a)).le_of_opNorm_le
      (norm_convolutionOperator_massiveFirstDifference_le D p hμ a) v

theorem norm_forwardDifference_walkResolvent_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (i : Fin 2) (v : Lp ℂ p (law D)) :
    ‖translateLp D p (step i) (walkResolvent D p μ v) -
      walkResolvent D p μ v‖ ≤
      (4 * Real.sqrt (Real.pi / μ)) * ‖v‖ := by
  fin_cases i
  · exact norm_translate_sub_walkResolvent_le D p hμ CardinalDirection.west v
  · exact norm_translate_sub_walkResolvent_le D p hμ CardinalDirection.south v

private lemma scale_ne_zero : (SquareIce.Stream.faceScale : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  intro h
  have hs := SquareIce.Stream.faceScale_sq
  rw [h] at hs
  norm_num at hs

/-- Recover either ordinary forward difference from the face gradient. -/
theorem norm_forwardDifference_le_faceMapLp
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (i : Fin 2) (v : Lp ℂ p (law D)) :
    ‖translateLp D p (step i) v - v‖ ≤
      ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * ‖phaseFaceMapLp D p v‖ := by
  fin_cases i
  · have he : translateLp D p (step 0) v - v =
        (SquareIce.Stream.faceScale : ℂ)⁻¹ • phaseFaceMapLp D p v 0 := by
      change _ = _ • ((SquareIce.Stream.faceScale : ℂ) •
        (translateLp D p (step 0) v - v))
      rw [smul_smul, inv_mul_cancel₀ scale_ne_zero, one_smul]
    rw [he, norm_smul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ 0) (norm_nonneg _)
  · have he : translateLp D p (step 1) v - v =
        (-(SquareIce.Stream.faceScale : ℂ))⁻¹ • phaseFaceMapLp D p v 3 := by
      change _ = _ • ((-(SquareIce.Stream.faceScale : ℂ)) •
        (translateLp D p (step 1) v - v))
      rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr scale_ne_zero), one_smul]
    rw [he, norm_smul, inv_neg, norm_neg]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ 3) (norm_nonneg _)

/-- Two competing estimates for the first corrector, retaining the actual
source norm rather than assuming any decay of the dyadic stream. -/
theorem norm_forwardDifference_streamCorrectorOne_le_min
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ p (law D)) (i : Fin 2) :
    ‖translateLp D p (step i) (streamCorrectorOne D p μ ψ) -
      streamCorrectorOne D p μ ψ‖ ≤
      min (‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
          (streamGradientMassUniformConstant p * ‖ψ‖))
        ((4 * Real.sqrt (Real.pi / μ)) * ‖phaseForcingOne D p ψ‖) := by
  apply le_min
  · exact (norm_forwardDifference_le_faceMapLp D p i _).trans
      (mul_le_mul_of_nonneg_left
        (norm_correctorOne_vector_massUniform D p hp hμ ψ) (norm_nonneg _))
  · exact norm_forwardDifference_walkResolvent_le D p hμ i (phaseForcingOne D p ψ)

theorem norm_forwardDifference_streamCorrectorTwo_le_min
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ p (law D)) (i : Fin 2) :
    ‖translateLp D p (step i) (streamCorrectorTwo D p μ ψ) -
      streamCorrectorTwo D p μ ψ‖ ≤
      min (‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
          (streamGradientMassUniformConstant p * ‖ψ‖))
        ((4 * Real.sqrt (Real.pi / μ)) * ‖phaseForcingTwo D p ψ‖) := by
  apply le_min
  · exact (norm_forwardDifference_le_faceMapLp D p i _).trans
      (mul_le_mul_of_nonneg_left
        (norm_correctorTwo_vector_massUniform D p hp hμ ψ) (norm_nonneg _))
  · exact norm_forwardDifference_walkResolvent_le D p hμ i (phaseForcingTwo D p ψ)

theorem norm_streamCorrectorOne_le_min
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    ‖streamCorrectorOne D p μ ψ‖ ≤
      min ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖)
        (μ⁻¹ * ‖phaseForcingOne D p ψ‖) := by
  exact le_min (norm_streamCorrectorOne_le D p hμ ψ)
    (norm_walkResolvent_apply_le_inv hμ D p (phaseForcingOne D p ψ))

theorem norm_streamCorrectorTwo_le_min
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ p (law D)) :
    ‖streamCorrectorTwo D p μ ψ‖ ≤
      min ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖ψ‖)
        (μ⁻¹ * ‖phaseForcingTwo D p ψ‖) := by
  exact le_min (norm_streamCorrectorTwo_le D p hμ ψ)
    (norm_walkResolvent_apply_le_inv hμ D p (phaseForcingTwo D p ψ))

/-- Actual half-rate resolvent: (T⁻¹ I + 1/2 Dirichlet) times
2 R_{2/T} equals the identity. -/
theorem halfRate_resolvent_rightInverse
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {T : ℝ} (hT : 0 < T) (v : Lp ℂ p (law D)) :
    ((T⁻¹ : ℝ) : ℂ) • ((2 : ℂ) • walkResolvent D p (2 / T) v) +
      (1 / 2 : ℂ) • phaseDirichlet D p
        ((2 : ℂ) • walkResolvent D p (2 / T) v) = v := by
  have h := phaseMassiveOperator_walkResolvent_apply D p
    (show 0 < 2 / T by positivity) v
  simp only [phaseMassiveOperator, add_apply, smul_apply,
    ContinuousLinearMap.id_apply] at h
  rw [map_smul, smul_smul, smul_smul]
  have hc : ((T⁻¹ : ℝ) : ℂ) * 2 = ((2 / T : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hc, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  exact h

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2LowFrequency
