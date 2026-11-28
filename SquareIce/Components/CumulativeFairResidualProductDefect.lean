/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairBaseCorrector
import SquareIce.Components.CumulativeFairOmittedDual

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option autoImplicit false

/-!
# The conditional-product defect in the fair residual identification

The finite-cell corrector marginalizes a literal stream current.  The omitted
residual instead applies the stationary cutoff stream to the marginalized
potential.  These operations differ by products averaged on the same
phase/offset fibre; no factorization of those products is available from the
probability and boundedness hypotheses alone.

This file records the exact four-product defect in the diagonal stream, proves
that the datum forcing has no such defect, and gives a bounded centred phase
example for which the diagonal stream survives with nonzero defect.  The final
operator identity isolates exactly what must cancel for the two residuals to
coincide.  It does not construct a square-ice law or claim a counterexample to
its additional statistical structure.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace InnerProduct ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CumulativeFairResidualProductDefect

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open InfiniteVolume.StationaryModel InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.ComponentBandBridge.CumulativeFairBaseResponse
open SquareIce.ComponentBandBridge.CumulativeFairBaseCorrector
open SquareIce.ComponentBandBridge.CumulativeFairOmittedDual
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

local instance defectNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance defectNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

local instance defectOffsetProbability (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Difference between an on-fibre product average and the product of the two
fibre averages.  The fibres in the fair application are phase and offset. -/
noncomputable def fiberProductDefect {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) (f g : ι → ℝ) : ℝ :=
  (∫ a, f a * g a ∂μ) - (∫ a, f a ∂μ) * (∫ a, g a ∂μ)

/-- On a finite probability fibre the product defect is exactly the centred
covariance; it is not an additional remainder with an unspecified sign. -/
theorem fiberProductDefect_eq_centered_covariance
    {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Finite ι]
    (μ : Measure ι) [IsProbabilityMeasure μ] (f g : ι → ℝ) :
    fiberProductDefect μ f g =
      ∫ a, (f a - ∫ b, f b ∂μ) * (g a - ∫ b, g b ∂μ) ∂μ := by
  unfold fiberProductDefect
  simp_rw [mul_sub, sub_mul]
  simp only [integral_sub MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    integral_const_mul, integral_mul_const, integral_const]
  simp [measureReal_def]

/-- The average of the literal diagonal corrector stream is its product of
marginals plus four explicitly signed on-fibre product defects. -/
theorem integral_rawDiagonalStream_eq_marginal_add_defects
    {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Finite ι]
    (μ : Measure ι) [IsFiniteMeasure μ] (H u : ι → Lattice → ℝ) :
    (∫ a, rawDiagonalStream (H a) (u a) ∂μ) =
      rawDiagonalStream (fun x => ∫ a, H a x ∂μ) (fun x => ∫ a, u a x ∂μ) +
        fiberProductDefect μ (fun a => H a 0)
          (fun a => u a (step 1) - u a (step 0)) +
        fiberProductDefect μ (fun a => H a (-step 1))
          (fun a => u a (step 0) - u a (-step 1)) -
        fiberProductDefect μ (fun a => H a (-step 0))
          (fun a => u a (step 1) - u a (-step 0)) -
        fiberProductDefect μ (fun a => H a (-step 0 - step 1))
          (fun a => u a (-step 0) - u a (-step 1)) := by
  unfold rawDiagonalStream fiberProductDefect
  simp only [integral_add MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    integral_sub MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite]
  ring

/-- The constant-datum forcing is linear in the height, so fibre averaging
introduces no product defect and preserves both forcing signs exactly. -/
theorem integral_rawHeightForcing_eq_marginal
    {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Finite ι]
    (μ : Measure ι) [IsFiniteMeasure μ] (H : ι → Lattice → ℝ) (xi : Axis → ℝ) :
    (∫ a, rawHeightForcing (H a) xi ∂μ) =
      rawHeightForcing (fun x => ∫ a, H a x ∂μ) xi := by
  unfold rawHeightForcing
  simp only [integral_add MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    integral_sub MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    integral_const_mul]

/-- Every real phase observable has the explicit two-sector average. -/
theorem integral_phaseLaw_eq_two_average (f : Phase → ℝ) :
    (∫ σ, f σ ∂phaseLaw) = (f 0 + f 1) / 2 := by
  rw [phaseLaw, PMF.integral_eq_sum]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp [PMF.uniformOfFintype_apply, Finset.sum_insert, Finset.mem_singleton]
  ring

/-- On the two-sector phase, the product defect is one quarter of the product
of the two sector differences. -/
theorem fiberProductDefect_phase_eq_quarter (f g : Phase → ℝ) :
    fiberProductDefect phaseLaw f g =
      (f 0 - f 1) * (g 0 - g 1) / 4 := by
  unfold fiberProductDefect
  rw [integral_phaseLaw_eq_two_average, integral_phaseLaw_eq_two_average,
    integral_phaseLaw_eq_two_average]
  ring

/-- The defect is unchanged when phase observables are pulled back to the
independent phase/offset product fibre. -/
theorem fiberProductDefect_prod_left
    {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]
    (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    (f g : α → ℝ) :
    fiberProductDefect (μ.prod ν) (fun a => f a.1) (fun a => g a.1) =
      fiberProductDefect μ f g := by
  have hfst (q : α → ℝ) :
      (∫ a, q a.1 ∂μ.prod ν) = ∫ x, q x ∂μ := by
    rw [integral_prod _ MeasureTheory.Integrable.of_finite]
    apply integral_congr_ae
    filter_upwards with x
    simp [measureReal_def]
  unfold fiberProductDefect
  rw [hfst (fun x => f x * g x), hfst f, hfst g]

/-- The explicit counterexample's centred two-phase sign. -/
def defectCounterSign (σ : Phase) : ℝ := if σ = 0 then 1 else -1

/-- A height supported only at the origin. -/
def defectCounterHeight (x : Lattice) : ℝ := if x = 0 then 1 else 0

/-- A potential supported only at `step 1`. -/
def defectCounterPotential (x : Lattice) : ℝ := if x = step 1 then 1 else 0

/-- The centred phase sign has unit self-product defect. -/
theorem fiberProductDefect_defectCounterSign_self :
    fiberProductDefect phaseLaw defectCounterSign defectCounterSign = 1 := by
  rw [fiberProductDefect_phase_eq_quarter]
  norm_num [defectCounterSign]

/-- A bounded, centred phase dependence gives a nonzero defect after taking
the backward divergence of the literal full-stream current.  Both marginal
fields vanish, but the average diagonal stream is one. -/
theorem fairPhase_rawDiagonalStream_counterexample :
    (∫ σ, defectCounterSign σ ∂phaseLaw) = 0 ∧
      (∫ σ, rawDiagonalStream
        (fun x => defectCounterHeight x * defectCounterSign σ)
        (fun x => defectCounterPotential x * defectCounterSign σ) ∂phaseLaw) = 1 ∧
      rawDiagonalStream
        (fun x => ∫ σ, defectCounterHeight x * defectCounterSign σ ∂phaseLaw)
        (fun x => ∫ σ, defectCounterPotential x * defectCounterSign σ ∂phaseLaw) = 0 := by
  have hone : (1 : Phase) ≠ 0 := by decide
  have hzero : defectCounterSign 0 = 1 := by simp [defectCounterSign]
  have honeval : defectCounterSign 1 = -1 := by simp [defectCounterSign, hone]
  have hsign : (∫ σ, defectCounterSign σ ∂phaseLaw) = 0 := by
    rw [integral_phaseLaw_eq_two_average, hzero, honeval]
    norm_num
  have hsquare (σ : Phase) : defectCounterSign σ * defectCounterSign σ = 1 := by
    fin_cases σ
    · change defectCounterSign (0 : Phase) * defectCounterSign (0 : Phase) = 1
      rw [hzero]
      norm_num
    · change defectCounterSign (1 : Phase) * defectCounterSign (1 : Phase) = 1
      rw [honeval]
      norm_num
  have hvalue : rawDiagonalStream defectCounterHeight defectCounterPotential = 1 := by
    unfold rawDiagonalStream
    simp [defectCounterHeight, defectCounterPotential, step]
  have hraw (σ : Phase) :
      rawDiagonalStream
        (fun x => defectCounterHeight x * defectCounterSign σ)
        (fun x => defectCounterPotential x * defectCounterSign σ) =
        rawDiagonalStream defectCounterHeight defectCounterPotential := by
    calc
      _ = (defectCounterSign σ * defectCounterSign σ) *
          rawDiagonalStream defectCounterHeight defectCounterPotential := by
        unfold rawDiagonalStream
        ring
      _ = _ := by rw [hsquare, one_mul]
  refine ⟨hsign, ?_, ?_⟩
  · simp_rw [hraw]
    simp [hvalue, measureReal_def]
  · simp [integral_const_mul, hsign, rawDiagonalStream]

/-- The same nonzero conditional-product defect occurs on the actual
phase/offset product fibre, using observables independent of the offset. -/
theorem fiberProductDefect_defectCounterSign_phaseOffset (U : Rect) :
    fiberProductDefect (phaseLaw.prod (offsetLaw U))
      (fun a => defectCounterSign a.1) (fun a => defectCounterSign a.1) = 1 := by
  rw [fiberProductDefect_prod_left, fiberProductDefect_defectCounterSign_self]

/-- The exact additional cancellation needed for the actual corrector residual
and the phase-mean omitted residual to agree. -/
noncomputable def fairResidualCutoffDefect
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (xi : Axis → ℝ) : D.H :=
  streamOperator D (fairCutoffFace G D) (fairTiledTrial G D U ν hν P) +
    streamForcing D (fairCutoffFace G D) xi -
    fairEnvironmentMarginal D U (fairJointBackwardDivergence D U
      (fairTiledStreamCurrentL2 G D U ν hν P 0 0)
      (fairTiledStreamCurrentL2 G D U ν hν P 1 0))

/-- The actual residual equals the phase-mean omitted residual exactly plus
the explicit cutoff-product defect above. -/
theorem fairActualMinusCutoffResidual_eq_fairOmittedResidual_add_defect
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (xi : Axis → ℝ) :
    fairActualMinusCutoffResidual G D U ν hν P xi =
      fairOmittedResidual G D U ν hν P xi +
        fairResidualCutoffDefect G D U ν hν P xi := by
  rw [fairOmittedResidual_eq_full_sub_cutoff]
  unfold fairActualMinusCutoffResidual fairResidualCutoffDefect
  abel

end

end SquareIce.ComponentBandBridge.CumulativeFairResidualProductDefect
