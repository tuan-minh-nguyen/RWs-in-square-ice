/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.ConstantStreamCommonScaleClient

/-!
# Exact omitted datum forcing on the constant-stream finite-orbit client

For a constant cutoff all three cutoff increments vanish.  On the native
sixteen-environment orbit, the two axial omitted coefficients have `L²` norm
one and the diagonal coefficient has squared norm `1/2`.  Consequently the
literal `axisOmittedForcingNorm` is `2 + sqrt 2 / 2`, and the previously proved
quarter-mass residual budget `16 + 16*N^2` is exactly `88 + 32*sqrt 2`.
This is only a fixed-cell forcing computation, not a changing-cell estimate.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale.ConstantStream.Client.OmittedForcing

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CellGrid.Rect
open SquareIce.Analysis
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale.ConstantStream

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

private lemma streamBoundedFace_norm_two_sq (D : StationaryModel)
    (χ : StreamBoundedFace D) :
    ‖χ.toLp 2‖ ^ 2 = ∫ ω, ‖χ.complex ω‖ ^ 2 ∂D.π := by
  rw [StreamBoundedFace.toLp, Lp.norm_toLp,
    (χ.memLp 2).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  let I : ℝ := ∫ ω, ‖χ.complex ω‖ ^ 2 ∂D.π
  have hI : 0 ≤ I := integral_nonneg fun ω => sq_nonneg _
  have hr : 0 ≤ I ^ (2 : ℝ)⁻¹ := Real.rpow_nonneg hI _
  change (ENNReal.ofReal (I ^ (2 : ℝ)⁻¹)).toReal ^ 2 = I
  rw [ENNReal.toReal_ofReal hr, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt hI]

private lemma omittedNegYFace_constantFaceField_complex (D : StationaryModel)
    (c : ℝ) (ω : Environment) :
    (omittedNegYFace D (StationaryModel.cutoffFace D (constantFaceField c))).complex ω =
      (fullHeightNegYFace D).complex ω := by
  rw [omittedNegYFace_cutoffFace_complex, ← fullHeightNegYFace_eq_height D ω]
  simp [constantFaceField]

private lemma omittedNegXFace_constantFaceField_complex (D : StationaryModel)
    (c : ℝ) (ω : Environment) :
    (omittedNegXFace D (StationaryModel.cutoffFace D (constantFaceField c))).complex ω =
      (fullHeightNegXFace D).complex ω := by
  rw [omittedNegXFace_cutoffFace_complex, ← fullHeightNegXFace_eq_height D ω]
  simp [constantFaceField]

private lemma omittedNegDiagonalFace_constantFaceField_complex (D : StationaryModel)
    (c : ℝ) (ω : Environment) :
    (omittedNegDiagonalFace D
      (StationaryModel.cutoffFace D (constantFaceField c))).complex ω =
      (fullHeightNegDiagonalFace D).complex ω := by
  rw [omittedNegDiagonalFace_cutoffFace_complex,
    ← fullHeightNegDiagonalFace_eq_height D ω]
  simp [constantFaceField]

private lemma omittedNegYFace_constantFaceField_norm_sq (D : StationaryModel) (c : ℝ) :
    ‖(omittedNegYFace D
      (StationaryModel.cutoffFace D (constantFaceField c))).toLp 2‖ ^ 2 = 1 := by
  rw [streamBoundedFace_norm_two_sq]
  simp_rw [omittedNegYFace_constantFaceField_complex, fullHeightNegYFace_complex]
  have hpoint (ω : Environment) : ‖-(arrow 0 ω 0 : ℂ)‖ ^ 2 = (1 : ℝ) := by
    rcases arrow_pm 0 ω 0 with h | h <;> rw [h] <;> norm_num
  simp_rw [hpoint]
  simp

private lemma omittedNegXFace_constantFaceField_norm_sq (D : StationaryModel) (c : ℝ) :
    ‖(omittedNegXFace D
      (StationaryModel.cutoffFace D (constantFaceField c))).toLp 2‖ ^ 2 = 1 := by
  rw [streamBoundedFace_norm_two_sq]
  simp_rw [omittedNegXFace_constantFaceField_complex, fullHeightNegXFace_complex]
  have hpoint (ω : Environment) : ‖(arrow 1 ω 0 : ℂ)‖ ^ 2 = (1 : ℝ) := by
    rcases arrow_pm 1 ω 0 with h | h <;> rw [h] <;> norm_num
  simp_rw [hpoint]
  simp

/-- The negative-`Y` omitted datum coefficient has exact `L²` norm one for
any constant cutoff on any stationary model. -/
theorem omittedNegYFace_constantFaceField_norm (D : StationaryModel) (c : ℝ) :
    ‖(omittedNegYFace D
      (StationaryModel.cutoffFace D (constantFaceField c))).toLp 2‖ = 1 := by
  have h := omittedNegYFace_constantFaceField_norm_sq D c
  nlinarith [norm_nonneg ((omittedNegYFace D
    (StationaryModel.cutoffFace D (constantFaceField c))).toLp 2)]

/-- The negative-`X` omitted datum coefficient has exact `L²` norm one for
any constant cutoff on any stationary model. -/
theorem omittedNegXFace_constantFaceField_norm (D : StationaryModel) (c : ℝ) :
    ‖(omittedNegXFace D
      (StationaryModel.cutoffFace D (constantFaceField c))).toLp 2‖ = 1 := by
  have h := omittedNegXFace_constantFaceField_norm_sq D c
  nlinarith [norm_nonneg ((omittedNegXFace D
    (StationaryModel.cutoffFace D (constantFaceField c))).toLp 2)]

private def diagonalArrowSample (z : Environment.Torus.Vertex 4) : ℤ :=
  -(arrow 0 (FiniteOrbitExample.sampleEnv z) 0) +
    arrow 1 (FiniteOrbitExample.sampleEnv z) (-step 1)

private lemma omittedNegDiagonalFace_sampleEnv_complex
    (z : Environment.Torus.Vertex 4) :
    (omittedNegDiagonalFace FiniteOrbitExample.model
      (StationaryModel.cutoffFace FiniteOrbitExample.model
        (constantFaceField (1 / 2 : ℝ)))).complex (FiniteOrbitExample.sampleEnv z) =
      (diagonalArrowSample z : ℂ) := by
  rw [omittedNegDiagonalFace_constantFaceField_complex, fullHeightNegDiagonalFace_complex]
  simp only [diagonalArrowSample, Int.cast_add, Int.cast_neg]

private lemma diagonalArrowSample_sum_sq :
    (∑ z : Environment.Torus.Vertex 4, diagonalArrowSample z ^ 2) = 8 := by
  decide +kernel

private lemma diagonalArrowSample_norm_sum_sq :
    (∑ z : Environment.Torus.Vertex 4, ‖(diagonalArrowSample z : ℂ)‖ ^ 2) = (8 : ℝ) := by
  exact_mod_cast diagonalArrowSample_sum_sq

/-- On the actual sixteen-environment orbit, the diagonal omitted coefficient
has squared `L²` norm `1/2`.  Only two translates contribute, each with
squared arrow-sum four. -/
theorem finiteOrbit_halfstream_omittedNegDiagonal_norm_sq :
    ‖(omittedNegDiagonalFace FiniteOrbitExample.model
      (StationaryModel.cutoffFace FiniteOrbitExample.model
        (constantFaceField (1 / 2 : ℝ)))).toLp 2‖ ^ 2 = 1 / 2 := by
  rw [streamBoundedFace_norm_two_sq]
  change (∫ ω, ‖(omittedNegDiagonalFace FiniteOrbitExample.model
      (StationaryModel.cutoffFace FiniteOrbitExample.model
        (constantFaceField (1 / 2 : ℝ)))).complex ω‖ ^ 2
      ∂FiniteOrbitExample.orbitMeasure) = 1 / 2
  have hm : AEStronglyMeasurable (fun ω : Environment =>
      ‖(omittedNegDiagonalFace FiniteOrbitExample.model
        (StationaryModel.cutoffFace FiniteOrbitExample.model
          (constantFaceField (1 / 2 : ℝ)))).complex ω‖ ^ 2)
      FiniteOrbitExample.orbitMeasure :=
    ((omittedNegDiagonalFace FiniteOrbitExample.model
      (StationaryModel.cutoffFace FiniteOrbitExample.model
        (constantFaceField (1 / 2 : ℝ)))).measurable_complex.norm.pow_const 2).aestronglyMeasurable
  rw [FiniteOrbitExample.orbitMeasure,
    integral_map FiniteOrbitExample.measurable_sampleEnv.aemeasurable hm]
  unfold FiniteOrbitExample.orbitUniform
  rw [TorusLimit.integral_uniformPmfMeasure]
  simp_rw [omittedNegDiagonalFace_sampleEnv_complex]
  rw [diagonalArrowSample_norm_sum_sq]
  norm_num

/-- The exact diagonal norm is `sqrt 2 / 2`, not merely its bounded-face
majorant two. -/
theorem finiteOrbit_halfstream_omittedNegDiagonal_norm :
    ‖(omittedNegDiagonalFace FiniteOrbitExample.model
      (StationaryModel.cutoffFace FiniteOrbitExample.model
        (constantFaceField (1 / 2 : ℝ)))).toLp 2‖ = Real.sqrt 2 / 2 := by
  have hsq := finiteOrbit_halfstream_omittedNegDiagonal_norm_sq
  have hsqrt : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn := norm_nonneg ((omittedNegDiagonalFace FiniteOrbitExample.model
    (StationaryModel.cutoffFace FiniteOrbitExample.model
      (constantFaceField (1 / 2 : ℝ)))).toLp 2)
  nlinarith [Real.sqrt_nonneg (2 : ℝ)]

/-- The literal three-coefficient omitted datum forcing norm on the native
nonzero constant half-stream is exactly `2 + sqrt 2 / 2`. -/
theorem finiteOrbit_halfstream_axisOmittedForcingNorm :
    axisOmittedForcingNorm FiniteOrbitExample.model
      (constantFaceField (1 / 2 : ℝ)) = 2 + Real.sqrt 2 / 2 := by
  unfold axisOmittedForcingNorm
  rw [omittedNegYFace_constantFaceField_norm, omittedNegXFace_constantFaceField_norm,
    finiteOrbit_halfstream_omittedNegDiagonal_norm]
  ring

/-- In particular the separate omitted datum forcing is strictly nonzero and
strictly larger than the two axial contributions alone. -/
theorem finiteOrbit_halfstream_axisOmittedForcingNorm_gt_two :
    2 < axisOmittedForcingNorm FiniteOrbitExample.model
      (constantFaceField (1 / 2 : ℝ)) := by
  rw [finiteOrbit_halfstream_axisOmittedForcingNorm]
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- The complete previously proved residual budget is the explicit number
`88 + 32*sqrt 2`; its strong omitted-stream part is zero, while this identity
retains the full inverse-mass datum-forcing contribution. -/
theorem finiteOrbit_halfstream_axis0_residualBudget_explicit :
    axisCommonScaleResidualBudget FiniteOrbitExample.model
      (constantFaceField (1 / 2 : ℝ)) rect22 0 1 (8 * (1 / 2 : ℝ) ^ 2) (1 / 4) =
    88 + 32 * Real.sqrt 2 := by
  rw [finiteOrbit_halfstream_axis0_residualBudget,
    finiteOrbit_halfstream_axisOmittedForcingNorm]
  have hsqrt : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith

/-- The existing native response cap specializes to the explicit bound
`88 + 32*sqrt 2`, with no discarded forcing or extra small-mass hypothesis. -/
theorem finiteOrbit_halfstream_axis0_massiveResponse_cap_explicit :
    |FiniteOrbitExample.model.massiveResponse (by norm_num : (0 : ℝ) < 1 / 4)
      (FiniteOrbitExample.model.phi 0)| ≤ 88 + 32 * Real.sqrt 2 := by
  calc
    _ ≤ 16 + 16 * (axisOmittedForcingNorm FiniteOrbitExample.model
        (constantFaceField (1 / 2 : ℝ))) ^ 2 :=
      finiteOrbit_halfstream_axis0_massiveResponse_cap
    _ = 88 + 32 * Real.sqrt 2 := by
      rw [finiteOrbit_halfstream_axisOmittedForcingNorm]
      have hsqrt : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      nlinarith

end

end SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale.ConstantStream.Client.OmittedForcing
