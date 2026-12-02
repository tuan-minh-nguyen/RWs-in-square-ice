import SquareIce.Probability.ActualOmittedResidualCurrent
import SquareIce.InfiniteVolume.ActualBandOmittedBridge
import SquareIce.Analysis.ActualTiledAxisResidual

/-!
# Band-sharp currents for the actual omitted residual

The whole-tail current constructed in `ActualOmittedResidualCurrent` does not
by itself give the finite-band Cauchy estimates in the remaining-current step
of `qtail`.  This module applies the same constructive Riesz representation
to an arbitrary bounded stream band.  Its bound uses only the three literal
band increments, rather than the sum of two omitted tails.

The relative residual identity keeps the band forcing as a scalar source.  It
therefore separates exactly the part that must subsequently be identified with
the regularized low-frequency series from the part represented by a current.
No decay, independence, or scale-choice hypothesis is introduced.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

local instance bandCurrentFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The second stream estimate with the three actual band increments, rather
than the coarser `streamDFaceNorm` majorant. -/
theorem abs_re_inner_streamOperator_band_le (D : StationaryModel)
    (β : StreamBoundedFace D) (u : Lp ℂ 4 D.π) (g : D.H) :
    |re ⟪g, streamOperator D β (fourToTwo D u)⟫_ℂ| ≤
      4 * Real.sqrt 2 * bandFaceL4 D β * ‖u‖ * ‖D.faceMap g‖ := by
  have hraw := abs_re_inner_streamOperator_le_second_raw D β u g
  have hp2 := norm_streamDplus_le D 2 g
  have hm2 := norm_streamDminus_le D 2 g
  have hgrad := streamGradientNorm_two_le_four_faceMap D g
  have hp : ‖streamDplusLp D 2 g‖ ≤ Real.sqrt 2 * (4 * ‖D.faceMap g‖) :=
    hp2.trans (mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _))
  have hm : ‖streamDminusLp D 2 g‖ ≤ Real.sqrt 2 * (4 * ‖D.faceMap g‖) :=
    hm2.trans (mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _))
  have hu : 0 ≤ ‖u‖ := norm_nonneg _
  have hf : 0 ≤ ‖D.faceMap g‖ := norm_nonneg _
  have hY : 0 ≤ ‖(β.increment (-step 1)).toLp 4‖ := norm_nonneg _
  have hX : 0 ≤ ‖(β.increment (-step 0)).toLp 4‖ := norm_nonneg _
  have hD : 0 ≤ ‖(β.increment (-(step 0 + step 1))).toLp 4‖ := norm_nonneg _
  calc
    _ ≤ _ := hraw
    _ ≤ ‖(β.increment (-step 1)).toLp 4‖ * ‖u‖ *
          (Real.sqrt 2 * (4 * ‖D.faceMap g‖)) +
        ‖(β.increment (-step 0)).toLp 4‖ * ‖u‖ *
          (Real.sqrt 2 * (4 * ‖D.faceMap g‖)) +
        ‖(β.increment (-(step 0 + step 1))).toLp 4‖ * ‖u‖ *
          (Real.sqrt 2 * (4 * ‖D.faceMap g‖)) := by
      gcongr
    _ = 4 * Real.sqrt 2 * bandFaceL4 D β * ‖u‖ * ‖D.faceMap g‖ := by
      unfold bandFaceL4
      ring

/-- Constructive current representation of an arbitrary actual stream band.
The two current components lie in `D.H = L²`, and their squared norm is
controlled by the band's three `L⁴` increments and the trial's `L⁴` norm. -/
theorem exists_streamOperator_current (D : StationaryModel)
    (β : StreamBoundedFace D) (u : Lp ℂ 4 D.π) :
    ∃ c0 c1 : D.H,
      streamOperator D β (fourToTwo D u) = forwardDivergence D c0 c1 ∧
      ‖c0‖ ^ 2 + ‖c1‖ ^ 2 ≤
        (4 * Real.sqrt 2 * bandFaceL4 D β * ‖u‖) ^ 2 := by
  let A := forwardGradient D
  let r := streamOperator D β (fourToTwo D u)
  let C : ℝ := 4 * Real.sqrt 2 * bandFaceL4 D β * ‖u‖
  have hC : 0 ≤ C := by
    have hF := bandFaceL4_nonneg D β
    have hu : 0 ≤ ‖u‖ := norm_nonneg u
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hF) hu
  have hreal (g : D.H) : |re ⟪g, r⟫_ℂ| ≤ C * ‖A g‖ := by
    have h := abs_re_inner_streamOperator_band_le D β u g
    calc
      |re ⟪g, r⟫_ℂ| ≤
          4 * Real.sqrt 2 * bandFaceL4 D β * ‖u‖ * ‖D.faceMap g‖ := h
      _ = C * ‖A g‖ := by
        rw [faceMap_norm_eq_forwardGradient]
  have hcomplex (g : D.H) : ‖⟪r, g⟫_ℂ‖ ≤ C * ‖A g‖ :=
    norm_inner_le_of_abs_re_inner_le A r C hreal g
  obtain ⟨w, hwnorm, hw⟩ := exists_adjoint_eq_of_norm_inner_le A r C hC hcomplex
  have hstream : forwardDivergence D (w 0) (w 1) = r := by
    rw [← forwardGradient_adjoint D w]
    exact hw
  have hnormsq : ‖(w 0 : D.H)‖ ^ 2 + ‖(w 1 : D.H)‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  refine ⟨w 0, w 1, hstream.symm, ?_⟩
  rw [hnormsq]
  exact (sq_le_sq₀ (norm_nonneg _) hC).mpr hwnorm

/-- Relative omitted-residual decomposition between two actual covariant
cutoffs.  The outer residual is evaluated at the same trial as the inner one;
the scalar band forcing is not absorbed into the constructed current. -/
theorem exists_omittedResidual_band_current (D : StationaryModel)
    (inner outer : FiniteRangeFaceField) (xi : Axis → ℝ) (u : Lp ℂ 4 D.π) :
    ∃ c0 c1 : D.H,
      omittedResidual D (cutoffFace D inner) xi u =
        omittedResidual D (cutoffFace D outer) xi u +
          streamForcing D (cutoffBandFace D inner outer) xi +
          forwardDivergence D c0 c1 ∧
      ‖c0‖ ^ 2 + ‖c1‖ ^ 2 ≤
        (4 * Real.sqrt 2 * bandFaceL4 D (cutoffBandFace D inner outer) * ‖u‖) ^ 2 := by
  obtain ⟨c0, c1, hstream, hnorm⟩ :=
    exists_streamOperator_current D (cutoffBandFace D inner outer) u
  refine ⟨c0, c1, ?_, hnorm⟩
  rw [omittedResidual, omittedResidual, omittedStreamOperator_inner,
    omittedForcing_inner]
  simp only [add_apply]
  rw [hstream]
  abel

end

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual

noncomputable section

/-- Actual tiled-axis `qequ` with one cutoff-band current exposed.  The outer
omitted residual and scalar band forcing are evaluated at the *same inner
trial*.  The constructed `L²` current is added componentwise to the literal
local tiled residual, and its bound retains the exact trial norm. -/
theorem axis_qequ_omittedResidual_band_current
    (D : StationaryModel) (inner outer : FiniteRangeFaceField)
    (U : Rect) (i : Axis) (s : ℝ) :
    ∃ c0 c1 : D.H,
      -(2 : ℂ) • (D.phi i + D.G (axisTiledTrial D inner U i s)) =
        omittedResidual D (cutoffFace D outer) (Rect.unitVector i)
            (environmentMarginalTrialL4 D inner U 1 one_pos (axisDatum i s)) +
          streamForcing D (cutoffBandFace D inner outer) (Rect.unitVector i) +
          forwardDivergence D
            ((environmentMarginalBridge D inner U 1 one_pos
              (axisDatum i s)).residualZero + c0)
            ((environmentMarginalBridge D inner U 1 one_pos
              (axisDatum i s)).residualOne + c1) ∧
      ‖c0‖ ^ 2 + ‖c1‖ ^ 2 ≤
        (4 * Real.sqrt 2 * bandFaceL4 D (cutoffBandFace D inner outer) *
          ‖environmentMarginalTrialL4 D inner U 1 one_pos (axisDatum i s)‖) ^ 2 := by
  let B := environmentMarginalBridge D inner U 1 one_pos (axisDatum i s)
  let u := environmentMarginalTrialL4 D inner U 1 one_pos (axisDatum i s)
  obtain ⟨c0, c1, hband, hnorm⟩ := exists_omittedResidual_band_current
    D inner outer (fun j => (WithLp.fst (axisDatum i s)).ofLp j) u
  rw [axisDatum_forcing] at hband
  have hqequ := environmentMarginalBridge_qequ_actualOmittedResidual
    D inner U (axisDatum i s)
  rw [axisDatum_forcing, driftXi_unitVector] at hqequ
  refine ⟨c0, c1, ?_, hnorm⟩
  have hdiv : forwardDivergence D (B.residualZero + c0)
      (B.residualOne + c1) =
      forwardDivergence D B.residualZero B.residualOne +
        forwardDivergence D c0 c1 := by
    simp only [D.forwardDivergence_eq, map_add]
    abel
  change -(2 : ℂ) • (D.phi i + D.G B.trial) = _
  rw [hqequ]
  change omittedResidual D (cutoffFace D inner) (Rect.unitVector i) u +
      forwardDivergence D B.residualZero B.residualOne = _
  rw [hband, hdiv]
  abel

end

end SquareIce.InfiniteVolume.StationaryCellTrial
