/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAbsoluteBandResponse

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Conversion of the absolute-band weight to native face data

The weight in `absoluteBandSecondMoment` contains the full old minimizer and
its unscaled residual.  Minimality against the zero-corrector competitor
bounds that weight by the explicit constant-datum quadratic form.  A second
step applies the actual rectangular stream-matrix estimate with the sharp
`L²` face envelope.  Consequently the integrated statistic is controlled by
an explicit joint moment of the old and new absolute face data.

Neither step uses band increments, omitted full-height tails, finite-range
replacement fields, or a successor residual.  The first bound is an equality
for every constant old stream, which also supplies a sharpness test.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteDatum
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.MassiveResponse
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.SuccessorResponse
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.FullMassiveAssembly
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale.ConstantStream
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.CelisoCorner

noncomputable section

/-- The old-minimizer weight is bounded by the explicit constant-datum trial.
Both components of the datum occur, and the residual is the unscaled old one. -/
theorem oldMinimizerEnergySq_le_constantDatumTrial
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g₀ : Rect.Face U → ℝ) (Q : Datum2) :
    oldMinimizerEnergySq U ν hν g₀ Q ≤
      ‖WithLp.fst Q‖ ^ 2 + (ν⁻¹) ^ 2 *
        ‖datumConstant U (WithLp.snd Q) - Rect.streamOperator U g₀
          (datumConstant U (WithLp.fst Q))‖ ^ 2 := by
  let K₀ := Rect.streamOperator U g₀
  let X₀ := localPrimalMinimizer U ν hν g₀ Q
  have hmin := primalMinimizer_energy_le ν hν K₀ (datumConstant U)
    (Rect.potZero U) (Rect.solZero U) Q 0
    (pairSubspace (Rect.potZero U) (Rect.solZero U)).zero_mem
  simp only [add_zero] at hmin
  have henergy : oldMinimizerEnergySq U ν hν g₀ Q =
      ν⁻¹ * streamEnergy ν K₀ X₀ := by
    unfold oldMinimizerEnergySq streamEnergy
    dsimp only [X₀, K₀, localPrimalMinimizer]
    field_simp [hν.ne']
  calc
    oldMinimizerEnergySq U ν hν g₀ Q = ν⁻¹ * streamEnergy ν K₀ X₀ := henergy
    _ ≤ ν⁻¹ * streamEnergy ν K₀ (constantMap (datumConstant U) Q) :=
      mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hν.le)
    _ = _ := by
      simp only [streamEnergy, constantMap_fst, constantMap_snd,
        FiniteCell.Response.Grid.datumConstant_norm_sq]
      field_simp [hν.ne']
      ring

/-- Every face value is bounded by the square root of the literal absolute
face-energy sum.  This avoids the extra number-of-faces factor coming from an
`L¹` envelope. -/
lemma abs_face_le_sqrt_bandFaceSquareSum {U : Rect}
    (g : Rect.Face U → ℝ) (f : Rect.Face U) :
    |g f| ≤ Real.sqrt (bandFaceSquareSum g) := by
  apply Real.le_sqrt_of_sq_le
  unfold bandFaceSquareSum
  exact Finset.single_le_sum (fun i _hi => sq_nonneg |g i|) (Finset.mem_univ f)

/-- Squared stream-matrix estimate using only the old absolute face energy. -/
lemma streamOperator_datumConstant_sq_le_faceSquare
    (U : Rect) (g : Rect.Face U → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖Rect.streamOperator U g (datumConstant U p)‖ ^ 2 ≤
      4 * bandFaceSquareSum g * ‖p‖ ^ 2 := by
  have hnorm := Rect.streamOperator_norm_apply_le U g (datumConstant U p)
    (abs_face_le_sqrt_bandFaceSquareSum g)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc
    _ ≤ (2 * Real.sqrt (bandFaceSquareSum g) * ‖datumConstant U p‖) ^ 2 := hsq
    _ = 4 * bandFaceSquareSum g * ‖p‖ ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt (bandFaceSquareSum_nonneg g),
        FiniteCell.Response.Grid.datumConstant_norm_sq]
      ring

/-- Explicit datum/face cap for the complete old-minimizer weight. -/
def oldMinimizerDatumFaceBound (U : Rect) (ν : ℝ)
    (g : Rect.Face U → ℝ) (Q : Datum2) : ℝ :=
  (1 + 8 * (ν⁻¹) ^ 2 * bandFaceSquareSum g) * ‖WithLp.fst Q‖ ^ 2 +
    2 * (ν⁻¹) ^ 2 * ‖WithLp.snd Q‖ ^ 2

@[simp] lemma oldMinimizerDatumFaceBound_nonneg
    (U : Rect) (ν : ℝ) (g : Rect.Face U → ℝ) (Q : Datum2) :
    0 ≤ oldMinimizerDatumFaceBound U ν g Q := by
  unfold oldMinimizerDatumFaceBound
  apply add_nonneg
  · apply mul_nonneg
    · apply add_nonneg zero_le_one
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (bandFaceSquareSum_nonneg g)
    · exact sq_nonneg _
  · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)

/-- Quadratic-form conversion of the old-minimizer energy to the datum and the
old cell's absolute face energy. -/
theorem oldMinimizerEnergySq_le_datumFaceBound
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g₀ : Rect.Face U → ℝ) (Q : Datum2) :
    oldMinimizerEnergySq U ν hν g₀ Q ≤ oldMinimizerDatumFaceBound U ν g₀ Q := by
  have htrial := oldMinimizerEnergySq_le_constantDatumTrial U ν hν g₀ Q
  have hmatrix := streamOperator_datumConstant_sq_le_faceSquare U g₀ (WithLp.fst Q)
  have hsub : ‖datumConstant U (WithLp.snd Q) - Rect.streamOperator U g₀
      (datumConstant U (WithLp.fst Q))‖ ^ 2 ≤
      2 * (‖WithLp.snd Q‖ ^ 2 +
        4 * bandFaceSquareSum g₀ * ‖WithLp.fst Q‖ ^ 2) := by
    calc
      _ ≤ (‖datumConstant U (WithLp.snd Q)‖ +
          ‖Rect.streamOperator U g₀ (datumConstant U (WithLp.fst Q))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      _ ≤ 2 * (‖datumConstant U (WithLp.snd Q)‖ ^ 2 +
          ‖Rect.streamOperator U g₀ (datumConstant U (WithLp.fst Q))‖ ^ 2) := add_sq_le
      _ ≤ _ := by
        rw [FiniteCell.Response.Grid.datumConstant_norm_sq]
        gcongr
  unfold oldMinimizerDatumFaceBound
  calc
    oldMinimizerEnergySq U ν hν g₀ Q ≤
        ‖WithLp.fst Q‖ ^ 2 + (ν⁻¹) ^ 2 *
          ‖datumConstant U (WithLp.snd Q) - Rect.streamOperator U g₀
            (datumConstant U (WithLp.fst Q))‖ ^ 2 := htrial
    _ ≤ ‖WithLp.fst Q‖ ^ 2 + (ν⁻¹) ^ 2 *
        (2 * (‖WithLp.snd Q‖ ^ 2 +
          4 * bandFaceSquareSum g₀ * ‖WithLp.fst Q‖ ^ 2)) := by gcongr
    _ = _ := by ring

/-- The sharper constant-datum bound is an equality for every constant old
stream.  Thus no variational slack is introduced on that nonzero-old-field
family, including its full residual term. -/
theorem oldMinimizerEnergySq_constantStream
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (c : ℝ) (Q : Datum2) :
    oldMinimizerEnergySq U ν hν (fun _ => c) Q =
      ‖WithLp.fst Q‖ ^ 2 + (ν⁻¹) ^ 2 *
        ‖datumConstant U (WithLp.snd Q) - Rect.streamOperator U (fun _ => c)
          (datumConstant U (WithLp.fst Q))‖ ^ 2 := by
  unfold oldMinimizerEnergySq
  rw [localPrimalMinimizer_constantStream]
  simp only [constantMap_fst, constantMap_snd,
    FiniteCell.Response.Grid.datumConstant_norm_sq]

/-- Exact unit-rate evaluation for a constant old stream and a pure potential
datum.  The matrix `-2cJ` contributes `4*c²` times the datum energy; in
particular the nonzero old residual is not dropped. -/
theorem oldMinimizerEnergySq_constantStream_potentialDatum_unit
    (U : Rect) (c : ℝ) (p : Fin 2 → ℝ) :
    oldMinimizerEnergySq U 1 one_pos (fun _ => c) (potentialDatum p) =
      (1 + 4 * c ^ 2) * (p 0 ^ 2 + p 1 ^ 2) := by
  rw [oldMinimizerEnergySq_constantStream]
  simp only [potentialDatum, withLp_fst_pair, withLp_snd_pair, inv_one,
    one_pow, one_mul, map_zero, zero_sub, norm_neg]
  change ‖WithLp.toLp 2 p‖ ^ 2 + ‖Rect.streamOperator U (fun _ => c)
    (Rect.constantField U p)‖ ^ 2 = _
  rw [Rect.streamOperator_const_constant, Rect.constantField_norm_sq]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs, Rect.gaugeMap_zero, Rect.gaugeMap_one]
  ring

/-- Integrated conversion: the literal absolute-band statistic is bounded by
an explicit joint old/new absolute-face moment. -/
theorem absoluteBandSecondMoment_le_datumFaceMoment
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (g₀ gb : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (hA : Integrable (fun a => oldMinimizerEnergySq U ν hν (g₀ a) Q *
      bandFaceSquareSum (gb a)) μ)
    (hC : Integrable (fun a => oldMinimizerDatumFaceBound U ν (g₀ a) Q *
      bandFaceSquareSum (gb a)) μ) :
    absoluteBandSecondMoment U g₀ gb μ ν hν Q ≤
      ∫ a, oldMinimizerDatumFaceBound U ν (g₀ a) Q * bandFaceSquareSum (gb a) ∂μ := by
  unfold absoluteBandSecondMoment
  apply integral_mono hA hC
  intro a
  exact mul_le_mul_of_nonneg_right
    (oldMinimizerEnergySq_le_datumFaceBound U ν hν (g₀ a) Q)
    (bandFaceSquareSum_nonneg (gb a))

/-- Literal native cumulative successor form.  The carrier is still the
original augmented law product the independent offset law; no independence
of the old field and next band is assumed. -/
theorem cumulativeAbsoluteBandSecondMoment_le_datumFaceMoment
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (hA : Integrable (fun a => oldMinimizerEnergySq U ν hν
      (nativeOldCellData D hfinite N U a) Q *
      bandFaceSquareSum (nativeNextBandCellData D hfinite N U a))
      ((law D).prod (offsetLaw U)))
    (hC : Integrable (fun a => oldMinimizerDatumFaceBound U ν
      (nativeOldCellData D hfinite N U a) Q *
      bandFaceSquareSum (nativeNextBandCellData D hfinite N U a))
      ((law D).prod (offsetLaw U))) :
    cumulativeAbsoluteBandSecondMoment D hfinite N U ν hν Q ≤
      ∫ a, oldMinimizerDatumFaceBound U ν (nativeOldCellData D hfinite N U a) Q *
        bandFaceSquareSum (nativeNextBandCellData D hfinite N U a)
        ∂(law D).prod (offsetLaw U) := by
  exact absoluteBandSecondMoment_le_datumFaceMoment
    U _ _ _ ν hν Q hA hC

end

end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion
