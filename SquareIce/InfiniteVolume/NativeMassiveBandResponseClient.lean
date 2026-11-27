/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeMassiveBandResponse
import SquareIce.InfiniteVolume.BandForcingAbsoluteDatumClient
import SquareIce.InfiniteVolume.NativeSuccessorCellCorrectorClient

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Nonzero corner client of the massive band-response estimate

The old field is zero and the new band is the nonconstant one-corner stream on
`cell22`. This is a deterministic finite-cell test, not a claimed normalized
square-ice dyadic band. Unlike the constant-stream obstruction, its actual
zero-boundary corrector difference and its massive energy are nonzero. The
complete band forcing is positive and at most four. The new stability theorem
then gives explicit numerical mass, residual and local `F-R` bounds.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.MassiveResponse.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteDatum.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.MassiveResponse
open SquareIce.CelisoDuality.AEChangingCellResidual.LocalMass
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.CelisoCorner

noncomputable section

/-- A deterministic cell datum as a finite-range map on an arbitrary sample
space. This is used only for the concrete client and makes the carrier and
measure explicit. -/
def constantCellData {α : Type*} [MeasurableSpace α] (U : Rect)
    (g : Rect.Face U → ℝ) : FiniteRangeMap α (Rect.Face U → ℝ) where
  toFun _ := g
  measurable_toFun := measurable_const
  finite_range := by
    apply (Set.finite_singleton g).subset
    rintro _ ⟨a, rfl⟩
    exact Set.mem_singleton g

/-- Old zero stream on the one-point carrier. -/
def cornerOldData : FiniteRangeMap Unit (Rect.Face cell22 → ℝ) :=
  constantCellData cell22 (fun _ => 0)

/-- Nonconstant one-corner band on the same carrier. -/
def cornerBandData : FiniteRangeMap Unit (Rect.Face cell22 → ℝ) :=
  constantCellData cell22 cornerHeight

@[simp] lemma cornerOldData_apply (a : Unit) :
    cornerOldData.toFun a = (fun _ => 0) := rfl

@[simp] lemma cornerBandData_apply (a : Unit) :
    cornerBandData.toFun a = cornerHeight := rfl

/-- The corner band moment is the pointwise complete forcing, with no hidden
expectation or normalization. -/
lemma cornerBandForcingMoment_dirac :
    cellBandForcingMoment cell22 cornerOldData cornerBandData (Measure.dirac ())
      1 one_pos cornerDatum =
    localBandForcingSq cell22 1 one_pos (fun _ => 0) cornerHeight cornerDatum := by
  simp [cellBandForcingMoment]

/-- The old-potential band moment has the same explicit one-point evaluation. -/
lemma cornerBandPotentialForcingMoment_dirac :
    cellBandPotentialForcingMoment cell22 cornerOldData cornerBandData
      (Measure.dirac ()) 1 one_pos cornerDatum =
    localBandPotentialForcingSq cell22 1 one_pos (fun _ => 0) cornerHeight cornerDatum := by
  simp [cellBandPotentialForcingMoment]

/-- Positivity and absolute-envelope bound of the complete corner source. -/
lemma cornerBandForcing_pos_and_le_four :
    0 < cellBandForcingMoment cell22 cornerOldData cornerBandData
        (Measure.dirac ()) 1 one_pos cornerDatum ∧
      cellBandForcingMoment cell22 cornerOldData cornerBandData
        (Measure.dirac ()) 1 one_pos cornerDatum ≤ 4 := by
  rw [cornerBandForcingMoment_dirac]
  simpa only [localBandForcingSq] using cornerHeight_bandForcing_pos_and_le_four

/-- The old-potential channel is bounded by the complete channel after
integration as well as pointwise. -/
lemma cornerBandPotentialForcingMoment_le :
    cellBandPotentialForcingMoment cell22 cornerOldData cornerBandData
      (Measure.dirac ()) 1 one_pos cornerDatum ≤
    cellBandForcingMoment cell22 cornerOldData cornerBandData
      (Measure.dirac ()) 1 one_pos cornerDatum := by
  rw [cornerBandPotentialForcingMoment_dirac, cornerBandForcingMoment_dirac]
  exact localBandPotentialForcingSq_le cell22 1 one_pos _ _ _

/-- **Nonzero actual client.** At unit rate, on the `2×2` nonconstant corner,
the massive corrector difference is strictly positive and satisfies
`Mλ ≤ 32λ+4`. The normalized residual and local dual increments satisfy the
numerical consequences `R≤16`, `D≤40` and `Mλ+D≤32λ+44` of the proved band
certificates. No `d≤1`, current-smallness or changing-scale assumption occurs. -/
theorem corner_massive_band_response_client {lambda : ℝ} (hlambda : 0 < lambda) :
    let B := cellBandForcingMoment cell22 cornerOldData cornerBandData
      (Measure.dirac ()) 1 one_pos cornerDatum
    let M := cellMassivePrimalDifferenceIntegral cell22 cornerOldData.toFun
      (fun a => cornerOldData.toFun a + cornerBandData.toFun a)
      (Measure.dirac ()) 1 one_pos cornerDatum lambda
    let R := cellNormalizedResidualDifferenceMoment cell22 cornerOldData cornerBandData
      (Measure.dirac ()) 1 one_pos cornerDatum
    let D := cellDualResidualDifferenceMoment cell22 cornerOldData cornerBandData
      (Measure.dirac ()) 1 one_pos cornerDatum
    0 < B ∧ B ≤ 4 ∧ 0 < M ∧ M ≤ 32 * lambda + 4 ∧
      R ≤ 16 ∧ D ≤ 40 ∧ M + D ≤ 32 * lambda + 44 := by
  dsimp only
  let B := cellBandForcingMoment cell22 cornerOldData cornerBandData
    (Measure.dirac ()) 1 one_pos cornerDatum
  let BF := cellBandPotentialForcingMoment cell22 cornerOldData cornerBandData
    (Measure.dirac ()) 1 one_pos cornerDatum
  let M := cellMassivePrimalDifferenceIntegral cell22 cornerOldData.toFun
    (fun a => cornerOldData.toFun a + cornerBandData.toFun a)
    (Measure.dirac ()) 1 one_pos cornerDatum lambda
  let R := cellNormalizedResidualDifferenceMoment cell22 cornerOldData cornerBandData
    (Measure.dirac ()) 1 one_pos cornerDatum
  let D := cellDualResidualDifferenceMoment cell22 cornerOldData cornerBandData
    (Measure.dirac ()) 1 one_pos cornerDatum
  have hB := cornerBandForcing_pos_and_le_four
  change 0 < B ∧ B ≤ 4 at hB
  have hBF : BF ≤ B := cornerBandPotentialForcingMoment_le
  have hM := cellMassivePrimalDifferenceIntegral_le_bandForcing
    cell22 cornerOldData cornerBandData (Measure.dirac ()) 1 one_pos cornerDatum
    hlambda.le
  change M ≤ (2 * lambda * (2 : ℝ) ^ 2 + 1) * (1 : ℝ)⁻¹ ^ 2 * B at hM
  have hR := cellNormalizedResidualDifferenceMoment_le_bandForcing
    cell22 cornerOldData cornerBandData (Measure.dirac ()) 1 one_pos cornerDatum
  change R ≤ 2 * (1 : ℝ)⁻¹ ^ 2 * (B + BF) at hR
  have hD := cellDualResidualDifferenceMoment_le_bandForcing
    cell22 cornerOldData cornerBandData (Measure.dirac ()) 1 one_pos cornerDatum
  change D ≤ 2 * (1 : ℝ)⁻¹ ^ 2 * (3 * B + 2 * BF) at hD
  have hJ := cellMassivePrimal_add_nu_dualDifference_le_bandForcing
    cell22 cornerOldData cornerBandData (Measure.dirac ()) 1 one_pos cornerDatum
    hlambda.le
  simp only [one_mul] at hJ
  change M + D ≤ ((2 * lambda * (2 : ℝ) ^ 2 + 1) * (1 : ℝ)⁻¹ ^ 2 +
    6 * (1 : ℝ)⁻¹) * B + 4 * (1 : ℝ)⁻¹ * BF at hJ
  have hMpos : 0 < M := by
    have hGpos : 0 < ‖Rect.gradient cell22
        (localPotential cell22 1 one_pos ((fun _ => 0) + cornerHeight) cornerDatum -
          localPotential cell22 1 one_pos (fun _ => 0) cornerDatum).1‖ ^ 2 := by
      have h := sq_pos_of_ne_zero
        (norm_ne_zero_iff.mpr corner_dirichletGradient_difference_ne_zero)
      change 0 < ‖Rect.gradient cell22
        (localPotential cell22 1 one_pos cornerHeight cornerDatum -
          localPotential cell22 1 one_pos (fun _ => 0) cornerDatum).1‖ ^ 2 at h
      have hzero : (fun _ : Rect.Face cell22 => (0 : ℝ)) = 0 := rfl
      simpa only [hzero, zero_add] using h
    have hV : 0 ≤ Rect.vertexInner cell22
        (localPotential cell22 1 one_pos ((fun _ => 0) + cornerHeight) cornerDatum -
          localPotential cell22 1 one_pos (fun _ => 0) cornerDatum).1
        (localPotential cell22 1 one_pos ((fun _ => 0) + cornerHeight) cornerDatum -
          localPotential cell22 1 one_pos (fun _ => 0) cornerDatum).1 :=
      vertexInner_self_nonneg cell22 _
    change 0 ≤ Rect.vertexInner cell22
      ((localPotential cell22 1 one_pos ((fun _ => 0) + cornerHeight) cornerDatum).1 -
        (localPotential cell22 1 one_pos (fun _ => 0) cornerDatum).1)
      ((localPotential cell22 1 one_pos ((fun _ => 0) + cornerHeight) cornerDatum).1 -
        (localPotential cell22 1 one_pos (fun _ => 0) cornerDatum).1) at hV
    change 0 < ‖Rect.gradient cell22
      ((localPotential cell22 1 one_pos ((fun _ => 0) + cornerHeight) cornerDatum).1 -
        (localPotential cell22 1 one_pos (fun _ => 0) cornerDatum).1)‖ ^ 2 at hGpos
    dsimp [M, cellMassivePrimalDifferenceIntegral]
    simp only [integral_dirac, one_mul]
    nlinarith [mul_nonneg hlambda.le hV]
  refine ⟨hB.1, hB.2, hMpos, ?_, ?_, ?_, ?_⟩
  · change M ≤ 32 * lambda + 4
    norm_num at hM
    nlinarith
  · change R ≤ 16
    norm_num at hR
    nlinarith
  · change D ≤ 40
    norm_num at hD
    nlinarith
  · change M + D ≤ 32 * lambda + 44
    norm_num at hJ
    nlinarith

end

end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.MassiveResponse.Client
