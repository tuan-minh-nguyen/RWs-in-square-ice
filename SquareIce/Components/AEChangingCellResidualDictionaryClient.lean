/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualDictionary
import SquareIce.Components.AEFourfoldChangingCellTransportClient

/-!
# Nonzero actual client of the changing-cell residual dictionary

The client is the genuine Unit-indexed finite square-ice band.  At every
nonzero datum its original joint local energy is strictly positive by native
coercivity.  The original source has second moment `3/4`, and the original
local potential/residual quantities are bounded by the fourfold response on
the actual symmetric augmentation with the explicitly retained constants.
This is a bounded finite-model client, not E1, a changing-cell `celiso`, or a
physical small-mass response.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoTranspose.DihedralObservable
open SquareIce.CelisoDuality.AEFourfoldMeanCell
open SquareIce.CelisoDuality.AEFourfoldChangingCell
open SquareIce.CelisoDuality.AEFourfoldChangingCell.Client
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoReversal.AEPhaseResponse
open TorusLimit FiniteOrbitExample

noncomputable section

local instance clientOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Actual nonzero original band, positive original joint local energy and
all three local-energy/dual-residual transport conclusions. -/
theorem finiteOrbit_nonzero_localEnergy_and_residual_transport
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (hP : P ≠ 0) :
    (∫ ω, (actualBand.value seed ω) ^ 2 ∂model.π) = 3 / 4 ∧
    0 < localGradientMoment (squareRect N hN)
        (phaseJointCellDataMap actualBand σ (squareRect N hN) 0)
        (model.π.prod (offsetLaw (squareRect N hN))) ν hν P +
      localResidualMoment (squareRect N hN)
        (phaseJointCellDataMap actualBand σ (squareRect N hN) 0)
        (model.π.prod (offsetLaw (squareRect N hN))) ν hν P ∧
    ν * (localGradientMoment (squareRect N hN)
        (phaseJointCellDataMap actualBand σ (squareRect N hN) 0)
        (model.π.prod (offsetLaw (squareRect N hN))) ν hν P +
      localResidualMoment (squareRect N hN)
        (phaseJointCellDataMap actualBand σ (squareRect N hN) 0)
        (model.π.prod (offsetLaw (squareRect N hN))) ν hν P) ≤
      64 * observableOrbitMean finiteOrbitSymmetricLaw (phaseObservable actualBand σ)
        hN ν hν P P ∧
    ν * localResidualMoment (squareRect N hN)
      (phaseJointCellDataMap actualBand σ (squareRect N hN) 0)
      (model.π.prod (offsetLaw (squareRect N hN))) ν hν P ≤
      64 * observableOrbitMean finiteOrbitSymmetricLaw (phaseObservable actualBand σ)
        hN ν hν P P ∧
    ν * localDifferenceMoment (squareRect N hN)
      (phaseJointCellDataMap actualBand σ (squareRect N hN) 0)
      (model.π.prod (offsetLaw (squareRect N hN))) ν hν P ≤
      64 * observableOrbitMean finiteOrbitSymmetricLaw (phaseObservable actualBand σ)
        hN ν hν P P - 2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  refine ⟨integral_band_value_sq, ?_, ?_, ?_, ?_⟩
  · exact localEnergy_pos (squareRect N hN)
      (phaseJointCellDataMap actualBand σ (squareRect N hN) 0)
      (model.π.prod (offsetLaw (squareRect N hN))) ν hν P hP
  · exact legacy_phase_localEnergy_le_sixtyfour_orbitMean actualBand
      finiteOrbit_original_scaled_le_symmetric σ hN ν hν P
  · exact legacy_phase_localResidual_le_sixtyfour_orbitMean actualBand
      finiteOrbit_original_scaled_le_symmetric σ hN ν hν P
  · exact legacy_phase_localDifference_le_sixtyfour_orbitMean actualBand
      finiteOrbit_original_scaled_le_symmetric σ hN ν hν P

/-- The concrete unit potential/flux datum satisfies the nonzero premise;
hence the residual client is not a zero-or-empty-band test. -/
theorem finiteOrbit_unitDatum_nonzero_localEnergy_and_residual_transport
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    0 < localGradientMoment (squareRect N hN)
        (phaseJointCellDataMap actualBand σ (squareRect N hN) 0)
        (model.π.prod (offsetLaw (squareRect N hN))) ν hν
          (FiniteCell.pair CelisoTranspose.SquareOrbit.e0 CelisoTranspose.SquareOrbit.e0) +
      localResidualMoment (squareRect N hN)
        (phaseJointCellDataMap actualBand σ (squareRect N hN) 0)
        (model.π.prod (offsetLaw (squareRect N hN))) ν hν
          (FiniteCell.pair CelisoTranspose.SquareOrbit.e0 CelisoTranspose.SquareOrbit.e0) ∧
    ν * localDifferenceMoment (squareRect N hN)
      (phaseJointCellDataMap actualBand σ (squareRect N hN) 0)
      (model.π.prod (offsetLaw (squareRect N hN))) ν hν
        (FiniteCell.pair CelisoTranspose.SquareOrbit.e0 CelisoTranspose.SquareOrbit.e0) ≤
      64 * observableOrbitMean finiteOrbitSymmetricLaw (phaseObservable actualBand σ)
        hN ν hν
          (FiniteCell.pair CelisoTranspose.SquareOrbit.e0 CelisoTranspose.SquareOrbit.e0)
          (FiniteCell.pair CelisoTranspose.SquareOrbit.e0 CelisoTranspose.SquareOrbit.e0) -
        2 * inner ℝ CelisoTranspose.SquareOrbit.e0 CelisoTranspose.SquareOrbit.e0 := by
  let P : Datum2 := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
    CelisoTranspose.SquareOrbit.e0
  have hP : P ≠ 0 := by
    intro h
    have he : (CelisoTranspose.SquareOrbit.e0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
      congrArg WithLp.fst h
    have hn := CelisoDuality.norm_native_e0
    rw [he, norm_zero] at hn
    norm_num at hn
  obtain ⟨_hsource, hpos, _henergy, _hresidual, hdiff⟩ :=
    finiteOrbit_nonzero_localEnergy_and_residual_transport σ hN ν hν P hP
  exact ⟨hpos, hdiff⟩

end
end SquareIce.CelisoDuality.AEChangingCellResidual.Client
