/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ContiguousCellProperInteriorCovariance
import SquareIce.Probability.RaySpinkaCenteredWholeInteriorCouplingClient

/-!
# Actual contiguous-cell client of the centred proper coupling

One origin-centred whole-interior coupling with the raw protected tolerance is
translated to the first observable's centre. Its tolerance is absorbed into
`cellProtectedRateConstant P α * (T/d)^α`. The complete whole-support event is
retained and the accepted contiguous hsep calculation is used unchanged.
-/

open scoped BigOperators InnerProductSpace ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.O3ContiguousCellCenteredCouplingClient

open SquareIce SquareIce.Environment Components InfiniteVolume TorusLimit
open SquareIce.TorusLimit.M7
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.O3ContiguousCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ContiguousCellMatrixMoment
open SquareIce.ComponentBandBridge.O3ContiguousCellProperInteriorCovariance
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect
open SquareIce.CellAveraging
open InfiniteVolume.NativeNormalizedCoarseFourth
open SquareIce.RaySpinka.WholeRegionCovariance
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.RaySpinka.WholeInteriorPower
open SquareIce.RaySpinka.CenteredWholeInteriorCoupling
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- A real sufficient condition for the exact natural-number contiguous hsep
when the exterior radius is `floor (rObs*d/T)`. -/
theorem contiguousCell_hsep_of_cellExteriorRadius
    {rObs R d Ncell : ℕ} {T : ℝ} (hT : 0 < T)
    (hbound : (R : ℝ) + (rObs : ℝ) * (d : ℝ) / T + 2 ≤
      ((d * Ncell : ℕ) : ℝ)) :
    R + cellExteriorRadius rObs d T + 2 ≤ d * Ncell := by
  have hx : 0 ≤ (rObs : ℝ) * (d : ℝ) / T := by positivity
  have hfloor : ((cellExteriorRadius rObs d T : ℕ) : ℝ) ≤
      (rObs : ℝ) * (d : ℝ) / T := by
    exact Nat.floor_le hx
  have hreal : (R : ℝ) + ((cellExteriorRadius rObs d T : ℕ) : ℝ) + 2 ≤
      ((d * Ncell : ℕ) : ℝ) := by
    calc
      (R : ℝ) + ((cellExteriorRadius rObs d T : ℕ) : ℝ) + 2 ≤
          (R : ℝ) + (rObs : ℝ) * (d : ℝ) / T + 2 := by linarith
      _ ≤ ((d * Ncell : ℕ) : ℝ) := hbound
  exact_mod_cast hreal

/-- The same spatial condition with the manuscript-compatible choice
`rObs = r+1` for an arrow observation box of radius `r`. -/
theorem contiguousCell_hsep_of_compatibleCellExteriorRadius
    {R d Ncell : ℕ} {T : ℝ} (hT : 0 < T)
    (hbound : (R : ℝ) + (protectedObservationRadius R : ℝ) * (d : ℝ) / T + 2 ≤
      ((d * Ncell : ℕ) : ℝ)) :
    R + compatibleCellExteriorRadius R d T + 2 ≤ d * Ncell := by
  exact contiguousCell_hsep_of_cellExteriorRadius hT hbound

/-- The actual normalized contiguous coarse-matrix client from one genuine
origin coupling. Both hsep and the whole-support hrate are supplied: hsep by
the stated spatial inequality, hrate by the translated proper coupling after
the proved ratio absorption. -/
theorem coherent_native_normalizedCellCoarse_contiguousGridAverage_sub_id_sq_of_origin_properInterior
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (hcellOdd : Odd Ncell) (σ : Phase) (θ : GridOffset (squareRect Ncell hNcell))
    (x₀ : Lattice) {N : ℕ} (hN : Odd N) (d rObs t : ℕ)
    {T P α : ℝ} (hP : 0 ≤ P) (hα : 0 ≤ α)
    (hT : 1 ≤ T) (hTN : T ≤ (N : ℝ))
    (hd : Real.sqrt ((N : ℝ) * T) ≤ (d : ℝ))
    (hd' : (d : ℝ) ≤ Real.sqrt ((N : ℝ) * T) + 1)
    (ν : ℝ) (hν : 1 ≤ ν) (tNorm : ℝ)
    (hts : tNorm ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
      hNcell ν (by linarith)))⁻¹)
    (hscale : (Ncut + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
      hNcell ν (by linarith))) ^ 2)
    (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (hcolorTrans : ∀ a : Lattice,
      MeasurePreserving (nativeColorTranslate (-a)) μ μ)
    (hrObs : 0 < rObs) (hrt : rObs ≤ t)
    (hratio : (rObs : ℝ) / (t : ℕ) ≤ (2 * T) / (d : ℝ))
    (hc₀ : Nonempty (ProperInteriorExteriorCoupling μ
      (outsideColorCube 0 (t - 1))
      (observationColorSupport 0
        (max (squareRect Ncell hNcell).m (squareRect Ncell hNcell).n +
          1 + 2 ^ Ncut + 1))
      (2 * (P * ((rObs : ℝ) / t) ^ α))))
    (hseparation : (max (squareRect Ncell hNcell).m
        (squareRect Ncell hNcell).n + 1 + 2 ^ Ncut + 1) + t + 2 ≤
      d * Ncell) :
    let hν0 : 0 < ν := by linarith
    let fairM := fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
        hNcell ν hν0
    let s := meanCellInverseFlux fairM
    ∃ Cb Cm Cf : ℝ, 0 < Cb ∧ 0 < Cm ∧ 0 < Cf ∧
      (∫ ω, ‖normalizedCellCoarse_contiguousGridAverage
        D (actualOddFiniteField D E hradius) Ncut σ (squareRect Ncell hNcell)
          θ (N := N) x₀ ν hν0 tNorm ω - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂D.π) ≤
        256 * (26 * (((18 + 128 * Cb * L ^ 2) * s ^ 2) +
            2 * (cellProtectedRateConstant P α) ^ (1 - 2 / (4 : ℝ)) *
              (Real.sqrt (648 + 32768 * Cf * L ^ 4) * s ^ 2)) *
            (T / (N : ℝ)) ^ (min 1 ((α * (1 - 2 / (4 : ℝ))) / 2)) +
          (meanCellDefect fairM / 2 +
            (Real.sqrt (Real.sqrt (648 + 32768 * Cm * L ^ 4)) * s) /
              (N : ℝ) ^ 2) ^ 2) := by
  have hNpos : 0 < N := hN.pos
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hNpos
  have hdpos : 0 < (d : ℝ) := by
    have hprod : 1 ≤ (N : ℝ) * T := one_le_mul_of_one_le_of_one_le hN₁ hT
    have hs : 1 ≤ Real.sqrt ((N : ℝ) * T) := by
      have h := Real.sqrt_le_sqrt hprod
      simpa using h
    linarith
  have hRext : 1 ≤ t := by
    have ht : 0 < t := lt_of_lt_of_le hrObs hrt
    exact ht
  have hCrate : 0 ≤ cellProtectedRateConstant P α := by
    unfold cellProtectedRateConstant
    positivity
  have hε := protected_tolerance_le_cell hP hα hrObs hrt
    (lt_of_lt_of_le zero_lt_one hT) hdpos hratio
  obtain ⟨c₀⟩ := hc₀
  let adjusted := ProperInteriorExteriorCoupling.withTolerance c₀ hε
  let c : ∀ a : Lattice, ProperInteriorExteriorCoupling μ
      (outsideColorCube a (t - 1))
      (observationColorSupport a
        (max (squareRect Ncell hNcell).m (squareRect Ncell hNcell).n +
          1 + 2 ^ Ncut + 1))
      (cellProtectedRateConstant P α * (T / (d : ℝ)) ^ α) :=
    centeredFamily μ t _ _ hcolorTrans adjusted
  exact coherent_native_normalizedCellCoarse_contiguousGridAverage_sub_id_sq_of_properInterior_whole
    D E hradius hcross S hreflect htrans hrev L hL Ncut hNcell hcellOdd σ θ x₀
    hN d hCrate hα hT hTN hd hd' ν hν tNorm hts hscale μ hμ t hRext c hseparation

end

end SquareIce.ComponentBandBridge.O3ContiguousCellCenteredCouplingClient
