/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.CommonLimitChangingCellStatistics

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option autoImplicit false

/-!
# Concrete common-limit changing-cell client

The zero-cutoff, two-by-two square at unit mass and unit potential direction
`e0` is a genuine nondegenerate client of the common changing-cell statistics.
With `L = 1`, its cutoff-envelope inequality is exactly `1 ≤ s²`, hence follows
from the fair-cell bound `1 ≤ s`.  No defect-smallness, empty-band,
constant-stream or finite-orbit premise is introduced.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLimitChangingCellStatistics.Client

open SquareIce SquareIce.Environment Components InfiniteVolume
open ComponentBandBridge ComponentNormalized ComponentConditionalOrthogonality
open CoherentConsumer CumulativeFairResidual
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLimitChangingCellStatistics
open SquareIce.TorusLimit SquareIce.EnvironmentCompact
open SquareIce.OrderedRectangleCrossings
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge
open InfiniteVolume.NativeO3QmomFourth
open InfiniteVolume.NativeO3EdgeExtension
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.PhaseAugmented
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoDuality SquareIce.CelisoReflection
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose

noncomputable section

/-- At cutoff zero, on a two-by-two square, at unit mass and at the literal
unit potential `e0`, fair `celiso` and all four stationary weighted
primal/residual fourth moments hold simultaneously on the common model. -/
theorem zeroCutoff_twoByTwo_unitMass_e0_client
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      A.Z ω x t d = actualOrderedCrossingZ ω x t d)
    (hpaths : ∀ (ω : Environment) (x : Lattice) (t : ℝ), 32 ≤ t →
      ∃ (d : Fin 4) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
        HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d sign
          (sourceSameScaleCount (normalizedHeight ω) x t)) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
    ∃ C : ℝ, 0 < C ∧
      let G := cumulativeAugmentedFaceField E.model
        (actualOddFiniteField E.model A R) 0
      let M := fairPhaseMeanCellMatrix E.model G (by norm_num : 0 < 2) 1 one_pos
      let s := RawCumulativeMeanCellCorrection.meanCellInverseFlux M
      let d := RawCumulativeMeanCellCorrection.meanCellDefect M
      let Ucell := squareRect 2 (by norm_num : 0 < 2)
      let P := FiniteCell.pair SquareOrbit.e0 (s • SquareOrbit.e0)
      (0 ≤ d ∧ 0 < RawCumulativeMeanCellCorrection.meanCellQQ00 M ∧ 1 ≤ s ∧
        M = CelisoDuality.AESaturatedSameField.fixedBandCelisoDiagonal s d) ∧
      (((∫ a, augmentedLocalEdgeValue G Ucell
          (fun g => nativePrimalField Ucell g P) 0 a (0 : Lattice) ^ 4
          ∂(law E.model).prod (offsetLaw Ucell)) +
        (∫ a, augmentedLocalEdgeValue G Ucell
          (fun g => nativePrimalField Ucell g P) 1 a (0 : Lattice) ^ 4
          ∂(law E.model).prod (offsetLaw Ucell))) +
       ((∫ a, augmentedLocalEdgeValue G Ucell
          (fun g => nativeResidualField Ucell g P) 0 a (0 : Lattice) ^ 4
          ∂(law E.model).prod (offsetLaw Ucell)) +
        (∫ a, augmentedLocalEdgeValue G Ucell
          (fun g => nativeResidualField Ucell g P) 1 a (0 : Lattice) ^ 4
          ∂(law E.model).prod (offsetLaw Ucell)))) ≤
        C * ((2 : ℕ) : ℝ) ^ 2 * s ^ 8 := by
  dsimp only
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  let hfinite := actualOddFiniteField E.model A R
  let G := cumulativeAugmentedFaceField E.model hfinite 0
  let htwo : 0 < 2 := by norm_num
  let M := fairPhaseMeanCellMatrix E.model G htwo 1 one_pos
  let s := RawCumulativeMeanCellCorrection.meanCellInverseFlux M
  let d := RawCumulativeMeanCellCorrection.meanCellDefect M
  let Ucell := squareRect 2 htwo
  let P := FiniteCell.pair SquareOrbit.e0 (s • SquareOrbit.e0)
  obtain ⟨C, hC, hstats⟩ := commonLimit_fairAligned_changingCell_statistics
    H U A hK hZ hpaths 1 (by norm_num)
  obtain ⟨_hd, _hqq, hνs, _hM⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    E.model hfinite E.measurePreserving_reflect E.measurePreserving_transpose
      E.measurePreserving_reverse 0 htwo 1 one_pos
  have hs : 1 ≤ s := hνs
  have hsquare : 1 ≤ s ^ 2 := by nlinarith
  have hscale : ((0 : ℕ) : ℝ) + 1 ≤ 1 * s ^ 2 := by simpa using hsquare
  have hp : ‖(SquareOrbit.e0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [CelisoDuality.norm_native_e0]
    norm_num
  have h := hstats 0 htwo 1 one_pos (le_refl 1) SquareOrbit.e0 hp (0 : Lattice) hscale
  refine ⟨C, hC, ?_⟩
  simpa only [E, R, hfinite, G, M, s, d, Ucell, P, htwo, squareRect] using h

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLimitChangingCellStatistics.Client
