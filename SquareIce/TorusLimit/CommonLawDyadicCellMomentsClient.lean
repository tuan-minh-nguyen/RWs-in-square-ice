/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.CommonLawDyadicCellMoments

/-!
# Concrete common-model changing-cell current client

At cutoff one, on a two-by-two square with flux scale two and datum
`(e0, 2 • e0)`, every size and normalization side condition is checked.  The
client retains the original common dyadic exterior realization as well as the
new native physical-current estimate.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicCellMoments.Client

open SquareIce SquareIce.Environment Components InfiniteVolume
open ComponentBandBridge ComponentNormalized ComponentConditionalOrthogonality
open CoherentConsumer CumulativeFairResidual
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicCellMoments
open SquareIce.InfiniteVolume.CoherentNativeCellMoments
open SquareIce.InfiniteVolume.NativeO3PotentialMoments
open SquareIce.InfiniteVolume.NativeO3MaximumMoments
open SquareIce.TorusLimit SquareIce.EnvironmentCompact
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoDuality SquareIce.CelisoReflection
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose

noncomputable section

/-- A concrete nondegenerate native current client on the same full-plane
model and dyadic finiteness field as the exterior realization. -/
theorem oneCutoff_twoByTwo_current_client
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
    let hfinite := actualOddFiniteField E.model A R
    ∀ (X : ∀ n : ℕ, AEActualBandData.ActualExternalBoundaries
        (B := AEActualBandData.dyadicBand E.model hfinite n)),
      (∀ n : ℕ, AEActualBandData.DKKLMFullPlaneInterface (X n)) →
      ∀ (hcross : ActualSameScaleCrossingInterface E.model A)
        (P : ActualUniformPositiveCircuitInput E.model),
      CommonDyadicExteriorRealization E A hfinite hcross P X ∧
      ∃ C : ℝ, 0 < C ∧
        let Ucell := squareRect 2 (by norm_num : 0 < 2)
        let T := FiniteCell.pair SquareOrbit.e0 ((2 : ℝ) • SquareOrbit.e0)
        (∫ a, nativeCellCurrentSq Ucell (augmentedCellFaceData
          (cumulativeAugmentedFaceField E.model hfinite 1) Ucell a 0) T 2
          ∂(law E.model).prod (offsetLaw Ucell)) ≤
            C * (Ucell.m : ℝ) ^ 2 * (2 : ℝ) ^ 14 := by
  dsimp only
  intro X hX hcross P
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  let hfinite := actualOddFiniteField E.model A R
  let htwo : 0 < 2 := by norm_num
  let Ucell := squareRect 2 htwo
  let T := FiniteCell.pair SquareOrbit.e0 ((2 : ℝ) • SquareOrbit.e0)
  obtain ⟨hcommon, C, hC, hstat⟩ :=
    commonLimit_nativeRealization_commonDyadicCellMoments
      H U A hK X hX hcross P 1 (by norm_num)
  have hsquare : Ucell.m = Ucell.n := rfl
  have hcard : (Fintype.card (Face Ucell) : ℝ) ≤ (4 : ℝ) ^ (1 : ℕ) := by
    change ((Fintype.card (Fin 2 × Fin 2) : ℕ) : ℝ) ≤ (4 : ℝ) ^ (1 : ℕ)
    norm_num
  have hp : ‖WithLp.fst T‖ ≤ 2 := by
    change ‖(SquareOrbit.e0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 2
    rw [CelisoDuality.norm_native_e0]
    norm_num
  have hq : ‖WithLp.snd T‖ ≤ 2 * (2 : ℝ) := by
    change ‖(2 : ℝ) • (SquareOrbit.e0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 * 2
    rw [norm_smul, CelisoDuality.norm_native_e0]
    norm_num
  have h := hstat 1 Ucell T 2 hsquare hcard (by norm_num) (by norm_num) hp hq
  refine ⟨hcommon, C, hC, ?_⟩
  simpa only [Ucell, T, squareRect] using h

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicCellMoments.Client
