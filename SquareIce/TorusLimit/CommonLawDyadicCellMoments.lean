/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.CommonLawDyadicExterior
import SquareIce.InfiniteVolume.CoherentNativeCellMoments

/-!
# Common dyadic exterior and coherent native cell moments

This module adds the exact finite-cell physical-current second moment to the
common full-plane dyadic exterior realization.  The same rectangular limit,
radius interface, finiteness field, crossing interface and corrected coherent
sign law are used in both conjuncts.  No new model or sign-law premise is
introduced.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicCellMoments

open SquareIce SquareIce.Environment Components InfiniteVolume
open ComponentBandBridge ComponentNormalized ComponentConditionalOrthogonality
open CoherentConsumer CumulativeFairResidual
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior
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

noncomputable section

/-- The common intended-model dyadic exterior realization together with the
uniform second moment of the literal native physical current on changing
square cells.  The cutoff, cell-size and scale conditions are unchanged. -/
theorem commonLimit_nativeRealization_commonDyadicCellMoments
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
        (P : ActualUniformPositiveCircuitInput E.model)
        (L : ℝ), 0 ≤ L →
      CommonDyadicExteriorRealization E A hfinite hcross P X ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Ucell : Rect) (T : Datum2) (s : ℝ),
        Ucell.m = Ucell.n → (Fintype.card (Face Ucell) : ℝ) ≤ 4 ^ N →
        1 ≤ s → (N + 1 : ℝ) ≤ L * s ^ 2 →
        ‖WithLp.fst T‖ ≤ 2 → ‖WithLp.snd T‖ ≤ 2 * s →
        (∫ a, nativeCellCurrentSq Ucell (augmentedCellFaceData
          (cumulativeAugmentedFaceField E.model hfinite N) Ucell a 0) T s
          ∂(law E.model).prod (offsetLaw Ucell)) ≤
            C * (Ucell.m : ℝ) ^ 2 * s ^ 14 := by
  dsimp only
  intro X hX hcross P L hL
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  let hfinite := actualOddFiniteField E.model A R
  have hcommon : CommonDyadicExteriorRealization E A hfinite hcross P X :=
    commonLimit_nativeRealization_commonDyadicExterior H U A hK X hX hcross P
  refine ⟨hcommon, ?_⟩
  exact exists_coherentNativeCellCurrentSq_bound
    E.model A R hcross hcommon.coherentE3 L hL

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicCellMoments
