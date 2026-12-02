/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.CommonLawDyadicCellMoments
import SquareIce.TorusLimit.MeasurablePlanarExteriorSelection

/-!
# Coherent cell moments with selected planar exterior interfaces

This is a compatibility consumer of the accepted current-moment theorem and
the new measurable selector. It preserves the old exterior/statistical inputs
and bound verbatim; it does not discharge those inputs or claim new statistics.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.CellMomentsClient

open SquareIce SquareIce.Environment SquareIce.ComponentBandBridge
open SquareIce.EnvironmentCompact SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open CoherentConsumer CumulativeFairResidual
open SquareIce.InfiniteVolume.CoherentNativeCellMoments
open SquareIce.InfiniteVolume.NativeO3PotentialMoments
open SquareIce.InfiniteVolume.NativeO3MaximumMoments
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicCellMoments
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization
open SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- The accepted changing-cell current moment and its entire original common
realization are retained next to the selected planar exterior interfaces on
one AE event. No hypothesis is discharged by this compatibility wrapper. -/
theorem commonDyadicCellMoments_measurablePlanarExteriorSelection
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
      (∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Ucell : Rect) (T : Datum2) (s : ℝ),
        Ucell.m = Ucell.n → (Fintype.card (Face Ucell) : ℝ) ≤ 4 ^ N →
        1 ≤ s → (N + 1 : ℝ) ≤ L * s ^ 2 →
        ‖WithLp.fst T‖ ≤ 2 → ‖WithLp.snd T‖ ≤ 2 * s →
        (∫ a, nativeCellCurrentSq Ucell (augmentedCellFaceData
          (cumulativeAugmentedFaceField E.model hfinite N) Ucell a 0) T s
          ∂(law E.model).prod (offsetLaw Ucell)) ≤
            C * (Ucell.m : ℝ) ^ 2 * s ^ 14) ∧
      (∀ᵐ ω ∂E.model.π, CommonDyadicExteriorEvent E hfinite X ω ∧
        ∀ i : OddFaceIndex, ∃ hC : FiniteComponentAt i.1 ω,
          let ωf : FiniteComponentEnvironment i.1 := ⟨ω, hC⟩
          let C := BoundedOddComponent.ofSeed i.1 i.2 hC
          let S := selectedPlanarExteriorInterfaceSeed i.1 i.2 ωf
          Pick.toReal S.w ∈ (filledPlanarRegion
            (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
              (Pick.toReal C.representative)))ᶜ ∧
          (S.u, S.z) ∈ planarExternalBoundaryEdges (normalizedHeight ω)
            (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
              (Pick.toReal C.representative)) ∧
          (dualBoundaryGraph C.1).Adj S.u S.z ∧
          C.potential S.u = 0 ∧ C.potential S.z = 0 ∧
          S.v ∈ C.1 ∧ C.potential S.v = evenSpin (normalizedHeight ω) S.u ∧
          C.potential S.v ≠ 0) := by
  dsimp only
  intro X hX hcross P L hL
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  let hfinite := actualOddFiniteField E.model A R
  obtain ⟨hcommon, C, hC, hcurrent⟩ :=
    commonLimit_nativeRealization_commonDyadicCellMoments
      H U A hK X hX hcross P L hL
  exact ⟨hcommon, ⟨C, hC, hcurrent⟩,
    commonDyadicExterior_ae_all_selectedPlanarExteriorInterface
      E A hfinite hcross P X hcommon⟩

end

end SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection.CellMomentsClient
