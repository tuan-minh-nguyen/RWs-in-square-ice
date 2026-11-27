import SquareIce.InfiniteVolume.PhaseZeroScalarCoefficientBridge
import SquareIce.InfiniteVolume.NativePhaseCumulativePathDictionaryClient

/-!
# Balanced-plane client of the phase-zero scalar coefficient bridge

The augmented field and three-path dictionary are the actual native ones on
`BalancedPlaneLimit`. A separate fully covariant finite-range scalar cutoff
is not fabricated: its four phase-zero agreements are the only additional
interface. The conclusion concerns the literal scalar budgets, not response
convergence, `celiso`, `hU4`, QIP, or E1.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client

open SquareIce SquareIce.Environment CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit SquareIce.TorusLimit.E1
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge

noncomputable section

/-- On the actual balanced plane, any finite-range covariant scalar cutoff
agreeing with native phase zero at the four omitted faces has both coefficient
amplitudes bounded by twice the actual augmented amplitudes. -/
theorem balancedPlane_celmass2_coefficients_le_two_mul_phase
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 18 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField)
    (A : PhaseZeroScalarFaceAgreement P.model G
      (cumulativeNormalizedPhaseField P.model
        (actualOddFiniteField P.model E hradius) N))
    (Q : Datum2) :
    (celmass2N2xi P.model G Q ≤
      2 * phaseCelmass2N2xi P.model E hradius (by linarith : 10 < E.beta) N
        (cumulativeNormalizedPhaseField P.model
          (actualOddFiniteField P.model E hradius) N)
        (balancedPlaneNativePhaseDictionary P E hradius N) Q) ∧
    (celmass2N4 P.model G ≤
      2 * phaseCelmass2N4 P.model E hradius hβ N
        (cumulativeNormalizedPhaseField P.model
          (actualOddFiniteField P.model E hradius) N)
        (balancedPlaneNativePhaseDictionary P E hradius N)) := by
  exact ⟨celmass2N2xi_le_two_mul_phaseCelmass2N2xi
      P.model E hradius (by linarith : 10 < E.beta) N G _
      (balancedPlaneNativePhaseDictionary P E hradius N) A Q,
    celmass2N4_le_two_mul_phaseCelmass2N4
      P.model E hradius hβ N G _
      (balancedPlaneNativePhaseDictionary P E hradius N) A⟩

/-- Actual common-cutoff scalar budgets with numerical constants exposed.
The first is `640 * F`, four times the phase `160 * F` estimate. The second is
`36864 / ν * K²`, four times the phase `9216 / ν * K²` estimate. This is only
an omitted-stream coefficient client; it makes no physical-response claim. -/
theorem balancedPlane_legacy_hN2_hN4_explicit_constants
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 18 < E.beta)
    {ν r s d : ℝ} (G : FiniteRangeFaceField)
    (A : PhaseZeroScalarFaceAgreement P.model G
      (cumulativeNormalizedPhaseField P.model
        (actualOddFiniteField P.model E hradius)
        (leastNativeCommonDyadicCutoff hβ r s)))
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    (4 * (r * s * celmass2N2xi P.model G (FiniteCell.pair p (s • p))) ^ 2 ≤
      (640 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹)) ∧
    ((256 / ν) * (r * s * celmass2N4 P.model G) ^ 2 ≤
      ((36864 / ν) * (nativeFourthDyadicAmplitude E.beta) ^ 2) *
        (s * d + s⁻¹)) := by
  have h := legacy_hN2_hN4_of_leastNativeCommonDyadicCutoff
    P.model E hradius hβ G _
    (balancedPlaneNativePhaseDictionary P E hradius
      (leastNativeCommonDyadicCutoff hβ r s)) A p hp hν hr hs hd
  obtain ⟨h2, h4⟩ := h
  constructor
  · calc
      _ ≤ (4 * (160 * dyadicIncrementSecondFactor E.beta)) * (s * d + s⁻¹) := h2
      _ = (640 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹) := by ring
  · calc
      _ ≤ (4 * phaseNativeFourthBudgetConstant ν E.beta) * (s * d + s⁻¹) := h4
      _ = ((36864 / ν) * (nativeFourthDyadicAmplitude E.beta) ^ 2) *
          (s * d + s⁻¹) := by
        unfold phaseNativeFourthBudgetConstant
        ring

end

end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client

#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.balancedPlane_celmass2_coefficients_le_two_mul_phase
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client.balancedPlane_legacy_hN2_hN4_explicit_constants
