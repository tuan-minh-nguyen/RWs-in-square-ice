/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativePhaseCumulativeN4Bridge
import SquareIce.InfiniteVolume.NativePhaseCumulativePathDictionaryClient

/-!
# Balanced-plane client of the phase-augmented native `L⁴` bridge

The complete root aggregate and the private L4 addition are both imported.
The client uses the actual `BalancedPlaneLimit.model`, the supplied crossing-arm
law and actual radius/circuit interface, and the canonical native phase
cumulative dictionary. It asserts neither a weighted N4 budget nor any of the
unproved whole-project targets.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit SquareIce.TorusLimit.E1
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- On the actual balanced plane, every finite path represents the native
phase-augmented `L⁴` residual, with the same conservative two-origin bound. -/
theorem balancedPlane_nativePhaseComplexTail4_path_and_bound
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 18 < E.beta)
    (N : ℕ) {x : Lattice} (p : ComponentFacePath 0 x) :
    (nativePhaseComplexTail4 P.model E hradius N x =ᵐ[law P.model] fun a =>
      nativePhaseResidual P.model N a.2 p a.1) ∧
    ‖nativePhaseComplexTail4 P.model E hradius N x‖ ≤
      2 * nativeShiftedTailBound4 E.beta N := by
  exact ⟨coeFn_nativePhaseComplexTail4 P.model E hradius hβ N p,
    norm_nativePhaseComplexTail4_le P.model E hradius hβ N x⟩

/-- The canonical native phase dictionary makes the negative-`x` omitted
increment a literal full-height-minus-cutoff `L⁴` observable. Its bound retains
both phase-anchor transports and all existing geometric inputs. -/
theorem balancedPlane_phaseOmittedNegX_L4_identity_and_bound
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 18 < E.beta)
    (N : ℕ) :
    (phaseOmittedNegXLp4 P.model E hradius hβ N
      (cumulativeNormalizedPhaseField P.model (actualOddFiniteField P.model E hradius) N)
      (balancedPlaneNativePhaseDictionary P E hradius N) =ᵐ[law P.model]
      phaseOmittedIncrement
        (cumulativeNormalizedPhaseField P.model (actualOddFiniteField P.model E hradius) N)
        (-step 0)) ∧
    ‖phaseOmittedNegXLp4 P.model E hradius hβ N
      (cumulativeNormalizedPhaseField P.model (actualOddFiniteField P.model E hradius) N)
      (balancedPlaneNativePhaseDictionary P E hradius N)‖ ≤
      2 * nativeShiftedTailBound4 E.beta N := by
  refine ⟨?_, ?_⟩
  · unfold phaseOmittedNegXLp4
    exact coeFn_phaseOmittedIncrementLp4 P.model E hradius hβ N _
      (balancedPlaneNativePhaseDictionary P E hradius N).negXPath
      (balancedPlaneNativePhaseDictionary P E hradius N).negX_gradient
  · rw [phaseOmittedNegXLp4_eq_native]
    exact norm_nativePhaseComplexTail4_le P.model E hradius hβ N (-step 0)

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.Client

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.Client

#check @twoPhaseLift4
#check @coeFn_twoPhaseLift4
#check @anchoredNativeTail4
#check @coeFn_anchoredNativeTail4
#check @nativePhaseComplexTail4
#check @coeFn_nativePhaseComplexTail4
#check @norm_Lp_four
#check @norm_twoPhaseLift4_pow_four
#check @norm_nativePhaseComplexTail4_pow_four
#check @norm_anchoredNativeTail4_le
#check @norm_nativePhaseComplexTail4_le
#check @phaseOmittedIncrementLp4
#check @coeFn_phaseOmittedIncrementLp4
#check @phaseOmittedIncrementLp4_eq_nativePhaseComplexTail4
#check @norm_phaseOmittedIncrementLp4_le
#check @phaseOmittedNegYLp4
#check @phaseOmittedNegXLp4
#check @phaseOmittedNegDiagonalLp4
#check @phaseOmittedNegYLp4_eq_native
#check @phaseOmittedNegXLp4_eq_native
#check @phaseOmittedNegDiagonalLp4_eq_native
#check @balancedPlane_nativePhaseComplexTail4_path_and_bound
#check @balancedPlane_phaseOmittedNegX_L4_identity_and_bound

#print axioms twoPhaseLift4
#print axioms coeFn_twoPhaseLift4
#print axioms anchoredNativeTail4
#print axioms coeFn_anchoredNativeTail4
#print axioms nativePhaseComplexTail4
#print axioms coeFn_nativePhaseComplexTail4
#print axioms norm_Lp_four
#print axioms norm_twoPhaseLift4_pow_four
#print axioms norm_nativePhaseComplexTail4_pow_four
#print axioms norm_anchoredNativeTail4_le
#print axioms norm_nativePhaseComplexTail4_le
#print axioms phaseOmittedIncrementLp4
#print axioms coeFn_phaseOmittedIncrementLp4
#print axioms phaseOmittedIncrementLp4_eq_nativePhaseComplexTail4
#print axioms norm_phaseOmittedIncrementLp4_le
#print axioms phaseOmittedNegYLp4
#print axioms phaseOmittedNegXLp4
#print axioms phaseOmittedNegDiagonalLp4
#print axioms phaseOmittedNegYLp4_eq_native
#print axioms phaseOmittedNegXLp4_eq_native
#print axioms phaseOmittedNegDiagonalLp4_eq_native
#print axioms balancedPlane_nativePhaseComplexTail4_path_and_bound
#print axioms balancedPlane_phaseOmittedNegX_L4_identity_and_bound
