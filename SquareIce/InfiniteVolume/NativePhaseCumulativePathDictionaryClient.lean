import SquareIce.InfiniteVolume.NativeUnphasedPromotionObstruction
import SquareIce.InfiniteVolume.NativePhaseCumulativePathDictionary
import SquareIce.TorusLimit.BalancedPlaneE1

/-!
# Full-plane clients of the native phase cutoff and scalar obstruction

The model is the existing full diagonal balanced-square-ice limit.  The only
geometric input is the already required actual radius/circuit interface, which
supplies `actualOddFiniteField`.  No finite test orbit, stationary surrogate,
E3 sign law, N2 budget, or QIP statement is introduced.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit SquareIce.TorusLimit.E1
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- The actual full-plane native finite dyadic phase dictionary supplied by the
radius/circuit interface. -/
noncomputable def balancedPlaneNativePhaseDictionary
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (N : ℕ) :
    PhaseCumulativeCutoffDictionary P.model
      (cumulativeNormalizedPhaseField P.model (actualOddFiniteField P.model E hradius) N) N :=
  nativePhaseCumulativeCutoffDictionary P.model (actualOddFiniteField P.model E hradius) N

/-- Real-client phase-one negative-`x` identity.  Its right-hand side retains
`translate phaseOneAnchor` and the path from `(-1,0)` to `(-2,0)`; it is not
replaced by the unshifted `nativeNegXPath` sum. -/
theorem balancedPlaneNativePhaseDictionary_negX_phaseOne
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (N : ℕ) :
    ∀ᵐ ω ∂P.model.π,
      (cumulativeNormalizedPhaseField P.model
        (actualOddFiniteField P.model E hradius) N).toFun 1 ω (-step 0) -
      (cumulativeNormalizedPhaseField P.model
        (actualOddFiniteField P.model E hradius) N).toFun 1 ω 0 =
        cumulativePhasePathSum P.model N 1 ω nativeNegXPath :=
  (balancedPlaneNativePhaseDictionary P E hradius N).negX_gradient 1

/-- On the same actual full-plane model, phase zero gives back the literal
original cumulative path field along every finite path. -/
theorem balancedPlaneNative_zeroPhase_pathIdentity
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (N : ℕ)
    {u v : Lattice} (p : ComponentFacePath u v) :
    ∀ᵐ ω ∂P.model.π,
      (cumulativeNormalizedPhaseField P.model
        (actualOddFiniteField P.model E hradius) N).toFun 0 ω v -
      (cumulativeNormalizedPhaseField P.model
        (actualOddFiniteField P.model E hradius) N).toFun 0 ω u =
        cumulativeNormalizedPathSum N ω p :=
  cumulativePhaseValue_zero_sub_eq_unphasedPathSum
    P.model (actualOddFiniteField P.model E hradius) N p

/-- All four scalar promotion agreements hold pointwise on phase zero of the
actual full-plane native field. -/
theorem balancedPlaneNative_zeroPhase_fourFaceAgreement
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (N : ℕ) (ω : Environment) :
    (cumulativeNormalizedPhaseField P.model
      (actualOddFiniteField P.model E hradius) N).toFun 0 ω 0 =
      (cumulativeUnphasedFaceField P.model
        (actualOddFiniteField P.model E hradius) N).toFun ω 0 ∧
    (cumulativeNormalizedPhaseField P.model
      (actualOddFiniteField P.model E hradius) N).toFun 0 ω (-step 1) =
      (cumulativeUnphasedFaceField P.model
        (actualOddFiniteField P.model E hradius) N).toFun ω (-step 1) ∧
    (cumulativeNormalizedPhaseField P.model
      (actualOddFiniteField P.model E hradius) N).toFun 0 ω (-step 0) =
      (cumulativeUnphasedFaceField P.model
        (actualOddFiniteField P.model E hradius) N).toFun ω (-step 0) ∧
    (cumulativeNormalizedPhaseField P.model
      (actualOddFiniteField P.model E hradius) N).toFun 0 ω (-(step 0 + step 1)) =
      (cumulativeUnphasedFaceField P.model
        (actualOddFiniteField P.model E hradius) N).toFun ω (-(step 0 + step 1)) :=
  native_zeroPhase_fourFace_agreement P.model
    (actualOddFiniteField P.model E hradius) N ω

/-- If the old scalar promotion is completed on the actual full-plane model,
then the original unphased field itself must already be fully covariant.  This
is a checkable lower bound on the work left by `promote`, not an N2 or QIP
assumption. -/
theorem balancedPlane_native_promotion_requires_covariant
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (N : ℕ)
    (G : BoundedCovariantFaceField)
    (hY : ∀ᵐ ω ∂P.model.π, G.toFun ω (-step 1) =
      (cumulativeUnphasedFaceField P.model
        (actualOddFiniteField P.model E hradius) N).toFun ω (-step 1))
    (hX : ∀ᵐ ω ∂P.model.π, G.toFun ω (-step 0) =
      (cumulativeUnphasedFaceField P.model
        (actualOddFiniteField P.model E hradius) N).toFun ω (-step 0))
    (hD : ∀ᵐ ω ∂P.model.π, G.toFun ω (-(step 0 + step 1)) =
      (cumulativeUnphasedFaceField P.model
        (actualOddFiniteField P.model E hradius) N).toFun ω (-(step 0 + step 1)))
    (h0 : ∀ᵐ ω ∂P.model.π, G.toFun ω 0 =
      (cumulativeUnphasedFaceField P.model
        (actualOddFiniteField P.model E hradius) N).toFun ω 0)
    (z x : Lattice) :
    ∀ᵐ ω ∂P.model.π,
      (cumulativeUnphasedFaceField P.model
        (actualOddFiniteField P.model E hradius) N).toFun (translate z ω) x =
      (cumulativeUnphasedFaceField P.model
        (actualOddFiniteField P.model E hradius) N).toFun ω (x + z) := by
  exact EvenCumulativeCutoffDictionary.promote_requires_covariant
    (nativeEvenCumulativeCutoffDictionary P.model
      (actualOddFiniteField P.model E hradius) N) G hY hX hD h0 z x

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client
