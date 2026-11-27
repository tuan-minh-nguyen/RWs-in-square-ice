/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAugmentedSuccessorResponse
import SquareIce.InfiniteVolume.NativePhaseAugmentedBoundedBridgeClient

/-!
# Balanced-plane client of the augmented successor response

The positive-cutoff fields are the literal native cumulative normalized fields
on the supplied balanced-plane carrier. The fixed unit tilt is nonzero in both
its potential and flux components. This gives a nonzero current client of the
response interface without claiming a nonzero successor corrector increment.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.SuccessorResponse.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit SquareIce.TorusLimit.E1
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.SuccessorResponse
open SquareIce.InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response CellGrid.Rect

noncomputable section

local instance augSuccClientNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance augSuccClientNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance augSuccClientOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance augSuccClientJointProbability (P : BalancedPlaneLimit) (U : Rect) :
    IsProbabilityMeasure ((law P.model).prod (offsetLaw U)) := by
  infer_instance

/-- The first coordinate unit vector, with its `WithLp` wrapper explicit. -/
noncomputable def responseUnitVector : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (Pi.single 0 1)

/-- A unit-supported tilt in both the potential and current components. -/
noncomputable def responseUnitTilt : Datum2 :=
  FiniteCell.pair responseUnitVector responseUnitVector

@[simp] theorem responseUnitVector_apply_zero :
    responseUnitVector.ofLp 0 = 1 := by
  simp [responseUnitVector]

@[simp] theorem responseUnitTilt_fst_apply_zero :
    (WithLp.fst responseUnitTilt).ofLp 0 = 1 := by
  exact responseUnitVector_apply_zero

@[simp] theorem responseUnitTilt_snd_apply_zero :
    (WithLp.snd responseUnitTilt).ofLp 0 = 1 := by
  exact responseUnitVector_apply_zero

/-- The potential component of the tilt is nonzero. -/
theorem responseUnitTilt_fst_ne_zero : WithLp.fst responseUnitTilt ≠ 0 := by
  intro h
  have hz := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp 0) h
  simp at hz

/-- The current component of the tilt is nonzero. -/
theorem responseUnitTilt_snd_ne_zero : WithLp.snd responseUnitTilt ≠ 0 := by
  intro h
  have hz := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q.ofLp 0) h
  simp at hz

/- Real balanced-plane native response package at any successor cutoff is the
`cumulativeAugmentedSuccessor_response_package` with `P.model` and
`actualOddFiniteField P.model E hradius`. This client below fixes the positive
cutoffs one and two and the nonzero unit tilt. -/

/-- Positive-cutoff native successor budget at an arbitrary actual rectangle
and the fixed nonzero unit tilt. -/
theorem balancedPlane_cutoffOne_successor_response_le
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) :
    cellDirichletDifferenceIntegral U
      (fun a : Ω × GridOffset U =>
        augmentedCellFaceData (balancedPlaneNativeAugmentedField P E hradius 1) U a 0)
      (fun a => augmentedCellFaceData (balancedPlaneNativeAugmentedField P E hradius 2) U a 0)
      ((law P.model).prod (offsetLaw U)) ν hν responseUnitTilt ≤
      2 * (correctorGradientConstant ν (balancedPlaneNativeAugmentedField P E hradius 2).bound +
        correctorGradientConstant ν (balancedPlaneNativeAugmentedField P E hradius 1).bound) *
        ‖responseUnitTilt‖ ^ 2 := by
  exact cellDirichletDifferenceIntegral_augmented_le P.model _ _ U ν hν responseUnitTilt

/-- For every actual sample of the positive-cutoff native field, the local
flux of the unit tilt is nonzero because its fixed datum mean is nonzero. -/
theorem balancedPlane_nativeLocalFlux_unitTilt_ne_zero
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (a : Ω × GridOffset U) :
    localFlux U ν hν
      (augmentedCellFaceData (balancedPlaneNativeAugmentedField P E hradius 1) U a 0)
      responseUnitTilt ≠ 0 := by
  intro hzero
  have hmean := localFlux_mean U ν hν
    (augmentedCellFaceData (balancedPlaneNativeAugmentedField P E hradius 1) U a 0)
    responseUnitTilt
  rw [hzero] at hmean
  have hsnd : WithLp.snd responseUnitTilt = 0 := by
    simpa using hmean.symm
  exact responseUnitTilt_snd_ne_zero hsnd

/-- The exact integrated current response on the real positive-cutoff native
field is nonzero on the independent-offset product law. -/
theorem balancedPlane_nativeLocalFlux_mean_unitTilt_ne_zero
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) :
    (∫ a : Ω × GridOffset U, datumMean U (localFlux U ν hν
      (augmentedCellFaceData (balancedPlaneNativeAugmentedField P E hradius 1) U a 0)
      responseUnitTilt) ∂((law P.model).prod (offsetLaw U))) ≠ 0 := by
  rw [integral_augmentedLocalFlux_mean]
  exact responseUnitTilt_snd_ne_zero

/-- Nonzero compatible client: the first conjunct is the literal finite native
successor budget, and the second is the nonzero current response. -/
theorem balancedPlane_nonzero_nativeSuccessor_response_client
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (a : Ω × GridOffset U) :
    (cellDirichletDifferenceIntegral U
      (fun b : Ω × GridOffset U =>
        augmentedCellFaceData (balancedPlaneNativeAugmentedField P E hradius 1) U b 0)
      (fun b => augmentedCellFaceData (balancedPlaneNativeAugmentedField P E hradius 2) U b 0)
      ((law P.model).prod (offsetLaw U)) ν hν responseUnitTilt ≤
      2 * (correctorGradientConstant ν (balancedPlaneNativeAugmentedField P E hradius 2).bound +
        correctorGradientConstant ν (balancedPlaneNativeAugmentedField P E hradius 1).bound) *
        ‖responseUnitTilt‖ ^ 2) ∧
      localFlux U ν hν
        (augmentedCellFaceData (balancedPlaneNativeAugmentedField P E hradius 1) U a 0)
        responseUnitTilt ≠ 0 := by
  exact ⟨balancedPlane_cutoffOne_successor_response_le P E hradius U ν hν,
    balancedPlane_nativeLocalFlux_unitTilt_ne_zero P E hradius U ν hν a⟩

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.SuccessorResponse.Client
