/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAugmentedBoundedCellResponse
import SquareIce.InfiniteVolume.NativePhaseAugmentedBoundedBridgeClient

/-!
# Balanced-plane client of bounded augmented cell response

The statistical input is the actual balanced-plane model and its supplied
crossing/radius interface.  The native cutoff is one, the grid offset is the
independent uniform offset, and the checkerboard coordinate is retained.  A
separate alternating covariant field gives a strictly nonzero moment on the
same law; it is not identified with the native cumulative field.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit SquareIce.TorusLimit.E1
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.Client
open SquareIce.InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect
open SquareIce.CelisoReflection.GridTranspose

noncomputable section

local instance clientCellNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance clientCellNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance clientCellOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance clientCellJointProbability (P : BalancedPlaneLimit) (U : Rect) :
    IsProbabilityMeasure ((law P.model).prod (offsetLaw U)) := by
  infer_instance

/-- Real balanced-plane native-cutoff-cell fourth-moment budget.  The field is
exactly the canonical finite dyadic sum at cutoff `N`; no `celiso`, N2, N4,
defect, or physical-response assertion is hidden in the conclusion. -/
theorem balancedPlane_nativeCellGradient_four_le
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 1 ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    (∫ a : Ω × GridOffset U,
      ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData (balancedPlaneNativeAugmentedField P E hradius N)
          U a 0) (FiniteCell.pair p (s • p)))‖ ^ 4
      ∂((law P.model).prod (offsetLaw U))) ≤
      4 * (correctorGradientConstant ν
        (balancedPlaneNativeAugmentedField P E hradius N).bound) ^ 2 * s ^ 4 := by
  exact integral_augmentedDirichletGradient_four_le P.model
    (balancedPlaneNativeAugmentedField P E hradius N) U ν hν hs p hp

/-- Positive-cutoff, positive-cell client.  Its left side is the literal native
cutoff-one field on a cell of arbitrary positive square size. -/
theorem balancedPlane_cutoffOne_nativeCellGradient_four_le
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E)
    {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    {s : ℝ} (hs : 1 ≤ s) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    (∫ a : Ω × GridOffset (squareRect Ncell hNcell),
      ‖Rect.dirichletGradient (squareRect Ncell hNcell)
        (localPotential (squareRect Ncell hNcell) ν hν
          (augmentedCellFaceData (balancedPlaneNativeAugmentedField P E hradius 1)
            (squareRect Ncell hNcell) a 0) (FiniteCell.pair p (s • p)))‖ ^ 4
      ∂((law P.model).prod (offsetLaw (squareRect Ncell hNcell)))) ≤
      4 * (correctorGradientConstant ν
        (balancedPlaneNativeAugmentedField P E hradius 1).bound) ^ 2 * s ^ 4 := by
  exact balancedPlane_nativeCellGradient_four_le P E hradius 1
    (squareRect Ncell hNcell) ν hν hs p hp

/-- The fixed-datum stream/flux convention on the actual native cutoff-one
field: the mean flux is exactly the second component of the supplied datum. -/
theorem balancedPlane_cutoffOne_localFlux_mean
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    ∫ a, datumMean U (localFlux U ν hν
      (augmentedCellFaceData (balancedPlaneNativeAugmentedField P E hradius 1)
        U a 0) Q) ∂((law P.model).prod (offsetLaw U)) = WithLp.snd Q := by
  exact integral_augmentedLocalFlux_mean
    (balancedPlaneNativeAugmentedField P E hradius 1) ν hν Q

/-- A real-valued sign on the two-element checkerboard phase. -/
def checkerboardSign (σ : Phase) : ℝ := if σ = 0 then 1 else -1

/-- A nonzero covariant witness whose value alternates with environment phase
and lattice parity.  It is used only as a witness, never as a native surrogate. -/
def alternatingAugmentedField : AugmentedBoundedCovariantFaceField where
  toFun a x := checkerboardSign (a.2 + phaseIncrement x)
  measurable_toFun x := by
    exact (measurable_of_finite checkerboardSign).comp
      ((measurable_of_finite (fun σ : Phase => σ + phaseIncrement x)).comp measurable_snd)
  bound := 1
  norm_le a x := by
    rcases phase_eq_zero_or_one (a.2 + phaseIncrement x) with h | h <;>
      simp [checkerboardSign, h]
  covariant z a x := by
    apply congrArg checkerboardSign
    change (phaseIncrement z + a.2) + phaseIncrement x =
      a.2 + phaseIncrement (x + z)
    rw [phaseIncrement_add]
    abel

/-- The alternating witness is nonzero in each phase-labelled evaluation. -/
theorem alternatingAugmentedField_sq (a : Ω) (x : Lattice) :
    (alternatingAugmentedField.toFun a x) ^ 2 = 1 := by
  rcases phase_eq_zero_or_one (a.2 + phaseIncrement x) with h | h <;>
    simp [alternatingAugmentedField, checkerboardSign, h]

/-- In particular, the witness is literally nonzero, not merely of nonzero norm
up to an unspecified constant. -/
theorem alternatingAugmentedField_zero_phase_zero (ω : Environment) :
    alternatingAugmentedField.toFun (ω, 0) 0 = 1 := by
  simp [alternatingAugmentedField, checkerboardSign]

/-- Nonzero plane-law cell second moment for the alternating covariant witness.
The independent uniform offset is averaged, not replaced by a fixed test cell. -/
theorem integral_alternatingAugmentedCell_sq
    (P : BalancedPlaneLimit)
    (U : Rect) (f : Rect.Face U) :
    (∫ a : Ω × GridOffset U,
      (augmentedCellFaceData alternatingAugmentedField U a 0 f) ^ 2
      ∂((law P.model).prod (offsetLaw U))) = 1 := by
  have heq : (fun a : Ω × GridOffset U =>
      (augmentedCellFaceData alternatingAugmentedField U a 0 f) ^ 2) =
      (fun _ => (1 : ℝ)) := by
    funext a
    exact alternatingAugmentedField_sq a.1 _
  rw [heq]
  simp

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.Client

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.Client

#check @clientCellNeZeroM
#check @clientCellNeZeroN
#check @clientCellOffsetProbability
#check @clientCellJointProbability
#check @balancedPlane_nativeCellGradient_four_le
#check @balancedPlane_cutoffOne_nativeCellGradient_four_le
#check @balancedPlane_cutoffOne_localFlux_mean
#check @checkerboardSign
#check @alternatingAugmentedField
#check @alternatingAugmentedField_sq
#check @alternatingAugmentedField_zero_phase_zero
#check @integral_alternatingAugmentedCell_sq

#print axioms clientCellNeZeroM
#print axioms clientCellNeZeroN
#print axioms clientCellOffsetProbability
#print axioms clientCellJointProbability
#print axioms balancedPlane_nativeCellGradient_four_le
#print axioms balancedPlane_cutoffOne_nativeCellGradient_four_le
#print axioms balancedPlane_cutoffOne_localFlux_mean
#print axioms checkerboardSign
#print axioms alternatingAugmentedField
#print axioms alternatingAugmentedField_sq
#print axioms alternatingAugmentedField_zero_phase_zero
#print axioms integral_alternatingAugmentedCell_sq
