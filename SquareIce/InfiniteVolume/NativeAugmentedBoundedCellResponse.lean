/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAugmentedBoundedCellTrial
import SquareIce.InfiniteVolume.CellHeightContinuity

set_option maxHeartbeats 800000

/-!
# Actual local response on the bounded augmented carrier

The finite-dimensional normal equation makes the local minimizer and gradient
measurable in the literal augmented cell data.  Constant-competitor bounds then
integrate over the independent uniform offset and the product checkerboard law.
No finite-range representative or `celiso` identity is introduced.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set
open SquareIce Components CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.Analysis.GridComplexCellContinuation
open SquareIce.Analysis.GridRealCellIdentification

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial

open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.Probability
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response CellGrid.Rect
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeTiledTrialU4

noncomputable section

local instance augCellEdgeMeasurableSpace (U : Rect) :
    MeasurableSpace (Rect.EdgeField U) := borel _
local instance augCellEdgeBorelSpace (U : Rect) : BorelSpace (Rect.EdgeField U) := ⟨rfl⟩
local instance augCellPairMeasurableSpace (U : Rect) :
    MeasurableSpace (PairSpace (Rect.EdgeField U)) := borel _
local instance augCellPairBorelSpace (U : Rect) :
    BorelSpace (PairSpace (Rect.EdgeField U)) := ⟨rfl⟩
local instance augCellNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance augCellNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance augCellOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance augCellJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- The actual zero-boundary primal minimizer is jointly measurable in the
bounded augmented cell data. -/
theorem measurable_augmentedLocalPrimalMinimizer
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    Measurable (fun a : Ω × GridOffset U =>
      localPrimalMinimizer U ν hν (augmentedCellFaceData G U a 0) P) := by
  exact (continuous_localPrimalMinimizer_streamOperator U ν hν P).measurable.comp
    (measurable_augmentedCellFaceData_joint G U 0)

/-- The minimizing potential component is jointly measurable. -/
theorem measurable_augmentedLocalGradient
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    Measurable (fun a : Ω × GridOffset U =>
      localGradient U ν hν (augmentedCellFaceData G U a 0) P) := by
  exact (continuous_localGradient_streamOperator U ν hν P).measurable.comp
    (measurable_augmentedCellFaceData_joint G U 0)

/-- The minimizing flux is jointly measurable with the same fixed datum. -/
theorem measurable_augmentedLocalFlux
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    Measurable (fun a : Ω × GridOffset U =>
      localFlux U ν hν (augmentedCellFaceData G U a 0) P) := by
  have hm := measurable_augmentedLocalPrimalMinimizer G U ν hν P
  exact (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable.comp hm

/-- The zero-boundary gradient is measurable through its exact identification
with the minimizing potential component minus the fixed constant datum. -/
theorem measurable_augmentedDirichletGradient
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    Measurable (fun a : Ω × GridOffset U => Rect.dirichletGradient U
      (localPotential U ν hν (augmentedCellFaceData G U a 0) P)) := by
  have heq : (fun a : Ω × GridOffset U => Rect.dirichletGradient U
      (localPotential U ν hν (augmentedCellFaceData G U a 0) P)) =
      (fun a => localGradient U ν hν (augmentedCellFaceData G U a 0) P -
        datumConstant U (WithLp.fst P)) := by
    funext a
    rw [dirichletGradient_localPotential_eq_celmassG]
    rfl
  rw [heq]
  exact (measurable_augmentedLocalGradient G U ν hν P).sub measurable_const

/-- The exact fixed-datum flux mean is an integrable constant observable on
every probability law; no stationarity or replacement law is used. -/
theorem integral_augmentedLocalFlux_mean {μ : Measure (Ω × GridOffset U)}
    [IsProbabilityMeasure μ] (G : AugmentedBoundedCovariantFaceField)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∫ a, datumMean U (localFlux U ν hν (augmentedCellFaceData G U a 0) P) ∂μ =
      WithLp.snd P := by
  have heq : (fun a : Ω × GridOffset U =>
      datumMean U (localFlux U ν hν (augmentedCellFaceData G U a 0) P)) =
      (fun _ => WithLp.snd P) := by
    funext a
    exact localFlux_mean U ν hν _ P
  rw [heq]
  simp

/-- Fourth-power constant-competitor estimate at every actual augmented sample. -/
theorem augmentedDirichletGradient_four_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 1 ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (a : Ω × GridOffset U) :
    ‖Rect.dirichletGradient U (localPotential U ν hν
      (augmentedCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 4 ≤
      4 * (correctorGradientConstant ν G.bound) ^ 2 * s ^ 4 := by
  rw [dirichletGradient_localPotential_eq_celmassG]
  exact celmassG_norm_four_le_four_const_sq_s_four U _
    (abs_augmentedCellFaceData_le G U a 0) ν hν hs p hp

/-- The literal fourth cell-gradient observable is integrable on the actual
augmented product law. -/
theorem integrable_augmentedDirichletGradient_four (D : StationaryModel)
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 1 ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    Integrable (fun a : Ω × GridOffset U =>
      ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 4)
      ((law D).prod (offsetLaw U)) := by
  have hm : Measurable (fun a : Ω × GridOffset U =>
      ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 4) :=
    (continuous_norm.pow 4).measurable.comp
      (measurable_augmentedDirichletGradient G U ν hν (FiniteCell.pair p (s • p)))
  apply Integrable.of_bound hm.aestronglyMeasurable
    (4 * (correctorGradientConstant ν G.bound) ^ 2 * s ^ 4)
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact augmentedDirichletGradient_four_le G U ν hν hs p hp a

/-- Integrated fourth-gradient budget on the literal augmented carrier. -/
theorem integral_augmentedDirichletGradient_four_le (D : StationaryModel)
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 1 ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    (∫ a : Ω × GridOffset U,
      ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 4
      ∂((law D).prod (offsetLaw U))) ≤
      4 * (correctorGradientConstant ν G.bound) ^ 2 * s ^ 4 := by
  calc
    _ ≤ ∫ _a : Ω × GridOffset U,
        4 * (correctorGradientConstant ν G.bound) ^ 2 * s ^ 4
        ∂((law D).prod (offsetLaw U)) := by
      apply integral_mono (integrable_augmentedDirichletGradient_four D G U ν hν hs p hp)
        (integrable_const _)
      exact augmentedDirichletGradient_four_le G U ν hν hs p hp
    _ = _ := by simp

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial

open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial

#check @continuous_localPrimalMinimizer_streamOperator
#check @continuous_localGradient_streamOperator
#check @augCellEdgeMeasurableSpace
#check @augCellEdgeBorelSpace
#check @augCellPairMeasurableSpace
#check @augCellPairBorelSpace
#check @augCellNeZeroM
#check @augCellNeZeroN
#check @augCellOffsetProbability
#check @augCellJointProbability
#check @measurable_augmentedLocalPrimalMinimizer
#check @measurable_augmentedLocalGradient
#check @measurable_augmentedLocalFlux
#check @measurable_augmentedDirichletGradient
#check @integral_augmentedLocalFlux_mean
#check @augmentedDirichletGradient_four_le
#check @integrable_augmentedDirichletGradient_four
#check @integral_augmentedDirichletGradient_four_le

#print axioms continuous_localPrimalMinimizer_streamOperator
#print axioms continuous_localGradient_streamOperator
#print axioms augCellEdgeMeasurableSpace
#print axioms augCellEdgeBorelSpace
#print axioms augCellPairMeasurableSpace
#print axioms augCellPairBorelSpace
#print axioms augCellNeZeroM
#print axioms augCellNeZeroN
#print axioms augCellOffsetProbability
#print axioms augCellJointProbability
#print axioms measurable_augmentedLocalPrimalMinimizer
#print axioms measurable_augmentedLocalGradient
#print axioms measurable_augmentedLocalFlux
#print axioms measurable_augmentedDirichletGradient
#print axioms integral_augmentedLocalFlux_mean
#print axioms augmentedDirichletGradient_four_le
#print axioms integrable_augmentedDirichletGradient_four
#print axioms integral_augmentedDirichletGradient_four_le
