/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAugmentedDirectResidualObstruction
import SquareIce.Components.ActualFiniteOrbitBand

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Concrete finite-orbit client of the residual-current obstruction

The accepted direct common-scale theorem is instantiated with every premise
proved. At unit scales, zero stream amplitudes and zero cell-gradient constant,
its upper endpoint is zero. The literal residual-current dual term on the same
model, field, cell and datum is nevertheless thirty-two.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.CelisoReflection.GridTranspose
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

local instance clientOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance clientFiniteOrbitJointProbability (U : Rect) :
    IsProbabilityMeasure ((law FiniteOrbitExample.model).prod (offsetLaw U)) := by
  infer_instance

/-- Finite-orbit, unit-vector instantiation of the accepted direct theorem.
No `hG` or stream-smallness premise is retained: all are evaluated at zero. -/
theorem finiteOrbit_unitX_directTheorem_zero_endpoint_and_current_32 :
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let U := squareRect 1 (by norm_num)
    let G := constantAugmentedField 1
    let P := FiniteCell.pair p p
    (4 * 1 * (∫ a, augmentedTiledPotentialValue G U 1 one_pos P a 0 ^ 2
          ∂(law FiniteOrbitExample.model).prod (offsetLaw U)) +
        (8 * (((4 * Real.sqrt 2 * 0 *
          ‖augmentedTiledPotentialL4 G U 1 one_pos P 0
            (μ := (law FiniteOrbitExample.model).prod (offsetLaw U))‖) ^ 2) / 1) +
          8 * ((2 * 1)⁻¹ * 0 ^ 2))) ≤ 0 ∧
      8 * 1 * augmentedResidualCurrentSq FiniteOrbitExample.model G U 1 one_pos P = 32 := by
  dsimp only
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hp : ‖p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [p]
  let U := squareRect 1 (by norm_num)
  let G := constantAugmentedField 1
  let P := FiniteCell.pair p p
  have hG : (∫ a, ‖Rect.dirichletGradient U (localPotential U 1 one_pos
        (augmentedCellFaceData G U a 0) (FiniteCell.pair p ((1 : ℝ) • p)))‖ ^ 2
      ∂(law FiniteOrbitExample.model).prod (offsetLaw U)) ≤ 0 * (1 : ℝ) := by
    rw [one_smul]
    simpa [G, P] using le_of_eq
      (integral_dirichletGradient_constant_zero FiniteOrbitExample.model
        U 1 one_pos 1 (FiniteCell.pair p p))
  have hdirect := augmentedDirect_mass_add_dualStream_le_commonScale_of_cellGradient
    FiniteOrbitExample.model G U 1 one_pos
    (s := 1) (d := 0) (lambda := 1) (r := 1) (B4 := 0) (C2 := 0)
    (CG := 0) (N4 := 0) (N2 := 0)
    one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [U, squareRect]) (by rfl) p hp (le_refl 0) hG
    (by norm_num) (by norm_num)
  have hcurrent := augmentedResidualCurrentSq_unit_constant_of_unit
    FiniteOrbitExample.model U 1 p hp
  constructor
  · simpa [P] using hdirect
  · change 8 * 1 * augmentedResidualCurrentSq FiniteOrbitExample.model
      (constantAugmentedField 1) U 1 one_pos P = 32
    rw [show P = FiniteCell.pair p p from rfl, hcurrent]
    norm_num

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.Client

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.Client

#check @clientOffsetProbability
#check @clientFiniteOrbitJointProbability
#check @finiteOrbit_unitX_directTheorem_zero_endpoint_and_current_32
#print axioms clientOffsetProbability
#print axioms clientFiniteOrbitJointProbability
#print axioms finiteOrbit_unitX_directTheorem_zero_endpoint_and_current_32
