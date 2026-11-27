/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualDirectDefectCutoffComparison

/-!
# Nondegenerate dyadic client of the direct cutoff comparison

On the two-by-two square, the unit potential/flux datum has positive local
energy at both adjacent cutoffs. The two scales are strictly ordered and one
marked component cannot be active at both. The residual comparison itself is
the direct fair-phase estimate on the common augmented probability law.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing.CutoffComparisonClient

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality.AEFourfoldChangingCell
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoReflection.GridTranspose

noncomputable section

local instance cutoffComparisonClientOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Unit-datum, two-by-two adjacent-dyadic client. The conclusions explicitly
include the strict scale change, the per-component disjointness, positive
local energy at each cutoff, and the direct residual-difference bound. -/
theorem dyadicBand_unitDatum_twoByTwo_adjacentResidualComparison
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (hν : 0 < (1 : ℝ)) (i : Axis) :
    let B := AEActualBandData.dyadicBand D hfinite n
    let C := AEActualBandData.dyadicBand D hfinite (n + 1)
    let U := squareRect 2 (by norm_num)
    let P := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
      CelisoTranspose.SquareOrbit.e0
    B.scale < C.scale ∧
    (∀ j y ω, ¬ (B.IsActiveAt j y ω ∧ C.IsActiveAt j y ω)) ∧
    0 < localGradientMoment U (phaseJointCellDataMap B 0 U 0)
        (D.π.prod (offsetLaw U)) 1 hν P +
      localResidualMoment U (phaseJointCellDataMap B 0 U 0)
        (D.π.prod (offsetLaw U)) 1 hν P ∧
    0 < localGradientMoment U (phaseJointCellDataMap C 0 U 0)
        (D.π.prod (offsetLaw U)) 1 hν P +
      localResidualMoment U (phaseJointCellDataMap C 0 U 0)
        (D.π.prod (offsetLaw U)) 1 hν P ∧
    1 * (∫ a, (augmentedResidualZValue B U 1 hν P i a 0 -
        augmentedResidualZValue C U 1 hν P i a 0) ^ 2
      ∂(law D).prod (offsetLaw U)) ≤
      2 * ((∫ σ, centreResponse D.π (phaseObservable B σ)
        (show (0 : ℕ) < 2 by norm_num) 1 hν P P ∂phaseLaw) -
          2 * inner ℝ CelisoTranspose.SquareOrbit.e0
            CelisoTranspose.SquareOrbit.e0) +
      2 * ((∫ σ, centreResponse D.π (phaseObservable C σ)
        (show (0 : ℕ) < 2 by norm_num) 1 hν P P ∂phaseLaw) -
          2 * inner ℝ CelisoTranspose.SquareOrbit.e0
            CelisoTranspose.SquareOrbit.e0) := by
  dsimp only
  let B := AEActualBandData.dyadicBand D hfinite n
  let C := AEActualBandData.dyadicBand D hfinite (n + 1)
  let U := squareRect 2 (by norm_num)
  let P := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
    CelisoTranspose.SquareOrbit.e0
  have hP : P ≠ 0 := by
    intro h
    have he : (CelisoTranspose.SquareOrbit.e0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
      congrArg WithLp.fst h
    have hn := CelisoDuality.norm_native_e0
    rw [he, norm_zero] at hn
    norm_num at hn
  have hpos (A : AEActualBandData D OddFaceIndex) :
      0 < localGradientMoment U (phaseJointCellDataMap A 0 U 0)
          (D.π.prod (offsetLaw U)) 1 hν P +
        localResidualMoment U (phaseJointCellDataMap A 0 U 0)
          (D.π.prod (offsetLaw U)) 1 hν P :=
    localEnergy_pos U (phaseJointCellDataMap A 0 U 0)
      (D.π.prod (offsetLaw U)) 1 hν P hP
  refine ⟨?_, ?_, hpos B, hpos C, ?_⟩
  · change dyadicScale n < dyadicScale (n + 1)
    exact strictMono_dyadicScale (Nat.lt_succ_self n)
  · intro j y ω
    exact not_isActiveAt_dyadicBand_and_succ hfinite j y ω n
  · exact dyadicBand_nu_mul_integral_adjacentResidualZ_sub_sq_le
      hfinite (by norm_num) 1 hν P i 0 n

end
end SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing.CutoffComparisonClient
