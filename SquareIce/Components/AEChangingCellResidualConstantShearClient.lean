/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualConstantShear
import SquareIce.Components.AEChangingCellResidualDictionaryClient

/-!
# Actual clients of the constant-height shear comparison

The first client uses the nonzero finite-orbit actual band on its original,
unsymmetrized law.  The second applies the direct residual consequence to the
existing all-odd seed-saturated dyadic band.  Both are finite pilot checks, not
`celiso`, E1, a uniform small-defect estimate, or a physical response theorem.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual.ConstantShear.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AEChangingCellResidual.ConstantShear
open FiniteCell.Perturbation FiniteCell.CellIsotropy
open FiniteCell.ConstantStreamResponse
open TorusLimit FiniteOrbitExample

noncomputable section

local instance constantShearClientOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

private lemma nativeUnitDatum_ne_zero :
    FiniteCell.pair CelisoTranspose.SquareOrbit.e0
      CelisoTranspose.SquareOrbit.e0 ≠ 0 := by
  intro h
  have he : (CelisoTranspose.SquareOrbit.e0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
    congrArg WithLp.fst h
  have hn := CelisoDuality.norm_native_e0
  rw [he, norm_zero] at hn
  norm_num at hn

/-- At `c=1` and the aligned native unit datum, the shear genuinely changes
the flux datum; this is not a no-op comparison. -/
theorem shearDatum_one_nativeUnit_ne :
    shearDatum 1 (FiniteCell.pair CelisoTranspose.SquareOrbit.e0
      CelisoTranspose.SquareOrbit.e0) ≠
      FiniteCell.pair CelisoTranspose.SquareOrbit.e0
        CelisoTranspose.SquareOrbit.e0 := by
  intro h
  have hs := congrArg WithLp.snd h
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hs
  norm_num [shearDatum, vectorOf, planeOf, constantData,
    CelisoTranspose.SquareOrbit.e0] at hc

/-- Nonzero actual finite-orbit client on the original sixteen-sample law.
The response conversion needs no transpose or reversal invariance.  The local
energy is evaluated at the same sheared unit datum as the response. -/
theorem finiteOrbit_unit_constantShear_nonzero_comparison
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    let P := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
      CelisoTranspose.SquareOrbit.e0
    (∫ ω, (actualBand.value seed ω) ^ 2 ∂model.π) = 3 / 4 ∧
    centreResponse model.π
        (constantAugmentedObservable 1 (phaseObservable actualBand σ))
        hN ν hν P P =
      centreResponse model.π (phaseObservable actualBand σ) hN ν hν
        (shearDatum 1 P) (shearDatum 1 P) ∧
    0 < localGradientMoment (squareRect N hN)
        (phaseJointCellDataMap actualBand σ (squareRect N hN) 0)
        (model.π.prod (offsetLaw (squareRect N hN))) ν hν (shearDatum 1 P) +
      localResidualMoment (squareRect N hN)
        (phaseJointCellDataMap actualBand σ (squareRect N hN) 0)
        (model.π.prod (offsetLaw (squareRect N hN))) ν hν (shearDatum 1 P) := by
  dsimp only
  refine ⟨integral_band_value_sq,
    centreResponse_constantAugmented_quadratic model.π
      (phaseObservable actualBand σ) hN ν hν 1 _, ?_⟩
  exact localEnergy_pos (squareRect N hN)
    (phaseJointCellDataMap actualBand σ (squareRect N hN) 0)
    (model.π.prod (offsetLaw (squareRect N hN))) ν hν _
    (shearDatum_ne_zero nativeUnitDatum_ne_zero)

/-- Seed-saturated actual dyadic client of the direct residual comparison.
The original law `D.π` and the original band residual are retained; only the
observable on the right has the explicit unit constant-height augmentation. -/
theorem dyadicBand_unit_constantShear_directResidualDefect
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (hν : 0 < (1 : ℝ)) (i : Axis) :
    let B := AEActualBandData.dyadicBand D hfinite n
    let U := squareRect 2 (by norm_num)
    let P := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
      CelisoTranspose.SquareOrbit.e0
    Rect.streamOperator U (fun _ => (1 : ℝ)) ≠ 0 ∧
    0 < localGradientMoment U (phaseJointCellDataMap B 0 U 0)
        (D.π.prod (offsetLaw U)) 1 hν (shearDatum 1 P) +
      localResidualMoment U (phaseJointCellDataMap B 0 U 0)
        (D.π.prod (offsetLaw U)) 1 hν (shearDatum 1 P) ∧
    1 * (∫ a, (augmentedResidualZValue B U 1 hν (shearDatum 1 P) i a 0) ^ 2
      ∂(law D).prod (offsetLaw U)) ≤
      (∫ σ, centreResponse D.π
        (constantAugmentedObservable 1 (phaseObservable B σ))
        (show (0 : ℕ) < 2 by norm_num) 1 hν P P ∂phaseLaw) -
        2 * inner ℝ CelisoTranspose.SquareOrbit.e0 CelisoTranspose.SquareOrbit.e0 := by
  dsimp only
  let B := AEActualBandData.dyadicBand D hfinite n
  let U := squareRect 2 (by norm_num)
  let P := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
    CelisoTranspose.SquareOrbit.e0
  have hs : B.IsSeedSaturated :=
    AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite
  refine ⟨FiniteCell.ConstantStreamResponse.streamOperator_const_ne_zero U one_ne_zero,
    ?_, ?_⟩
  · exact localEnergy_pos U (phaseJointCellDataMap B 0 U 0)
      (D.π.prod (offsetLaw U)) 1 hν _ (shearDatum_ne_zero nativeUnitDatum_ne_zero)
  · exact augmentedResidualZ_shearDatum_sq_le_constantAugmented_phaseCentreResponse
      B hs (by norm_num) 1 hν 1 P i 0

end
end SquareIce.CelisoDuality.AEChangingCellResidual.ConstantShear.Client
