/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairBaseCorrector
import SquareIce.InfiniteVolume.JointDualResponseComparison
import SquareIce.InfiniteVolume.ScaledResponseGate
import SquareIce.Analysis.ReversibleResponseDefect

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option autoImplicit false

/-!
# Response comparison with the trial skew and residual errors retained

For a dissipative/skew pair, the full-minimizer defect is controlled by the
inverse-`H` energy of the skew field at any trial and by the actual residual
of that trial.  This gives a fixed-mass response comparison without assuming
that either error vanishes.  The cumulative-fair specialization below uses
the accepted common-scale residual budget and the literal `driftXi` source.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace InnerProduct ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.Analysis.DissipativeSkewPair

open SquareIce ComplexConjugate InnerProductSpace RCLike

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The nonreversible minimizer defect is at most twice the trial skew energy
plus twice the actual inverse-`H` residual energy.  In particular, a residual
estimate alone does not bound the defect unless the trial skew term is also
controlled. -/
theorem responseMinimizerDefect_le_two_trialSkew_add_two_residual
    (P : DissipativeSkewPair E) {lambda : ℝ} (hlambda : 0 < lambda)
    (V u : E) :
    P.responseMinimizerDefect hlambda V ≤
      2 * P.hMinusEnergy hlambda (P.A u) +
        2 * P.hMinusEnergy hlambda (P.minus lambda u - V) := by
  let x : E := (P.minusEquiv hlambda).symm V
  have hres := P.hMinusEnergy_residual_eq hlambda V u
  have hgap : P.hMinusEnergy hlambda (P.A (u - x)) ≤
      P.hMinusEnergy hlambda (P.minus lambda u - V) := by
    rw [hres]
    exact le_add_of_nonneg_left (P.hEnergy_nonneg hlambda.le (u - x))
  have hskew : P.A x = P.A u - P.A (u - x) := by
    dsimp only [x]
    rw [map_sub]
    abel
  rw [P.responseMinimizerDefect_eq_hMinusEnergy_skew, hskew]
  calc
    P.hMinusEnergy hlambda (P.A u - P.A (u - x)) =
        P.hMinusEnergy hlambda (P.A u + ((-1 : ℝ) : ℂ) • P.A (u - x)) := by
      congr 1
      module
    _ ≤ 2 * P.hMinusEnergy hlambda (P.A u) +
        2 * P.hMinusEnergy hlambda (((-1 : ℝ) : ℂ) • P.A (u - x)) :=
      P.hMinusEnergy_add_le_two hlambda _ _
    _ = 2 * P.hMinusEnergy hlambda (P.A u) +
        2 * P.hMinusEnergy hlambda (P.A (u - x)) := by
      rw [P.hMinusEnergy_real_smul]
      norm_num
    _ ≤ 2 * P.hMinusEnergy hlambda (P.A u) +
        2 * P.hMinusEnergy hlambda (P.minus lambda u - V) := by
      nlinarith

/-- Factor-two response comparison for an arbitrary trial.  Both errors are
on the left of the response approximation: four times the trial skew energy
and four times the actual residual energy. -/
theorem abs_two_resolventQuadratic_sub_two_hMinusEnergy_le_trialSkew_add_residual
    (P : DissipativeSkewPair E) {lambda : ℝ} (hlambda : 0 < lambda)
    (V u : E) :
    |2 * P.resolventQuadratic hlambda V - 2 * P.hMinusEnergy hlambda V| ≤
      4 * P.hMinusEnergy hlambda (P.A u) +
        4 * P.hMinusEnergy hlambda (P.minus lambda u - V) := by
  have hg := P.responseMinimizerDefect_le_two_trialSkew_add_two_residual
    hlambda V u
  have hg0 := P.responseMinimizerDefect_nonneg hlambda V
  have hid := P.hMinusEnergy_sub_resolventQuadratic_eq_responseMinimizerDefect
    hlambda V
  have habs : |2 * P.resolventQuadratic hlambda V -
      2 * P.hMinusEnergy hlambda V| =
      2 * P.responseMinimizerDefect hlambda V := by
    rw [show 2 * P.resolventQuadratic hlambda V -
        2 * P.hMinusEnergy hlambda V =
        -(2 * P.responseMinimizerDefect hlambda V) by linarith]
    rw [abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hg0)]
  rw [habs]
  linarith

end

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair

noncomputable section

/-- The actual scaled massive response differs from twice the reversible
source energy by at most the trial skew and residual errors.  The residual is
`P.minus lambda u - V`, whose stream form has augmented mass `2 * lambda`. -/
theorem abs_scaledMassiveResponse_sub_two_hMinusEnergy_le_trialSkew_add_residual
    (D : StationaryModel) {nu : ℝ} (hnu : 0 ≤ nu) {lambda : ℝ}
    (hlambda : 0 < lambda) (V u : D.H) :
    let P := D.dissipativeSkewPair.scaleSymmetric nu hnu
    |D.scaledMassiveResponse hnu hlambda V - 2 * P.hMinusEnergy hlambda V| ≤
      4 * P.hMinusEnergy hlambda (P.A u) +
        4 * P.hMinusEnergy hlambda (P.minus lambda u - V) := by
  dsimp only
  unfold scaledMassiveResponse
  exact SquareIce.Analysis.DissipativeSkewPair.abs_two_resolventQuadratic_sub_two_hMinusEnergy_le_trialSkew_add_residual
      (D.dissipativeSkewPair.scaleSymmetric nu hnu) hlambda V u

end

end SquareIce.InfiniteVolume.StationaryModel


namespace SquareIce.ComponentBandBridge.CumulativeFairResponseComparison

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized RawCumulativePhysicalComparison RawCumulativeMeanCellCorrection
open RawCumulativeMeanCellDihedral CumulativeSameField CumulativeFixedPhaseCeliso
open SquareIce.CelisoDuality.AESaturatedSameField
open SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoReflection SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.CumulativeFairBaseResponse
open SquareIce.ComponentBandBridge.CumulativeFairBaseCorrector
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

local instance fairResponseOffsetProbability (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

local instance fairResponseJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- Fixed-mass response comparison on the actual cumulative-fair carrier.
The reversible source energy uses the literal `D.driftXi`; the trial field in
its residual is the accepted cumulative-fair base trial.  The coefficient
`s*d+s⁻¹` controls only the common-scale residual channel.  The inverse-`H`
energy of the skew field at that same trial is retained separately and is not
asserted to be small. -/
theorem abs_scaledMassiveResponse_cumulativeFairTrial_le_trialSkew_add_commonScale
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut Ncell : ℕ) (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    {lambda r B4 C2 N4 N2 : ℝ} (hlambda : 0 < lambda) (hr : 0 < r)
    (hs : 1 ≤ meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν))
    (hd1 : meanCellDefect (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) ≤ 1)
    (hscale : lambda * r ^ 2 *
      meanCellInverseFlux (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) ^ 2 = 1)
    (hmr : (((squareRect Ncell hNcell).m : ℕ) : ℝ) = r)
    (hsquare : (squareRect Ncell hNcell).n = (squareRect Ncell hNcell).m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hN4 : (256 / ν) * (r * meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) * N4) ^ 2 ≤
      B4 * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) *
        meanCellDefect (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) +
        (meanCellInverseFlux (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν))⁻¹))
    (hN2 : 4 * (r * meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) * N2) ^ 2 ≤
      C2 * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) *
        meanCellDefect (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) +
        (meanCellInverseFlux (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν))⁻¹))
    (hw : 4 * D.scaledStreamDualEnergy hν.le
        (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda)
        (cumulativeFairActualMinusCutoffResidual D hfinite Ncut hNcell ν hν p) ≤
      (8 * (((4 * Real.sqrt 2 * N4 *
        ‖augmentedTiledPotentialL4
          (cumulativeAugmentedFaceField D hfinite Ncut) (squareRect Ncell hNcell)
          ν hν (cumulativeFairDatum D hfinite Ncut hNcell ν hν p) 0
          (μ := (law D).prod (offsetLaw (squareRect Ncell hNcell)))‖) ^ 2) / ν) +
        8 * ((2 * lambda)⁻¹ * N2 ^ 2))) :
    let G := cumulativeAugmentedFaceField D hfinite Ncut
    let M := fairPhaseMeanCellMatrix D G hNcell ν hν
    let s := meanCellInverseFlux M
    let d := meanCellDefect M
    let S := D.dissipativeSkewPair.scaleSymmetric ν hν.le
    let u := cumulativeFairTrial D hfinite Ncut hNcell ν hν p
    let xi : Axis → ℝ := fun i =>
      (WithLp.fst (cumulativeFairDatum D hfinite Ncut hNcell ν hν p)).ofLp i
    |D.scaledMassiveResponse hν.le hlambda (D.driftXi xi) -
        2 * S.hMinusEnergy hlambda (D.driftXi xi)| ≤
      4 * S.hMinusEnergy hlambda (S.A u) +
        2 * (4 * (2 * ν⁻¹) + 8 +
          (4 * correctorGradientConstant ν G.bound) * B4 + C2) *
            (s * d + s⁻¹) := by
  dsimp only
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  let U := squareRect Ncell hNcell
  let Q := cumulativeFairDatum D hfinite Ncut hNcell ν hν p
  let xi : Axis → ℝ := fun i => (WithLp.fst Q).ofLp i
  let S := D.dissipativeSkewPair.scaleSymmetric ν hν.le
  let u := cumulativeFairTrial D hfinite Ncut hNcell ν hν p
  let K : ℝ := 4 * (2 * ν⁻¹) + 8 +
    (4 * correctorGradientConstant ν G.bound) * B4 + C2
  have hdecomp := cumulativeFairScaledStreamResidual_hdecomp_two_lambda
    D hfinite Ncut hNcell ν hν p lambda
  have hbudget := two_scaled_hMinusEnergy_cumulativeFairTrial_le_commonScale
    D hfinite hreflect htrans hrev Ncut Ncell hNcell ν hν hlambda hr hs hd1
    hscale hmr hsquare p hp hN4 hN2
    (cumulativeFairActualMinusCutoffResidual D hfinite Ncut hNcell ν hν p)
    hdecomp hw
  have hmain := D.abs_scaledMassiveResponse_sub_two_hMinusEnergy_le_trialSkew_add_residual
    hν.le hlambda (D.driftXi xi) u
  dsimp only at hbudget
  change |D.scaledMassiveResponse hν.le hlambda (D.driftXi xi) -
      2 * S.hMinusEnergy hlambda (D.driftXi xi)| ≤
    4 * S.hMinusEnergy hlambda (S.A u) + 2 * K *
      (meanCellInverseFlux (fairPhaseMeanCellMatrix D G hNcell ν hν) *
        meanCellDefect (fairPhaseMeanCellMatrix D G hNcell ν hν) +
        (meanCellInverseFlux (fairPhaseMeanCellMatrix D G hNcell ν hν))⁻¹)
  calc
    _ ≤ 4 * S.hMinusEnergy hlambda (S.A u) +
        4 * S.hMinusEnergy hlambda (S.minus lambda u - D.driftXi xi) := hmain
    _ ≤ _ := by
      dsimp only [S, u, xi, K, G, U, Q] at hbudget ⊢
      nlinarith

end

end SquareIce.ComponentBandBridge.CumulativeFairResponseComparison
