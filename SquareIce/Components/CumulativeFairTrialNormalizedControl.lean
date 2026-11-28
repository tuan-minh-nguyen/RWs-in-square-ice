/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairTrialSkewControl
import SquareIce.Components.CumulativeFairChangingTrialConvergence

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option autoImplicit false

/-!
# Normalized physical control of the cumulative fair trial

The inverse-mass-free skew-adjoint estimate and the square-cell `L⁴` estimate
are composed on the literal fair tiled trial.  The canonical `L⁴`-to-`L²`
representative is identified with that trial, so the normalized potential
bound controls the actual `D.H` norm.  A changing-trial uniform bound and an
actual cumulative response comparison follow.  The latter keeps the literal
actual-minus-cutoff residual and all common-scale residual budgets unchanged.

These are fixed-scale bounds.  Uniform corrector and inverse-flux majorants do
not make `r² * S²` small, and no `hN4`, `hN2`, `hw`, residual-defect, physical
response limit, or full-minimizer identity is proved here.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace InnerProduct ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CumulativeFairTrialNormalizedControl

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryModel InfiniteVolume.StationaryModel.StreamEstimates
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.ComponentBandBridge.CumulativeFairOmittedDual
open SquareIce.ComponentBandBridge.CumulativeFairChangingTrialConvergence
open SquareIce.ComponentBandBridge.CumulativeFairBaseResponse
open SquareIce.ComponentBandBridge.CumulativeFairBaseCorrector
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.CumulativeFairResponseComparison
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open SquareIce.InfiniteVolume.StationaryModel.TrialSkewControl
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

lemma norm_fourToTwo_le_of_probability (D : StationaryModel) (u : Lp ℂ 4 D.π) :
    ‖fourToTwo D u‖ ≤ ‖u‖ := by
  rw [fourToTwo, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top u).ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable u))

/-- The normalized square-cell `L⁴` estimate also controls the ordinary
`D.H` norm of the literal fair tiled trial. -/
theorem fairTiledTrial_norm_sq_div_le
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ s)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    ‖fairTiledTrial G D U ν hν (FiniteCell.pair p (s • p))‖ ^ 2 /
        (r ^ 2 * s ^ 2) ≤ 4 * correctorGradientConstant ν G.bound := by
  let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hnorm := norm_fourToTwo_le_of_probability D
    (fairMarginalTrialL4 G D U ν hν (FiniteCell.pair p (s • p)))
  rw [fourToTwo_fairMarginalTrialL4] at hnorm
  have hsq : ‖fairTiledTrial G D U ν hν (FiniteCell.pair p (s • p))‖ ^ 2 ≤
      ‖fairMarginalTrialL4 G D U ν hν (FiniteCell.pair p (s • p))‖ ^ 2 := by
    nlinarith [norm_nonneg (fairTiledTrial G D U ν hν (FiniteCell.pair p (s • p))),
      norm_nonneg (fairMarginalTrialL4 G D U ν hν (FiniteCell.pair p (s • p)))]
  exact (div_le_div_of_nonneg_right hsq (by positivity)).trans
    (fairMarginalTrialL4_norm_sq_div_le D G U ν hν hr hs hmr hsquare p hp)

/-- Inverse-mass-free skew control of the literal fair tiled trial, with the
square-cell width and collinear scale retained explicitly. -/
theorem scaleSymmetric_fairTiledTrialSkew_le_normalized
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {lambda r s : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hs : 1 ≤ s)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    let S := D.dissipativeSkewPair.scaleSymmetric ν hν.le
    S.hMinusEnergy hlambda (S.A
      (fairTiledTrial G D U ν hν (FiniteCell.pair p (s • p)))) ≤
      (16 / ν) * correctorGradientConstant ν G.bound * (r ^ 2 * s ^ 2) := by
  dsimp only
  let S := D.dissipativeSkewPair.scaleSymmetric ν hν.le
  let u := fairTiledTrial G D U ν hν (FiniteCell.pair p (s • p))
  let C := correctorGradientConstant ν G.bound
  have hskew := scaleSymmetric_trialSkew_le_four_norm_sq_div D hν hlambda u
  have hnorm := fairTiledTrial_norm_sq_div_le G D U ν hν hr hs hmr hsquare p hp
  have hden : 0 < r ^ 2 * s ^ 2 := by
    have hs0 : 0 < s := zero_lt_one.trans_le hs
    positivity
  have hnorm' : ‖u‖ ^ 2 ≤ 4 * C * (r ^ 2 * s ^ 2) := by
    exact (div_le_iff₀ hden).mp hnorm
  change S.hMinusEnergy hlambda (S.A u) ≤ (16 / ν) * C * (r ^ 2 * s ^ 2)
  change S.hMinusEnergy hlambda (S.A u) ≤ 4 * ‖u‖ ^ 2 / ν at hskew
  calc
    S.hMinusEnergy hlambda (S.A u) ≤ 4 * ‖u‖ ^ 2 / ν := hskew
    _ = (4 / ν) * ‖u‖ ^ 2 := by ring
    _ ≤ (4 / ν) * (4 * C * (r ^ 2 * s ^ 2)) :=
      mul_le_mul_of_nonneg_left hnorm' (by positivity)
    _ = (16 / ν) * C * (r ^ 2 * s ^ 2) := by ring


/-- Uniform changing-trial skew bound on the actual cumulative fair fields.
The changing inverse-flux scales and corrector constants are controlled by
the explicit majorants `S` and `C`; no fixed-trial limit is invoked. -/
theorem cumulativeFairTrialSkew_le_uniform
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ → ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    (lambda : ℕ → ℝ) {r C S : ℝ} (hlambda : ∀ N, 0 < lambda N) (hr : 0 < r)
    (hs : ∀ N, 1 ≤ meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite (Ncut N)) hNcell ν hν))
    (hmr : (((squareRect Ncell hNcell).m : ℕ) : ℝ) = r)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hC : ∀ N, correctorGradientConstant ν
      (cumulativeAugmentedFaceField D hfinite (Ncut N)).bound ≤ C)
    (hS : ∀ N, meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite (Ncut N)) hNcell ν hν) ≤ S) :
    ∀ N, (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hMinusEnergy
      (hlambda N) ((D.dissipativeSkewPair.scaleSymmetric ν hν.le).A
        (cumulativeFairTrial D hfinite (Ncut N) hNcell ν hν p)) ≤
      (16 / ν) * (C * (r ^ 2 * S ^ 2)) := by
  intro N
  let G : ℕ → AugmentedBoundedCovariantFaceField := fun n =>
    cumulativeAugmentedFaceField D hfinite (Ncut n)
  let s : ℕ → ℝ := fun n => meanCellInverseFlux
    (fairPhaseMeanCellMatrix D (G n) hNcell ν hν)
  let U := squareRect Ncell hNcell
  have hbase := scaleSymmetric_fairTiledTrialSkew_le_normalized
    (G N) D U ν hν (hlambda N) hr (by simpa only [s, G] using hs N)
    hmr rfl p hp
  have hC0 : 0 ≤ C :=
    (correctorGradientConstant_nonneg ν (G 0).bound).trans (by simpa only [G] using hC 0)
  have hS0 : 0 ≤ S := by
    have hs0 : 0 ≤ s 0 := (zero_lt_one.trans_le (by simpa only [s, G] using hs 0)).le
    exact hs0.trans (by simpa only [s, G] using hS 0)
  have hsN0 : 0 ≤ s N := (zero_lt_one.trans_le (by simpa only [s, G] using hs N)).le
  have hs2 : s N ^ 2 ≤ S ^ 2 := by
    have hSN := (show s N ≤ S by simpa only [s, G] using hS N)
    nlinarith
  have hprod : correctorGradientConstant ν (G N).bound * (r ^ 2 * s N ^ 2) ≤
      C * (r ^ 2 * S ^ 2) := by
    calc
      _ ≤ C * (r ^ 2 * s N ^ 2) :=
        mul_le_mul_of_nonneg_right (by simpa only [G] using hC N) (by positivity)
      _ ≤ C * (r ^ 2 * S ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hs2 (sq_nonneg r)) hC0
  change (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hMinusEnergy
    (hlambda N) ((D.dissipativeSkewPair.scaleSymmetric ν hν.le).A
      (fairTiledTrial (G N) D U ν hν (FiniteCell.pair p (s N • p)))) ≤ _
  change (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hMinusEnergy
    (hlambda N) ((D.dissipativeSkewPair.scaleSymmetric ν hν.le).A
      (fairTiledTrial (G N) D U ν hν (FiniteCell.pair p (s N • p)))) ≤ _
    at hbase
  calc
    _ ≤ (16 / ν) * (correctorGradientConstant ν (G N).bound *
        (r ^ 2 * s N ^ 2)) := by
      simpa only [mul_assoc] using hbase
    _ ≤ (16 / ν) * (C * (r ^ 2 * S ^ 2)) :=
      mul_le_mul_of_nonneg_left hprod (show 0 ≤ (16 / ν : ℝ) by positivity)


/-- Actual cumulative-fair response comparison with its trial-skew channel
bounded by the normalized square-cell moment.  The actual-minus-cutoff
residual premise `hw` and the common-scale residual budgets are unchanged. -/
theorem abs_scaledMassiveResponse_cumulativeFairTrial_le_normalized_add_commonScale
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
    [IsProbabilityMeasure (offsetLaw (squareRect Ncell hNcell))]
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
    let xi : Axis → ℝ := fun i =>
      (WithLp.fst (cumulativeFairDatum D hfinite Ncut hNcell ν hν p)).ofLp i
    |D.scaledMassiveResponse hν.le hlambda (D.driftXi xi) -
        2 * S.hMinusEnergy hlambda (D.driftXi xi)| ≤
      (64 / ν) * correctorGradientConstant ν G.bound * (r ^ 2 * s ^ 2) +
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
  have hmain := abs_scaledMassiveResponse_cumulativeFairTrial_le_trialSkew_add_commonScale
    D hfinite hreflect htrans hrev Ncut Ncell hNcell ν hν hlambda hr hs hd1
    hscale hmr hsquare p hp hN4 hN2 hw
  have hskew := scaleSymmetric_fairTiledTrialSkew_le_normalized
    G D U ν hν hlambda hr hs hmr hsquare p hp
  dsimp only at hmain
  change |D.scaledMassiveResponse hν.le hlambda (D.driftXi xi) -
      2 * S.hMinusEnergy hlambda (D.driftXi xi)| ≤
    (64 / ν) * correctorGradientConstant ν G.bound *
      (r ^ 2 * meanCellInverseFlux (fairPhaseMeanCellMatrix D G hNcell ν hν) ^ 2) +
    2 * K * (meanCellInverseFlux (fairPhaseMeanCellMatrix D G hNcell ν hν) *
      meanCellDefect (fairPhaseMeanCellMatrix D G hNcell ν hν) +
      (meanCellInverseFlux (fairPhaseMeanCellMatrix D G hNcell ν hν))⁻¹)
  change |D.scaledMassiveResponse hν.le hlambda (D.driftXi xi) -
      2 * S.hMinusEnergy hlambda (D.driftXi xi)| ≤
    4 * S.hMinusEnergy hlambda (S.A u) + 2 * K *
      (meanCellInverseFlux (fairPhaseMeanCellMatrix D G hNcell ν hν) *
        meanCellDefect (fairPhaseMeanCellMatrix D G hNcell ν hν) +
        (meanCellInverseFlux (fairPhaseMeanCellMatrix D G hNcell ν hν))⁻¹) at hmain
  change S.hMinusEnergy hlambda (S.A u) ≤
    (16 / ν) * correctorGradientConstant ν G.bound *
      (r ^ 2 * meanCellInverseFlux (fairPhaseMeanCellMatrix D G hNcell ν hν) ^ 2) at hskew
  have hfour := mul_le_mul_of_nonneg_left hskew (show (0 : ℝ) ≤ 4 by norm_num)
  have hfour' : 4 * S.hMinusEnergy hlambda (S.A u) ≤
      (64 / ν) * correctorGradientConstant ν G.bound *
        (r ^ 2 * meanCellInverseFlux (fairPhaseMeanCellMatrix D G hNcell ν hν) ^ 2) := by
    calc
      _ ≤ 4 * ((16 / ν) * correctorGradientConstant ν G.bound *
        (r ^ 2 * meanCellInverseFlux (fairPhaseMeanCellMatrix D G hNcell ν hν) ^ 2)) := hfour
      _ = _ := by ring
  exact hmain.trans (add_le_add hfour' le_rfl)

end
end SquareIce.ComponentBandBridge.CumulativeFairTrialNormalizedControl
