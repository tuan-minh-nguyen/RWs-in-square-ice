/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairOmittedConvergence

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option autoImplicit false

/-!
# Changing-trial omitted-residual convergence at common scale

The fixed-trial omitted-residual estimate becomes a changing-trial estimate
when the square-cell `L⁴` bound and common-scale identity are used together.
The resulting convergence theorem keeps uniform bounds on the inverse-flux
scale and on the field-dependent corrector constant as explicit hypotheses.
No fixed-trial convergence statement is applied to a changing trial.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace

namespace SquareIce.ComponentBandBridge.CumulativeFairChangingTrialConvergence

open SquareIce SquareIce.Environment Components InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryModel InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.ComponentBandBridge.CumulativeFairOmittedDual
open SquareIce.ComponentBandBridge.CumulativeFairOmittedConvergence
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open SquareIce.ComponentBandBridge.CumulativeFairBaseResponse
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

/-- The actual fair marginal trial has the same normalized square-cell `L⁴`
bound as the augmented trial.  The proof uses the two-fibre contraction, not
an identification of the base and phase/offset carriers. -/
theorem fairMarginalTrialL4_norm_sq_div_le
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ s)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    ‖fairMarginalTrialL4 G D U ν hν (FiniteCell.pair p (s • p))‖ ^ 2 /
        (r ^ 2 * s ^ 2) ≤ 4 * correctorGradientConstant ν G.bound := by
  have hmarginal := fairMarginalTrialL4_norm_sq_le_augmented
    G D U ν hν (FiniteCell.pair p (s • p))
  have haugmented := augmentedTiledPotentialL4_hU4_of_square
    D G U ν hν hr hs hmr hsquare p hp
  exact (div_le_div_of_nonneg_right hmarginal (by positivity)).trans haugmented

/-- Exact common-scale product estimate for the fair omitted residual.  Its
right side makes explicit why vanishing `N4` and `N2` suffice when the scale
and corrector constants are uniformly bounded. -/
theorem four_scaledStreamDualEnergy_fairOmittedResidual_commonScale_le
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (xi : Axis → ℝ) {lambda r s : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hs : 1 ≤ s)
    (hscale : lambda * r ^ 2 * s ^ 2 = 1)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    4 * D.scaledStreamDualEnergy hν.le
        (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda)
        (fairOmittedResidual G D U ν hν (FiniteCell.pair p (s • p)) xi) ≤
      r ^ 2 * s ^ 2 *
        ((1024 / ν) * correctorGradientConstant ν G.bound *
            fairOmittedN4 G D ^ 2 + 4 * fairOmittedN2 G D xi ^ 2) := by
  let ψ := fairCutoffFace G D
  let u := fairMarginalTrialL4 G D U ν hν (FiniteCell.pair p (s • p))
  let A := fairOmittedN4 G D
  let B := fairOmittedN2 G D xi
  let C := correctorGradientConstant ν G.bound
  have hm : 0 < 2 * lambda := mul_pos (by norm_num) hlambda
  have hdual := D.scaledStreamDualEnergy_omittedResidual_le
    ψ xi hν hm u
  have hfour := mul_le_mul_of_nonneg_left hdual (show (0 : ℝ) ≤ 4 by norm_num)
  have hden : 0 < r ^ 2 * s ^ 2 := by
    have hs0 : 0 < s := zero_lt_one.trans_le hs
    positivity
  have hU : ‖u‖ ^ 2 / (r ^ 2 * s ^ 2) ≤ 4 * C := by
    simpa only [u, C] using fairMarginalTrialL4_norm_sq_div_le
      D G U ν hν hr hs hmr hsquare p hp
  have hU2 : ‖u‖ ^ 2 ≤ 4 * C * (r ^ 2 * s ^ 2) :=
    (div_le_iff₀ hden).mp hU
  have hscale' : lambda * (r ^ 2 * s ^ 2) = 1 := by
    calc
      lambda * (r ^ 2 * s ^ 2) = lambda * r ^ 2 * s ^ 2 := by ring
      _ = 1 := hscale
  have hinv : lambda⁻¹ = r ^ 2 * s ^ 2 := by
    calc
      lambda⁻¹ = lambda⁻¹ * (lambda * (r ^ 2 * s ^ 2)) := by rw [hscale', mul_one]
      _ = r ^ 2 * s ^ 2 := by field_simp
  have hstream :
      8 * (((4 * Real.sqrt 2 * A * ‖u‖) ^ 2) / ν) =
        (256 / ν) * (A ^ 2 * ‖u‖ ^ 2) := by
    have hsqrt : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [hsqrt]
    ring
  have hforcing : 8 * ((2 * lambda)⁻¹ * B ^ 2) =
      4 * (r ^ 2 * s ^ 2) * B ^ 2 := by
    rw [mul_inv, hinv]
    ring
  change 4 * D.scaledStreamDualEnergy hν.le hm
      (D.omittedResidual ψ xi u) ≤ _
  change 4 * D.scaledStreamDualEnergy hν.le hm
      (D.omittedResidual ψ xi u) ≤
    4 * (2 * (((4 * Real.sqrt 2 * A * ‖u‖) ^ 2) / ν) +
      2 * ((2 * lambda)⁻¹ * B ^ 2)) at hfour
  have hfour' : 4 * D.scaledStreamDualEnergy hν.le hm
      (D.omittedResidual ψ xi u) ≤
      8 * (((4 * Real.sqrt 2 * A * ‖u‖) ^ 2) / ν) +
        8 * ((2 * lambda)⁻¹ * B ^ 2) := hfour.trans_eq (by ring)
  calc
    _ ≤ 8 * (((4 * Real.sqrt 2 * A * ‖u‖) ^ 2) / ν) +
        8 * ((2 * lambda)⁻¹ * B ^ 2) := hfour'
    _ = (256 / ν) * (A ^ 2 * ‖u‖ ^ 2) +
        4 * (r ^ 2 * s ^ 2) * B ^ 2 := by rw [hstream, hforcing]
    _ ≤ (256 / ν) * (A ^ 2 * (4 * C * (r ^ 2 * s ^ 2))) +
        4 * (r ^ 2 * s ^ 2) * B ^ 2 := by
      have hmul : A ^ 2 * ‖u‖ ^ 2 ≤ A ^ 2 * (4 * C * (r ^ 2 * s ^ 2)) :=
        mul_le_mul_of_nonneg_left hU2 (sq_nonneg A)
      have hcoef : 0 ≤ (256 / ν : ℝ) := by positivity
      exact add_le_add (mul_le_mul_of_nonneg_left hmul hcoef) le_rfl
    _ = r ^ 2 * s ^ 2 * ((1024 / ν) * C * A ^ 2 + 4 * B ^ 2) := by
      field_simp
      ring

/-- Changing-trial convergence on one fixed square cell.  The offset law is
fixed by `U`, while the phase-augmented fields and their trial scales change.
The two uniform majorants `C` and `S` are essential inputs, not inferred from
fixed-trial convergence. -/
theorem tendsto_four_scaledStreamDualEnergy_fairOmittedResidual_commonScale
    (D : StationaryModel) (G : ℕ → AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (xi : Axis → ℝ) (lambda s : ℕ → ℝ) {r C S : ℝ}
    (hlambda : ∀ N, 0 < lambda N) (hr : 0 < r) (hs : ∀ N, 1 ≤ s N)
    (hscale : ∀ N, lambda N * r ^ 2 * s N ^ 2 = 1)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hC : ∀ N, correctorGradientConstant ν (G N).bound ≤ C)
    (hS : ∀ N, s N ≤ S)
    (hN4 : Tendsto (fun N => fairOmittedN4 (G N) D) atTop (𝓝 0))
    (hN2 : Tendsto (fun N => fairOmittedN2 (G N) D xi) atTop (𝓝 0)) :
    Tendsto (fun N => 4 * D.scaledStreamDualEnergy hν.le
      (mul_pos (by norm_num : (0 : ℝ) < 2) (hlambda N))
      (fairOmittedResidual (G N) D U ν hν (FiniteCell.pair p (s N • p)) xi))
      atTop (𝓝 0) := by
  have hC0 : 0 ≤ C :=
    (correctorGradientConstant_nonneg ν (G 0).bound).trans (hC 0)
  have hS0 : 0 ≤ S := (by have := (hs 0).trans (hS 0); linarith)
  have hpoint (N : ℕ) :
      4 * D.scaledStreamDualEnergy hν.le
          (mul_pos (by norm_num : (0 : ℝ) < 2) (hlambda N))
          (fairOmittedResidual (G N) D U ν hν (FiniteCell.pair p (s N • p)) xi) ≤
        r ^ 2 * S ^ 2 *
          ((1024 / ν) * C * fairOmittedN4 (G N) D ^ 2 +
            4 * fairOmittedN2 (G N) D xi ^ 2) := by
    have hbase := four_scaledStreamDualEnergy_fairOmittedResidual_commonScale_le
      (G N) D U ν hν xi (hlambda N) hr (hs N) (hscale N) hmr hsquare p hp
    have hCN0 : 0 ≤ correctorGradientConstant ν (G N).bound :=
      correctorGradientConstant_nonneg _ _
    have hs0 : 0 < s N := zero_lt_one.trans_le (hs N)
    have hs2 : s N ^ 2 ≤ S ^ 2 := by nlinarith [hS N]
    have hinner :
        (1024 / ν) * correctorGradientConstant ν (G N).bound *
            fairOmittedN4 (G N) D ^ 2 + 4 * fairOmittedN2 (G N) D xi ^ 2 ≤
          (1024 / ν) * C * fairOmittedN4 (G N) D ^ 2 +
            4 * fairOmittedN2 (G N) D xi ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right (hC N)
        (sq_nonneg (fairOmittedN4 (G N) D))
      have hcoef : 0 ≤ (1024 / ν : ℝ) := by positivity
      have hmul' := mul_le_mul_of_nonneg_left hmul hcoef
      calc
        _ = (1024 / ν) *
              (correctorGradientConstant ν (G N).bound * fairOmittedN4 (G N) D ^ 2) +
            4 * fairOmittedN2 (G N) D xi ^ 2 := by ring
        _ ≤ (1024 / ν) * (C * fairOmittedN4 (G N) D ^ 2) +
            4 * fairOmittedN2 (G N) D xi ^ 2 := add_le_add hmul' le_rfl
        _ = _ := by ring
    have hright0 : 0 ≤ (1024 / ν) * C * fairOmittedN4 (G N) D ^ 2 +
        4 * fairOmittedN2 (G N) D xi ^ 2 := by positivity
    have hfactor : r ^ 2 * s N ^ 2 ≤ r ^ 2 * S ^ 2 :=
      mul_le_mul_of_nonneg_left hs2 (sq_nonneg r)
    have hfirst := mul_le_mul_of_nonneg_left hinner
      (mul_nonneg (sq_nonneg r) (sq_nonneg (s N)))
    have hsecond := mul_le_mul_of_nonneg_right hfactor hright0
    exact hbase.trans (hfirst.trans hsecond)
  have hN4sq : Tendsto (fun N => fairOmittedN4 (G N) D ^ 2) atTop (𝓝 0) := by
    simpa using hN4.pow 2
  have hN2sq : Tendsto (fun N => fairOmittedN2 (G N) D xi ^ 2) atTop (𝓝 0) := by
    simpa using hN2.pow 2
  have hmajorant : Tendsto (fun N => r ^ 2 * S ^ 2 *
      ((1024 / ν) * C * fairOmittedN4 (G N) D ^ 2 +
        4 * fairOmittedN2 (G N) D xi ^ 2)) atTop (𝓝 0) := by
    have hsum := (hN4sq.const_mul ((1024 / ν) * C)).add (hN2sq.const_mul 4)
    simpa using hsum.const_mul (r ^ 2 * S ^ 2)
  apply squeeze_zero (fun N => ?_) hpoint hmajorant
  exact mul_nonneg (by norm_num)
    (D.scaledStreamDualEnergy_nonneg hν.le
      (mul_pos (by norm_num : (0 : ℝ) < 2) (hlambda N)) _)


/-- Actual native cumulative-cutoff specialization.  Both cutoff and trial
change, on the same fixed square offset carrier.  Native crossing-arm tails
prove `N4 → 0` and `N2 → 0`; the inverse-flux upper bound and the uniform
corrector-bound majorant remain exact premises. -/
theorem tendsto_four_scaledStreamDualEnergy_cumulativeFairOmittedResidual_commonScale
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    (lambda : ℕ → ℝ) {r C S : ℝ}
    (hlambda : ∀ N, 0 < lambda N) (hr : 0 < r)
    (hs : ∀ N, 1 ≤ meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N)
      hNcell ν hν))
    (hscale : ∀ N, lambda N * r ^ 2 *
      meanCellInverseFlux (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N)
        hNcell ν hν) ^ 2 = 1)
    (hmr : (((squareRect Ncell hNcell).m : ℕ) : ℝ) = r)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hC : ∀ N, correctorGradientConstant ν
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N).bound ≤ C)
    (hS : ∀ N, meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N)
      hNcell ν hν) ≤ S) :
    Tendsto (fun N => 4 * D.scaledStreamDualEnergy hν.le
      (mul_pos (by norm_num : (0 : ℝ) < 2) (hlambda N))
      (fairOmittedResidual
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N)
        D (squareRect Ncell hNcell) ν hν
        (cumulativeFairDatum D (actualOddFiniteField D E hradius) N
          hNcell ν hν p) (fun i => p.ofLp i))) atTop (𝓝 0) := by
  let G : ℕ → AugmentedBoundedCovariantFaceField := fun N =>
    cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N
  let s : ℕ → ℝ := fun N => meanCellInverseFlux (fairPhaseMeanCellMatrix D
    (G N) hNcell ν hν)
  let U := squareRect Ncell hNcell
  have hβ10 : 10 < E.beta := by linarith
  have hN4 : Tendsto (fun N => fairOmittedN4 (G N) D) atTop (𝓝 0) := by
    simpa only [G] using tendsto_fairOmittedN4_cumulative D E hradius hβ
  have hN2 : Tendsto (fun N => fairOmittedN2 (G N) D (fun i => p.ofLp i))
      atTop (𝓝 0) := by
    simpa only [G] using tendsto_fairOmittedN2_cumulative D E hradius hβ10
      (fun i => p.ofLp i)
  have hmain := tendsto_four_scaledStreamDualEnergy_fairOmittedResidual_commonScale
    D G U ν hν (fun i => p.ofLp i) lambda s hlambda hr
    (by simpa only [s, G] using hs) (by simpa only [s, G] using hscale)
    hmr rfl p hp (by simpa only [G] using hC) (by simpa only [s, G] using hS)
    hN4 hN2
  simpa only [G, U, s, cumulativeFairDatum, withLp_fst_pair] using hmain

end
end SquareIce.ComponentBandBridge.CumulativeFairChangingTrialConvergence
