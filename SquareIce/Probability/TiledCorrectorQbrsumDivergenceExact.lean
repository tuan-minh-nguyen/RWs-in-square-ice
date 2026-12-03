/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.TiledCorrectorBackwardGlobalAssembly
import SquareIce.Probability.TiledCorrectorQbrsumDivergenceTerminalIntegrability

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Exact terminal current input to the physical `qbrsum` divergence tail

The forward and backward residual/bracket identities give the literal changing
square-cell `hcur` bound without any additional residual-second-moment input.
Terminal square integrability is also proved on the original augmented path.
Combining these results with Chebyshev's inequality discharges both analytic
inputs of the physical-scale divergence-current exceptional-probability
theorem.

The conclusion is an annealed probability series on the indexed family of
actual augmented spaces. It is not a joint almost-sure statement on separately
chosen models, a supremum-over-time `qcur` estimate, a quenched selection, the
centered-`d_r` or cell-residual part of `qbrsum`, or a covariation limit.
The uniform face-field bound, mass and source-scale hypotheses, the scalar
scale series and `qtnorm` remain exactly the required statistical inputs.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceExact

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose

/-- **Physical-scale divergence-current tails with exact `hcur`.**

On every changing square cell, the actual arrow-weighted squared-field
current has its terminal second moment bounded by the proved coefficient-400
estimate. Thus neither `hInt` nor `hcur` remains an assumption of the
physical exceptional-probability theorem. The horizon is `2^n*m`, the datum
is `(e_i, sCell n • e_i)`, and the physical denominator is exactly
`physicalDyadicSpatialScale sbar n ^ 2`. -/
theorem summable_measureReal_tiledAnnealedDivergenceCurrent_exception_coordinateDatum_exact
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (i : Axis) (sCell : ℕ → ℝ) (C : ℝ)
    (hC : ∀ n (ω : Environment) (x : Lattice), |(G n).data.toFun ω x| ≤ C)
    (hsMass : ∀ n, max 1 (ν n)⁻¹ ≤ sCell n)
    (hsC : ∀ n, 2 * C ≤ sCell n)
    (sbar : ℝ → ℝ)
    (hsbar : ∀ n, 0 < sbar (Real.sqrt ((2 : ℝ) ^ n)))
    (hqtnorm : Tendsto (paperDyadicNormalizationRatio sCell sbar) atTop (𝓝 1))
    (start : Lattice) {m : ℝ} (hm : 0 ≤ m)
    (hscale : Summable (fun n => (N n : ℝ) ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n))
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n =>
      (tiledAugmentedQuenchedLaw D (squareRect (N n) (hN n)) start).real
        {q | ε < |tiledQuenchedDivergenceCurrentIntegral
          (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
          (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ)))
          q.1 start ((2 : ℝ) ^ n * m) q.2| /
            physicalDyadicSpatialScale sbar n ^ 2}) := by
  have hsCell : ∀ n, 0 < sCell n := by
    intro n
    exact zero_lt_one.trans_le ((le_max_left 1 (ν n)⁻¹).trans (hsMass n))
  apply summable_measureReal_tiledAnnealedDivergenceCurrent_exception_of_paperScale_terminalIntegrable
    D G (fun n => squareRect (N n) (hN n)) ν hν
    (fun n => coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ)))
    (fun n => (N n : ℝ)) sCell sbar 400 m hsCell hsbar hqtnorm start
    _ hscale hε
  exact dyadic_tiledDivergenceCurrent_hcur_coordinateDatum_backwardExact
    D G N hN ν hν i sCell C hC hsMass hsC start hm

end

end SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceExact
