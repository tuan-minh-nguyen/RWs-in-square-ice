/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Native square-ice client of the reverse-filtration maximal estimate

The current is the literal `tiledArrowWeightedOriginCurrent`; no scalar test
process or arbitrary adjoint law is introduced.  The one-arrival evaluation
also records the nonconstant completed innovation carried by the maximum.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardReverseFiltrationMaximalClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2ActualBracketMaximal
open SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal

/-- On a one-arrival horizon the nonzero value is the exact completed backward
innovation, including its current-dependent jump and holding duration. -/
theorem qfbFiniteCompletedResidualOnPrefix_one {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (w : ClockPrefix 0 × ((Fin (0 + 2) → Environment × GridOffset U) ×
      (Fin (0 + 1) → Choice))) :
    qfbFiniteCompletedResidualOnPrefix V w 1 =
      qfbBackwardCompletedInnovation U V (w.2.1 0) (w.1.1 0, w.2.2 0) := by
  rw [qfbBackwardCompletedInnovation_eq_jump_sub]
  simp [qfbFiniteCompletedResidualOnPrefix]

/-- Literal native square-ice completed-arrival maximal estimate on the
original annealed positive-count stratum. -/
theorem lintegral_tiledOriginalReversedCompletedMaxSqENN_count_succ_le
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (start : Lattice) (k : ℕ) (T : ℝ) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k + 1},
      qfbOriginalReversedCompletedMaxSqENN
        (tiledArrowWeightedOriginCurrent G U ν hν P) start k T q
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    ∫⁻ a, ENNReal.ofReal (4 * ∫ z, qfbBackwardCumulativeBracket U
      (tiledArrowWeightedOriginCurrent G U ν hν P) a 0 (k + 1) z
      ∂qfbAdjointClockSkeletonLaw U a 0) ∂jointLaw D U := by
  let B := Classical.choose
    (exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P)
  have hB : ∀ i a, |tiledArrowWeightedOriginCurrent G U ν hν P i a| ≤ B := by
    simpa only [Real.norm_eq_abs] using Classical.choose_spec
      (exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P)
  exact lintegral_originalReversedCompletedMaxSqENN_count_succ_le
    D U (tiledArrowWeightedOriginCurrent G U ν hν P)
    (measurable_tiledArrowWeightedOriginCurrent G U ν hν P) hB start k T

end

end SquareIce.Probability.OriginalBackwardReverseFiltrationMaximalClient
