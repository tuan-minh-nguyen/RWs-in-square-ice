/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalProjectedOccupationMoments
import SquareIce.Probability.CorrectedNaturalProjectedHermitianCompensatorClient

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Native client of projected-occupation moment control

The actual diagonal zero-corrector environment has nonzero drifts `1` and
`-1`. On that environment, the genuinely off-diagonal projected occupation at
a nondyadic deterministic time is in both `L²` and `L∞`, and the entire
off-diagonal projected family up to time `5/7` is uniformly integrable in
`L²`. These conclusions use no reconstruction, null-visibility, càdlàg, or
mesh-convergence premise.

This is a fixed-time moment client, not an intended-law or bracket-limit
client.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalProjectedOccupationMomentsClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensatorClient
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedOccupationMoments

/-- Nonzero-drift, genuinely off-diagonal fixed-time and bounded-horizon
moment control on the native quenched law. -/
theorem diagonal_offDiagonal_projectedOccupation_moment_client
    (C : ℕ → Choice) (n : ℕ) (start : Lattice) :
    (continuousCorrectedDrift 0 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = 1 ∧
      continuousCorrectedDrift 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = -1) ∧
    MemLp (jointNaturalHermitianOccupationProjection 0 1
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
      (1 / 3 : ℝ≥0)) 2
      (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) ∧
    MemLp (jointNaturalHermitianOccupationProjection 0 1
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
      (1 / 3 : ℝ≥0)) ∞
      (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) ∧
    UniformIntegrable
      (fun t : {t : ℝ≥0 // t ≤ (5 / 7 : ℝ≥0)} =>
        jointNaturalHermitianOccupationProjection 0 1
          exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start t.1) 2
      (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) := by
  refine ⟨diagonal_zeroCorrector_drift_values C n start, ?_, ?_, ?_⟩
  · exact memLp_jointNaturalHermitianOccupationProjection 2 0 1
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
      (1 / 3 : ℝ≥0)
  · exact memLp_jointNaturalHermitianOccupationProjection ∞ 0 1
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
      (1 / 3 : ℝ≥0)
  · exact uniformIntegrable_jointNaturalHermitianOccupationProjection_bounded
      (by norm_num) (by norm_num) 0 1 exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start (5 / 7 : ℝ≥0)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalProjectedOccupationMomentsClient
