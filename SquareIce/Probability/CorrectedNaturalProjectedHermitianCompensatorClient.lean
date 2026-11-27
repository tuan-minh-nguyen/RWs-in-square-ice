/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalProjectedHermitianCompensator
import SquareIce.Probability.CorrectedNaturalHermitianOccupationRegularityClient
import SquareIce.Probability.CorrectedNaturalRawExitVisibilityClient

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Concrete clients of all-count projected Hermitian compensation

The native diagonal zero-corrector environment has a nonconstant raw walk and
nonzero drifts `1` and `-1`. Its initial no-arrival stratum has positive actual
quenched mass, and the diagonal physical occupation there is one. The new
projected mixed compensator, ordered increment law and normalized finite-grid
identity are instantiated off-diagonal without supplying occupation
adaptedness, reconstruction or null visibility.

These clients test actual process laws and a positive-mass event. They do not
construct the intended full-plane model or prove a bracket limit.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensatorClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationRegularityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.FiniteGridMaximal

/-- The initial no-arrival good stratum has nonzero actual quenched mass. -/
theorem diagonal_goodInitialStratum_ne_zero (start : Lattice) :
    independentQuenchedLaw exitVisibilityDiagonalEnvironment start
      (goodRealTimeStratum 1 0) ≠ 0 := by
  rw [(goodRealTimeStratum_ae_eq_straddle
    exitVisibilityDiagonalEnvironment start 1 0).measure_eq]
  exact DeterministicTime.quenchedStraddle_ne_zero
    exitVisibilityDiagonalEnvironment start (by norm_num) 0

/-- A positive-mass event on which the literal diagonal occupation is one. -/
theorem diagonal_initialOccupation_one_on_positiveMass_stratum
    (i : Axis) (start : Lattice) :
    independentQuenchedLaw exitVisibilityDiagonalEnvironment start
        (goodRealTimeStratum 1 0) ≠ 0 ∧
      ∀ᵐ z ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start,
        z ∈ goodRealTimeStratum 1 0 →
          fixedTimeHermitianOccupation i i exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start 1 z = 1 := by
  exact ⟨diagonal_goodInitialStratum_ne_zero start,
    diagonal_mixedOccupation_initialStratum_one i start⟩

/-- Fully concrete nonzero-drift off-diagonal projected compensator. No
adaptedness premise is supplied for the literal mixed occupation. -/
theorem diagonal_offDiagonal_projectedCompensator_client
    (C : ℕ → Choice) (n : ℕ) (start : Lattice) :
    (continuousCorrectedDrift 0 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = 1 ∧
      continuousCorrectedDrift 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = -1) ∧
    Martingale (fun (t : ℝ≥0) z =>
      realizedCorrectedVectorProcess exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start t z 0 *
        conj (realizedCorrectedVectorProcess exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start t z 1) -
      jointNaturalHermitianOccupationProjection 0 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start t z)
      (jointCorrectedNaturalFiltration exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start)
      (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) ∧
    Integrable (jointNaturalHermitianOccupationProjection 0 1
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
      (5 / 7 : ℝ≥0)) (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) := by
  exact ⟨diagonal_zeroCorrector_drift_values C n start,
    martingale_hermitianProduct_sub_occupationProjection 0 1
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start,
    integrable_jointNaturalHermitianOccupationProjection 0 1
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
      (5 / 7 : ℝ≥0)⟩

/-- Ordered nondyadic off-diagonal increments have the literal conditional
physical-occupation law on the genuine joint-natural past. -/
theorem diagonal_offDiagonal_conditionalIncrement_client (start : Lattice) :
    let P := independentQuenchedLaw exitVisibilityDiagonalEnvironment start
    let N := jointCorrectedNaturalFiltration exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start
    P[fun z => realizedCorrectedVectorIncrement exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0) (5 / 7 : ℝ≥0) z 0 *
      conj (realizedCorrectedVectorIncrement exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0) (5 / 7 : ℝ≥0) z 1) |
      N (1 / 3 : ℝ≥0)] =ᵐ[P]
    P[fun z => fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start (5 / 7 : ℝ≥0) z -
      fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0) z |
      N (1 / 3 : ℝ≥0)] := by
  exact condExp_hermitianIncrement_eq_condExp_occupationIncrement_of_all_count
    0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
    (by exact_mod_cast (show (1 / 3 : ℝ) ≤ 5 / 7 by norm_num) :
      (1 / 3 : ℝ≥0) ≤ 5 / 7)

/-- Explicit normalized off-diagonal one-step grid at scale two. The statement
has no adaptedness, reconstruction or null-visibility hypothesis. -/
theorem diagonal_offDiagonal_normalizedGrid_client (start : Lattice) :
    normalizedContinuousWindowGridCovariation 2 0 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0) (1 / 5 : ℝ≥0) 1 =ᵐ[
      independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
      fun z => ∑ k ∈ Finset.range 1, ((2 : ℝ) ^ 2)⁻¹ •
        (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[fun w =>
          fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start
              (correctedGridTime (1 / 3 : ℝ≥0) (1 / 5 : ℝ≥0) (k + 1)) w -
            fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start
              (correctedGridTime (1 / 3 : ℝ≥0) (1 / 5 : ℝ≥0) k) w |
          jointCorrectedNaturalFiltration exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start
            (correctedGridTime (1 / 3 : ℝ≥0) (1 / 5 : ℝ≥0) k)] z := by
  exact normalizedContinuousWindowGridCovariation_eq_sum_condExp_occupation_of_all_count
    2 0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
    (1 / 3 : ℝ≥0) (1 / 5 : ℝ≥0) 1

end

end SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensatorClient
