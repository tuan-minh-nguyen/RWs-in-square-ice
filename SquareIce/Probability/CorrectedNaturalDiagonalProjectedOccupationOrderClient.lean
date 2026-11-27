/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalDiagonalProjectedOccupationOrder
import SquareIce.Probability.CorrectedNaturalProjectedHermitianCompensatorClient

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Nonzero diagonal clients of projected-occupation order

On the native diagonal zero-corrector environment the two corrected drifts are
`1` and `-1`.  The initial no-arrival stratum has positive quenched mass and
physical occupation one at time one.  Consequently the real-part mean of the
*projected Hermitian* diagonal occupation at time one is strictly positive.
A nondyadic conditional increment is also checked to be real and nonnegative.

These are finite-time consistency checks, not reconstruction, a bracket limit,
or the intended full-plane model theorem.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalDiagonalProjectedOccupationOrderClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedCurrentMartingaleClient
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensatorClient
open SquareIce.FullPlaneWalk.CorrectedNaturalDiagonalProjectedOccupationOrder

/-- The positive-mass initial stratum forces a strictly positive mean of the
actual projected diagonal at time one.  The same client retains both nonzero
drifts, exact initial vanishing and zero imaginary mean. -/
theorem diagonal_projectedCompensator_strictlyPositive_mean_client
    (i : Axis) (C : ℕ → Choice) (n : ℕ) (start : Lattice) (z : QuenchedSpace) :
    (continuousCorrectedDrift 0 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = 1 ∧
      continuousCorrectedDrift 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = -1) ∧
    jointNaturalHermitianOccupationProjection i i exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start 0 z = 0 ∧
    (0 < ∫ w, (jointNaturalHermitianOccupationProjection i i
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start 1 w).re
      ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start) ∧
    (∫ w, (jointNaturalHermitianOccupationProjection i i
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start 1 w).im
      ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start) = 0 := by
  let P := independentQuenchedLaw exitVisibilityDiagonalEnvironment start
  let O := fixedTimePhysicalBracketOccupation i exitVisibilityZeroObservable
    exitVisibilityDiagonalEnvironment start 1
  have hOne : ∀ᵐ w ∂P, w ∈ goodRealTimeStratum 1 0 → O w = 1 := by
    exact (diagonal_projectedCorrection_zero_and_occupation_initialStratum_one i start).2
  have hsubset : goodRealTimeStratum 1 0 ≤ᵐ[P] Function.support O := by
    filter_upwards [hOne] with w hw
    intro hwG
    change O w ≠ 0
    rw [hw hwG]
    norm_num
  have hgood : 0 < P (goodRealTimeStratum 1 0) :=
    pos_iff_ne_zero.mpr (diagonal_goodInitialStratum_ne_zero start)
  have hsupp : 0 < P (Function.support O) :=
    lt_of_lt_of_le hgood (measure_mono_ae hsubset)
  have hOint : Integrable O P :=
    integrable_fixedTimePhysicalBracketOccupation i exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start 1
  have hOpos : 0 < ∫ w, O w ∂P :=
    (integral_pos_iff_support_of_nonneg
      (fun w => fixedTimePhysicalBracketOccupation_nonneg i
        exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start 1 w)
      hOint).2 hsupp
  refine ⟨diagonal_zeroCorrector_drift_values C n start,
    jointNaturalHermitianOccupationProjection_zero i i exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start z, ?_,
    integral_im_jointNaturalHermitianOccupationProjection_self i
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start 1⟩
  rw [integral_re_jointNaturalHermitianOccupationProjection_self]
  exact hOpos

/-- A nondyadic ordered diagonal conditional increment on the actual nonzero-
drift environment is AE real and nonnegative. -/
theorem diagonal_projectedConditionalIncrement_real_nonneg_client
    (i : Axis) (start : Lattice) :
    let P := independentQuenchedLaw exitVisibilityDiagonalEnvironment start
    let N := jointCorrectedNaturalFiltration exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start
    ∀ᵐ z ∂P,
      0 ≤ (P[fun w =>
        jointNaturalHermitianOccupationProjection i i exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start (5 / 7 : ℝ≥0) w -
          jointNaturalHermitianOccupationProjection i i exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0) w |
        N (1 / 3 : ℝ≥0)] z).re ∧
      (P[fun w =>
        jointNaturalHermitianOccupationProjection i i exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start (5 / 7 : ℝ≥0) w -
          jointNaturalHermitianOccupationProjection i i exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0) w |
        N (1 / 3 : ℝ≥0)] z).im = 0 := by
  exact ae_condExp_occupationProjectionIncrement_self_real_nonneg i
    exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
    (by exact_mod_cast (show (1 / 3 : ℝ) ≤ 5 / 7 by norm_num) :
      (1 / 3 : ℝ≥0) ≤ 5 / 7)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalDiagonalProjectedOccupationOrderClient
