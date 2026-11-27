/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalHermitianOccupationAdaptation
import SquareIce.Probability.CorrectedNaturalProjectedHermitianCompensatorClient
import SquareIce.Probability.CorrectedNaturalMixedPreStoppingClient
import SquareIce.Probability.CorrectedNaturalPrefixLossClient

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Concrete mixed-occupation clients

At the deterministic diagonal zero-corrector environment, the centred spatial
cross moment on the two outgoing choices is `1/4`.  It exactly cancels the
shared holding contribution `1/4 * 1 * (-1)`.  Hence the off-diagonal initial
mixed occupation is zero on a positive-mass stratum, although a raw off-
diagonal completed jump product is nonzero on an explicit fibre.

This is an actual finite-time cross-axis computation, not a reconstruction or
null-visibility construction.  The last theorem records that the all-time `R`
route cannot be supplied for the native nonconstant diagonal-arrow observable.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationAdaptationClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationRegularity
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensatorClient
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedPreStoppingClient
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLossClient
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationAdaptation

/-- The two outgoing spatial choice products average to `1/4`; no off-diagonal
independence or product-of-means formula is used. -/
theorem diagonal_initialCorrectedChoice_mul_conj_integral (start : Lattice) :
    (∫ c, initialCorrectedChoiceIncrement 0 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start c *
      conj (initialCorrectedChoiceIncrement 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start c)
      ∂(choicePMF exitVisibilityDiagonalEnvironment start).toMeasure) =
      ((1 / 4 : ℝ) : ℂ) := by
  rw [PMF.integral_eq_sum]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.sum_univ_two]
  norm_num [initialCorrectedChoiceIncrement, exitVisibilityZeroObservable,
    exitVisibilityDiagonalEnvironment, currentRate, currentForwardRate,
    currentBackwardRate, InfiniteVolume.arrow, SquareIce.arrowOfHeight,
    SquareIce.diagonalHeight, spatialJump, latticeCoordinate, InfiniteVolume.step,
    drift, complexEnvironmentGenerator, SquareIce.translate]
  norm_num [map_ofNat]

/-- Exact nonzero-model initial off-diagonal occupation: the spatial and
shared-holding covariances cancel to zero. -/
theorem diagonal_offDiagonal_initialStratumHermitianOccupation_zero (start : Lattice) :
    initialStratumHermitianOccupation 0 1 exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start 1 = 0 := by
  rw [initialStratumHermitianOccupation_eq,
    diagonal_initialCorrectedChoice_mul_conj_integral]
  have hd0 : drift 0 (translate start exitVisibilityDiagonalEnvironment) = 1 := by
    norm_num [drift, exitVisibilityDiagonalEnvironment, InfiniteVolume.arrow,
      SquareIce.arrowOfHeight, SquareIce.diagonalHeight, InfiniteVolume.step,
      SquareIce.translate]
  have hd1 : drift 1 (translate start exitVisibilityDiagonalEnvironment) = -1 := by
    norm_num [drift, exitVisibilityDiagonalEnvironment, InfiniteVolume.arrow,
      SquareIce.arrowOfHeight, SquareIce.diagonalHeight, InfiniteVolume.step,
      SquareIce.translate]
  norm_num [hd0, hd1, exitVisibilityZeroObservable, complexEnvironmentGenerator,
    map_ofNat]

/-- A positive-mass literal cross-axis client. The compensating initial mixed
occupation is zero, but a separately constructed raw jump product is nonzero;
zero does not arise by deleting the raw walk. Every path is also continuous
and locally of bounded variation. -/
theorem diagonal_offDiagonal_occupation_cancellation_nonzero_raw_client
    (start : Lattice) :
    independentQuenchedLaw exitVisibilityDiagonalEnvironment start
        (goodRealTimeStratum 1 0) ≠ 0 ∧
      (∀ z ∈ goodRealTimeStratum 1 0,
        fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start 1 z = 0) ∧
      (∃ z : QuenchedSpace,
        completedJumpRawProcess 0 exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start 1 z *
          conj (completedJumpRawProcess 1 exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start 1 z) ≠ 0) ∧
      (∀ z, Continuous (fun s : ℝ≥0 => fixedTimeHermitianOccupation 0 1
        exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start s z)) ∧
      (∀ z, LocallyBoundedVariationOn (fun s : ℝ≥0 =>
        fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start s z) Set.univ) := by
  refine ⟨diagonal_goodInitialStratum_ne_zero start, ?_,
    diagonalEnvironment_offDiagonal_rawWalk_product_ne_zero start,
    continuous_fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start,
    locallyBoundedVariationOn_fixedTimeHermitianOccupation 0 1
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start⟩
  intro z hz
  rw [fixedTimeHermitianOccupation_eq_strictPrefix_of_mem_goodStratum
    0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start hz,
    strictPrefixHermitianOccupation_zero,
    diagonal_offDiagonal_initialStratumHermitianOccupation_zero]

/-- On the native nonconstant diagonal-arrow observable, the literal all-time
prefix reconstruction used by the general package is genuinely unavailable.
This is a limitation of the input route, not a counterexample to continuity,
local bounded variation or the fixed-time projected compensator. -/
theorem diagonalArrow_allTime_reconstruction_unavailable (start : Lattice) :
    (∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction 0 diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start s) → False :=
  no_allTime_prefixReconstruction_diagonalArrow start

end

end SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationAdaptationClient
