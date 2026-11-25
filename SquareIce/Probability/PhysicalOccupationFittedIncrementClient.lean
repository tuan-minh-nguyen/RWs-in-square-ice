/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.PhysicalOccupationFittedIncrement

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Initial-defect client for fitted occupation increments

On the good clock event, the first-arrival index at time zero is one and the
unfinished correction is the negative completed value. The unfinished
self/cross residue is therefore exactly the negative square of that completed
value. The remaining current occupation is not zero and is retained.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.PhysicalOccupationFittedIncrementClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.PhysicalOccupationFittedIncrement

/-- Exact initial defect: positive remaining current occupation minus the
first completed value's squared norm. -/
theorem physicalCurrentResidueCorrection_zero_ae_eq_current_sub_normSq
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    physicalCurrentResidueCorrection i F ω start 0 =ᵐ[independentQuenchedLaw ω start]
      fun z => currentJumpPhysicalBracketOccupation i F ω start 0 z -
        Complex.normSq (completedJumpRawProcess i F ω start 1 z) := by
  filter_upwards [ae_goodRateTwoGaps_independentQuenchedLaw ω start] with z hg
  have hgood : SquareIce.FullPlaneWalk.ArrivalCount.GoodPath canonicalGap z.1 :=
    ClockBridge.goodPathOfGoodRateTwoGaps z.1 hg
  have hcount : count canonicalGap 0 z.1 = 0 :=
    SquareIce.FullPlaneWalk.ArrivalCount.arrivalNCardNN_zero canonicalGap z.1 hgood
  have hk : z ∈ quenchedStraddle ((0 : ℝ≥0) : ℝ)
      ((goodJumpClock z.1 hg).count ((0 : ℝ≥0) : ℝ)) :=
    mem_quenchedStraddle_count z hg (by positivity)
  have hc : (goodJumpClock z.1 hg).count ((0 : ℝ≥0) : ℝ) = 0 := by
    rw [← ClockBridge.canonical_count_eq_goodJumpClock_count z.1 hg 0, hcount]
  rw [hc] at hk
  have hstop : stoppedValue (completedJumpRawProcess i F ω start)
      (firstArrivalAfter ((0 : ℝ≥0) : ℝ)) z = completedJumpRawProcess i F ω start 1 z := by
    simpa using stoppedValue_completedJumpRawProcess_straddle z hg i F ω start hk
  unfold physicalCurrentResidueCorrection unfinishedSecondMomentResidue
  rw [hstop, realizedUnfinishedCorrection_zero_eq_neg_completed_of_good z hg]
  simp only [Complex.normSq_neg, map_neg, mul_neg, Complex.mul_conj, Complex.neg_re,
    Complex.ofReal_re]
  ring

/-- The normalized fitted identity at initial time, with the complete initial
current/self/cross calculation substituted. No initial defect is discarded. -/
theorem condExp_const_mul_normSq_realizedCorrectedIncrement_zero_eq_fitted
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (Y : ℝ≥0 → QuenchedSpace → ℝ)
    (hYadapt : StronglyAdapted (correctedNaturalFiltration i F ω start) Y)
    (hYversion : ∀ u, Y u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (t : ℝ≥0) (c : ℝ) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    let D := realizedCorrectedVectorIncrement F ω start
    let C := physicalCurrentResidueCorrection i F ω start
    P[fun z => c * Complex.normSq (D 0 t z i) | N 0] =ᵐ[P]
      fun z => c * (P[Y t | N 0] z - Y 0 z + P[C t | N 0] z -
        P[fun w => currentJumpPhysicalBracketOccupation i F ω start 0 w -
          Complex.normSq (completedJumpRawProcess i F ω start 1 w) | N 0] z) := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  have hmain := condExp_const_mul_normSq_realizedCorrectedIncrement_eq_occupationVersion_add_defect
    i F ω start Y hYadapt hYversion (show (0 : ℝ≥0) ≤ t from bot_le) c
  have hzero := condExp_congr_ae (m := N 0)
    (physicalCurrentResidueCorrection_zero_ae_eq_current_sub_normSq i F ω start)
  filter_upwards [hmain, hzero] with z hz hzeroz
  rw [hz, hzeroz]

end

end SquareIce.FullPlaneWalk.PhysicalOccupationFittedIncrementClient
