import SquareIce.Probability.CorrectedNaturalJointInitialVisibility

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Nonzero clients of joint initial visibility

Two good one-arrival paths with distinct first gaps have identical axis-zero
corrected pasts but different joint-path first-gap observations.  Separately,
on the exact positive-mass cylinder from the one-axis AE obstruction, both the
first gap and the south choice are recovered by the joint observation.  These
are concrete consequences, not a higher-prefix or null-completion theorem.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalJointInitialVisibilityClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLossClient
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalNullVisibilityObstruction
open SquareIce.FullPlaneWalk.CorrectedNaturalJointInitialVisibility

private lemma goodConstantGap {r : ℝ} (hr : 0 < r) :
    GoodRateTwoGaps (fun _ : ℕ => r) where
  positive _ := hr
  unbounded t := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / r)
    have hnr : t < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn
    refine ⟨n, ?_⟩
    simp only [arrivalTime, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    nlinarith

private lemma constantGap_mem_goodOne {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hrr : 1 < r + r) :
    ((fun _ : ℕ => r), verticalChoices false) ∈ goodRealTimeStratum 1 1 := by
  refine ⟨?_, goodConstantGap hr⟩
  have h : r ≤ (1 : ℝ) ∧ 1 < r + r := ⟨hr1, hrr⟩
  simpa [DeterministicTime.quenchedStraddle, SquareIce.PoissonRestart.straddleEvent,
    SquareIce.PoissonRestart.arrival, DeterministicTime.quenchedGap,
    Finset.sum_range_succ] using And.intro h.1 h.2

/-- A nonzero separation client: the old one-axis collision is resolved by the
measurable joint-path observation, whose recovered values are `2/3` and `3/4`. -/
theorem exists_oneAxisCollision_jointVisibility_separates (start : Lattice) :
    ∃ z w : QuenchedSpace,
      z ∈ goodRealTimeStratum 1 1 ∧ w ∈ goodRealTimeStratum 1 1 ∧
      correctedPastPath 0 diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start 1 z =
      correctedPastPath 0 diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start 1 w ∧
      jointInitialGapObservation start (jointCorrectedPastPath diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start 1 z) ≠
      jointInitialGapObservation start (jointCorrectedPastPath diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start 1 w) := by
  let z : QuenchedSpace := ((fun _ : ℕ => (2 / 3 : ℝ)), verticalChoices false)
  let w : QuenchedSpace := ((fun _ : ℕ => (3 / 4 : ℝ)), verticalChoices false)
  have hz : z ∈ goodRealTimeStratum 1 1 := by
    exact constantGap_mem_goodOne (by norm_num) (by norm_num) (by norm_num)
  have hw : w ∈ goodRealTimeStratum 1 1 := by
    exact constantGap_mem_goodOne (by norm_num) (by norm_num) (by norm_num)
  refine ⟨z, w, hz, hw, ?_, ?_⟩
  · rw [correctedPastPath_vertical_of_mem_goodRealTimeStratum_one start false z.1 hz,
      correctedPastPath_vertical_of_mem_goodRealTimeStratum_one start false w.1 hw]
  · rw [jointInitialGapObservation_eq_firstGap start hz,
      jointInitialGapObservation_eq_firstGap start hw]
    norm_num [z, w]

/-- The exact old cylinder retains its native nonzero mass, while the joint
factor recovers both coordinates of its strict first past on every good point. -/
theorem positiveMass_lostCylinder_jointInitialVisibility (start : Lattice) :
    independentQuenchedLaw exitVisibilityDiagonalEnvironment start
        (lostFirstGapCylinder (2 / 3 : ℝ) (3 / 4 : ℝ)) ≠ 0 ∧
      ∀ z ∈ lostFirstGapCylinder (2 / 3 : ℝ) (3 / 4 : ℝ),
        GoodRateTwoGaps z.1 →
        jointInitialGapObservation start (jointCorrectedPastPath diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start 1 z) = z.1 0 ∧
        jointInitialChoiceObservation start (jointCorrectedPastPath diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start 1 z) = verticalChoices false 0 := by
  constructor
  · exact measure_lostFirstGapCylinder_diagonal_ne_zero start (by norm_num) (by norm_num)
  · intro z hz hgood
    exact ⟨jointInitialGapObservation_of_mem_lostFirstGapCylinder start
        (by norm_num) hz hgood,
      jointInitialChoiceObservation_of_mem_lostFirstGapCylinder start
        (by norm_num) hz hgood⟩

end

end SquareIce.FullPlaneWalk.CorrectedNaturalJointInitialVisibilityClient
