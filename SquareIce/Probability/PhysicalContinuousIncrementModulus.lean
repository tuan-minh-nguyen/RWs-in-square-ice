import SquareIce.Probability.NaturalPhysicalOccupationCandidate

set_option maxHeartbeats 1000000

/-!
# Lag-sensitive continuous corrected-path corridor bounds

The terminal second-moment envelope bounds an increment by the absolute
terminal time.  This module uses the full two-time physical identity instead.
The occupied-bracket increment is bounded by the completed-jump energy cap
times the actual lag, while the current-density and unfinished self/cross
residues at both endpoints remain explicit.  Solving no terms away, this gives
an unconditional lag-sensitive numerator for the existing all-time dyadic
Doob corridor of the genuine corrected vector path.

These are deterministic-endpoint corridor estimates.  They do not take a
supremum over stopping times, establish an Aldous modulus or `J₁` tightness,
remove the spatial corrector, or prove `qip` or `MainMomentStatement`.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.PhysicalContinuousIncrementModulus

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.JointHermitianCovariation
open SquareIce.FullPlaneWalk.PhysicalSecondMomentEnvelope
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate

/-- The completed first-arrival second moment is bounded by twice the
terminal corrected envelope plus twice the common unfinished-correction cap. -/
noncomputable def completedSecondMomentEnvelope
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : ℝ :=
  2 * correctedCoordinateSecondMomentEnvelope i F ω start s +
    2 * unfinishedJumpL2Bound F

/-- Absolute-residue budget at one positive time.  The square root is kept:
this is the actual self/cross unfinished correction, not a residual-vanishing
assertion. -/
noncomputable def unfinishedResidueBudget
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : ℝ :=
  unfinishedJumpL2Bound F + 2 * Real.sqrt
    (completedSecondMomentEnvelope i F ω start s * unfinishedJumpL2Bound F)

/-- Lag-sensitive coordinate numerator.  The first two terms are occupied
physical energy over the lag and the right outgoing-current contribution;
the last two are the endpoint unfinished-residue budgets. -/
noncomputable def correctedCoordinateIncrementLagEnvelope
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (r t : ℝ≥0) : ℝ :=
  2 * completedJumpEnergyCap i F ω start * ((t : ℝ) - (r : ℝ)) +
    completedJumpEnergyCap i F ω start +
    unfinishedResidueBudget i F ω start t +
    unfinishedResidueBudget i F ω start r

/-- Purely arithmetic step separating the lag term from the two retained
unfinished residues. -/
theorem increment_secondMoment_le_of_physical_decomposition
    {I Or Ot dr dt Rr Rt E Bt Br lag : ℝ}
    (hid : I = (Ot + (1 / 2 : ℝ) * dt + Rt) -
      (Or + (1 / 2 : ℝ) * dr + Rr))
    (hO : Ot - Or ≤ 2 * E * lag) (hdr : 0 ≤ dr) (hdt : dt ≤ 2 * E)
    (hRt : |Rt| ≤ Bt) (hRr : |Rr| ≤ Br) :
    I ≤ 2 * E * lag + E + Bt + Br := by
  have ht := le_abs_self Rt
  have hr := neg_le_abs Rr
  nlinarith

/-- Integrated physical occupation over an ordered interval has the explicit
energy-cap lag bound. -/
theorem integral_occupation_sub_le_two_energyCap_mul
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r t : ℝ≥0} (hrt : r ≤ t) :
    (∫ z, fixedTimePhysicalBracketOccupation i F ω start t z
      ∂independentQuenchedLaw ω start) -
    (∫ z, fixedTimePhysicalBracketOccupation i F ω start r z
      ∂independentQuenchedLaw ω start) ≤
    2 * completedJumpEnergyCap i F ω start * ((t : ℝ) - (r : ℝ)) := by
  let P := independentQuenchedLaw ω start
  have ht := integrable_fixedTimePhysicalBracketOccupation i F ω start t
  have hr := integrable_fixedTimePhysicalBracketOccupation i F ω start r
  calc
    (∫ z, fixedTimePhysicalBracketOccupation i F ω start t z ∂P) -
        (∫ z, fixedTimePhysicalBracketOccupation i F ω start r z ∂P) =
      ∫ z, (fixedTimePhysicalBracketOccupation i F ω start t z -
        fixedTimePhysicalBracketOccupation i F ω start r z) ∂P :=
      (integral_sub ht hr).symm
    _ ≤ ∫ _z, 2 * completedJumpEnergyCap i F ω start *
        ((t : ℝ) - (r : ℝ)) ∂P := by
      apply integral_mono (ht.sub hr) (integrable_const _)
      intro z
      exact fixedTimePhysicalBracketOccupation_sub_le_two_energyCap_mul
        i F ω start hrt z
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

/-- The outgoing current density is nonnegative in expectation and has the
proved pointwise energy cap under integration. -/
theorem integral_realizedPhysicalJumpBracketDensity_le_two_energyCap
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    (∫ z, realizedPhysicalJumpBracketDensity i F ω start s z
      ∂independentQuenchedLaw ω start) ≤
      2 * completedJumpEnergyCap i F ω start := by
  let P := independentQuenchedLaw ω start
  let E := completedJumpEnergyCap i F ω start
  have hd : Integrable (realizedPhysicalJumpBracketDensity i F ω start s) P := by
    apply Integrable.of_bound
      (measurable_realizedPhysicalJumpBracketDensity i F ω start s).aestronglyMeasurable
      (2 * E)
    filter_upwards with z
    exact norm_realizedPhysicalJumpBracketDensity_le i F ω start s z
  calc
    (∫ z, realizedPhysicalJumpBracketDensity i F ω start s z ∂P) ≤
        ∫ _z, 2 * E ∂P := by
      apply integral_mono hd (integrable_const _)
      intro z
      rw [← Real.norm_of_nonneg
        (realizedPhysicalJumpBracketDensity_nonneg i F ω start s z)]
      exact norm_realizedPhysicalJumpBracketDensity_le i F ω start s z
    _ = 2 * E := by rw [integral_const, probReal_univ, one_smul]

/-- The completed-arrival moment entering the residue estimate has an explicit
model-derived envelope at every positive time. -/
theorem integral_normSq_firstArrival_le_completedSecondMomentEnvelope
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, Complex.normSq (stoppedValue (completedJumpRawProcess i F ω start)
      (firstArrivalAfter (s : ℝ)) z) ∂independentQuenchedLaw ω start) ≤
    completedSecondMomentEnvelope i F ω start s := by
  have h := integral_normSq_firstArrival_le_two_add_two_unfinishedBound i F ω start hs
  have ht := correctedTerminalSecondMoment_le_coordinateEnvelope i F ω start hs
  unfold completedSecondMomentEnvelope correctedTerminalSecondMoment at *
  linarith

/-- Both sign and magnitude of the endpoint self/cross residue are retained. -/
theorem abs_integral_unfinishedResidue_le_unfinishedResidueBudget
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    |∫ z, unfinishedSecondMomentResidue
      (stoppedValue (completedJumpRawProcess i F ω start)
        (firstArrivalAfter (s : ℝ)) z)
      (realizedUnfinishedCorrection i F ω start s z)
      ∂independentQuenchedLaw ω start| ≤
    unfinishedResidueBudget i F ω start s := by
  let P := independentQuenchedLaw ω start
  let M := ∫ z, Complex.normSq (stoppedValue (completedJumpRawProcess i F ω start)
    (firstArrivalAfter (s : ℝ)) z) ∂P
  let C := unfinishedJumpL2Bound F
  let B := completedSecondMomentEnvelope i F ω start s
  have hbase := abs_integral_unfinishedResidue_le i F ω start hs
  have hM : M ≤ B := integral_normSq_firstArrival_le_completedSecondMomentEnvelope
    i F ω start hs
  have hC : 0 ≤ C := unfinishedJumpL2Bound_nonneg F
  have hprod : M * C ≤ B * C := mul_le_mul_of_nonneg_right hM hC
  have hsqrt : Real.sqrt (M * C) ≤ Real.sqrt (B * C) := Real.sqrt_le_sqrt hprod
  unfold unfinishedResidueBudget
  exact hbase.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hsqrt (show (0 : ℝ) ≤ 2 by norm_num)) C)

/-- **Unconditional lag-sensitive second moment of the actual corrected
coordinate increment.**  The main occupied-energy term is linear in `t-r`,
not in the absolute terminal time. -/
theorem integral_normSq_realizedCorrectedIncrement_le_coordinateLagEnvelope
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r t : ℝ≥0} (hr : 0 < r) (hrt : r ≤ t) :
    (∫ z, Complex.normSq (realizedCorrectedVectorIncrement F ω start r t z i)
      ∂independentQuenchedLaw ω start) ≤
    correctedCoordinateIncrementLagEnvelope i F ω start r t := by
  let P := independentQuenchedLaw ω start
  let I := ∫ z, Complex.normSq (realizedCorrectedVectorIncrement F ω start r t z i) ∂P
  let O := fun s => ∫ z, fixedTimePhysicalBracketOccupation i F ω start s z ∂P
  let d := fun s => ∫ z, realizedPhysicalJumpBracketDensity i F ω start s z ∂P
  let R := fun s : ℝ≥0 => ∫ z, unfinishedSecondMomentResidue
    (stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) z)
    (realizedUnfinishedCorrection i F ω start s z) ∂P
  have hid : I = (O t + (1 / 2 : ℝ) * d t + R t) -
      (O r + (1 / 2 : ℝ) * d r + R r) :=
    integral_normSq_realizedCorrectedIncrement_eq_occupation_density_residue_sub
      i F ω start hr hrt
  have hO : O t - O r ≤ 2 * completedJumpEnergyCap i F ω start *
      ((t : ℝ) - (r : ℝ)) := integral_occupation_sub_le_two_energyCap_mul
    i F ω start hrt
  have hdr : 0 ≤ d r := integral_nonneg fun z =>
    realizedPhysicalJumpBracketDensity_nonneg i F ω start r z
  have hdt : d t ≤ 2 * completedJumpEnergyCap i F ω start :=
    integral_realizedPhysicalJumpBracketDensity_le_two_energyCap i F ω start t
  have ht : 0 < t := hr.trans_le hrt
  have hRt : |R t| ≤ unfinishedResidueBudget i F ω start t :=
    abs_integral_unfinishedResidue_le_unfinishedResidueBudget i F ω start ht
  have hRr : |R r| ≤ unfinishedResidueBudget i F ω start r :=
    abs_integral_unfinishedResidue_le_unfinishedResidueBudget i F ω start hr
  exact increment_secondMoment_le_of_physical_decomposition hid hO hdr hdt hRt hRr

/-- Vector sum of the two coordinate lag envelopes. -/
noncomputable def correctedVectorIncrementLagEnvelope
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (r t : ℝ≥0) : ℝ :=
  ∑ i : Axis, correctedCoordinateIncrementLagEnvelope i F ω start r t

private lemma integral_normSq_vectorIncrement_eq_sum_lag
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (r t : ℝ≥0) :
    (∫ z, ‖realizedCorrectedVectorIncrement F ω start r t z‖ ^ 2
      ∂independentQuenchedLaw ω start) =
    ∑ i : Axis, ∫ z, Complex.normSq
      (realizedCorrectedVectorIncrement F ω start r t z i)
      ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  have hi (i : Axis) : Integrable (fun z => Complex.normSq
      (realizedCorrectedVectorIncrement F ω start r t z i)) P := by
    have h := (memLp_realizedCorrectedIncrement_two i F ω start r t).integrable_norm_pow
      (by norm_num)
    simpa only [Complex.normSq_eq_norm_sq] using h
  calc
    _ = ∫ z, ∑ i : Axis, Complex.normSq
        (realizedCorrectedVectorIncrement F ω start r t z i) ∂P := by
      apply integral_congr_ae
      filter_upwards with z
      exact norm_sq_realizedCorrectedVectorIncrement_eq_sum F ω start r t z
    _ = _ := integral_finsetSum _ (fun i _hi => hi i)

/-- Two-axis lag-sensitive second moment, with no independence or common
coordinate energy-cap assumption. -/
theorem integral_normSq_realizedCorrectedVectorIncrement_le_vectorLagEnvelope
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r t : ℝ≥0} (hr : 0 < r) (hrt : r ≤ t) :
    (∫ z, ‖realizedCorrectedVectorIncrement F ω start r t z‖ ^ 2
      ∂independentQuenchedLaw ω start) ≤
    correctedVectorIncrementLagEnvelope F ω start r t := by
  rw [integral_normSq_vectorIncrement_eq_sum_lag]
  unfold correctedVectorIncrementLagEnvelope
  exact Finset.sum_le_sum fun i _hi =>
    integral_normSq_realizedCorrectedIncrement_le_coordinateLagEnvelope
      i F ω start hr hrt

/-- **All-time continuous-path corridor with lag-sensitive model numerator.**
The event quantifies over every real time `u ∈ [r,t]`, not a grid. -/
theorem measureReal_correctedIntervalCrossing_le_vectorLagEnvelope
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r t : ℝ≥0} (hr : 0 < r) (hrt : r ≤ t) (ε : ℝ≥0) (hε : 0 < ε) :
    (independentQuenchedLaw ω start).real
      (ContinuousTimeMaximal.correctedIntervalCrossing F ω start r t (ε : ℝ)) ≤
      correctedVectorIncrementLagEnvelope F ω start r t / (ε : ℝ) := by
  calc
    _ ≤ (∫ z, ‖realizedCorrectedVectorIncrement F ω start r t z‖ ^ 2
        ∂independentQuenchedLaw ω start) / (ε : ℝ) :=
      ContinuousTimeMaximal.measureReal_correctedIntervalCrossing_le
        F ω start hrt ε hε
    _ ≤ correctedVectorIncrementLagEnvelope F ω start r t / (ε : ℝ) :=
      div_le_div_of_nonneg_right
        (integral_normSq_realizedCorrectedVectorIncrement_le_vectorLagEnvelope
          F ω start hr hrt) (by exact_mod_cast hε.le)

/-- Faithful amplitude normalization of the same continuous corridor bound. -/
theorem measureReal_normalizedCorrectedIntervalCrossing_le_vectorLagEnvelope
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r t : ℝ≥0} (hr : 0 < r) (hrt : r ≤ t) {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) :
    (independentQuenchedLaw ω start).real {z | ∃ u : ℝ≥0, r ≤ u ∧ u ≤ t ∧
      ε < ‖realizedCorrectedVectorIncrement F ω start r u z‖ ^ 2 / a ^ 2} ≤
      correctedVectorIncrementLagEnvelope F ω start r t / (ε * a ^ 2) := by
  calc
    _ ≤ (∫ z, ‖realizedCorrectedVectorIncrement F ω start r t z‖ ^ 2
        ∂independentQuenchedLaw ω start) / (ε * a ^ 2) :=
      ContinuousTimeMaximal.measureReal_normalizedCorrectedIntervalCrossing_le
        F ω start hrt ha hε
    _ ≤ correctedVectorIncrementLagEnvelope F ω start r t / (ε * a ^ 2) :=
      div_le_div_of_nonneg_right
        (integral_normSq_realizedCorrectedVectorIncrement_le_vectorLagEnvelope
          F ω start hr hrt) (mul_nonneg hε.le (sq_nonneg a))

end

end SquareIce.FullPlaneWalk.PhysicalContinuousIncrementModulus
