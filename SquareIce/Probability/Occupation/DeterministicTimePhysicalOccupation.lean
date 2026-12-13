import SquareIce.Probability.Occupation.PhysicalOccupationBracket
import SquareIce.Probability.Martingale.ContinuousCorrectedNaturalFiltration

set_option maxHeartbeats 3200000

/-!
# Physical occupation up to a deterministic time

The next-arrival occupation is split into the literal Lebesgue occupation up
to the deterministic time and the occupation of the remaining part of the
current holding interval.  On a good clock the latter is the exponential
overshoot times the outgoing physical jump energy.  The fixed-time expression
retains the arrival bracket, the completed-holding defect and the age term.

The resulting integrated second-moment identity still contains the original
unfinished self/cross residue.  It is not a normalized-bracket martingale or a
continuous two-time martingale theorem.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

/-- The actual physical occupation on the deterministic interval `[0,s]`. -/
noncomputable def fixedTimePhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : RateTwoClockSpace × (ℕ → Choice)) : ℝ :=
  ∫ u in (0 : ℝ)..(s : ℝ), physicalJumpBracketDensity i F ω start
    ((realizedJumpClock z.1).count u) z

/-- The actual remaining occupation, from `s` to the next arrival. -/
noncomputable def currentJumpPhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : RateTwoClockSpace × (ℕ → Choice)) : ℝ :=
  ∫ u in (s : ℝ)..(realizedJumpClock z.1).jumpTime
      ((realizedJumpClock z.1).count (s : ℝ)),
    physicalJumpBracketDensity i F ω start ((realizedJumpClock z.1).count u) z

/-- On any nonexplosive clock, the unfinished occupation is the remaining
current-jump time times its outgoing physical energy. -/
theorem integral_physicalJumpBracketDensity_remaining
    (clock : JumpClock) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : (ℕ → ℝ) × (ℕ → Choice)) (s : ℝ) :
    (∫ u in s..clock.jumpTime (clock.count s),
      physicalJumpBracketDensity i F ω start (clock.count u) z) =
    (clock.jumpTime (clock.count s) - s) *
      physicalJumpBracketDensity i F ω start (clock.count s) z := by
  calc
    _ = ∫ _u in s..clock.jumpTime (clock.count s),
        physicalJumpBracketDensity i F ω start (clock.count s) z := by
      apply intervalIntegral.integral_congr_Ioo_of_le (clock.lt_jumpTime_count s).le
      intro u hu
      have hc : clock.count u = clock.count s := by
        apply le_antisymm
        · exact clock.count_le_of_lt hu.2
        · exact clock.monotone_count hu.1.le
      change physicalJumpBracketDensity i F ω start (clock.count u) z = _
      rw [hc]
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

/-- Deterministic fixed-time occupation in its explicit completed-bracket,
centered-holding and current-age form. -/
theorem fixedTimePhysicalBracketOccupation_eq_explicit
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : RateTwoClockSpace × (ℕ → Choice)) :
    fixedTimePhysicalBracketOccupation i F ω start s z =
      completedJumpCumulativeBracket i F ω start
        ((realizedJumpClock z.1).count (s : ℝ)) z +
      completedHoldingBracketDefect (realizedJumpClock z.1) i F ω start
        ((realizedJumpClock z.1).count (s : ℝ)) z +
      ((s : ℝ) - ∑ k ∈ Finset.range ((realizedJumpClock z.1).count (s : ℝ)),
        realizedHoldingTime z.1 k) *
        physicalJumpBracketDensity i F ω start
          ((realizedJumpClock z.1).count (s : ℝ)) z := by
  unfold fixedTimePhysicalBracketOccupation
  rw [integral_physicalJumpBracketDensity]
  congr 1
  rw [jumpClock_holdingStart_eq_sum_holdingTime]
  rfl

/-- On a good fixed-time straddle, the remaining occupation is exactly the
quenched exponential overshoot times the physical density on that stratum. -/
theorem currentJumpPhysicalBracketOccupation_eq_overshoot_straddle
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {k : ℕ} (hk : z ∈ quenchedStraddle (s : ℝ) k) :
    currentJumpPhysicalBracketOccupation i F ω start s z =
      quenchedOvershoot (s : ℝ) k z * physicalJumpBracketDensity i F ω start k z := by
  have hcount := goodJumpClock_count_eq_of_quenchedStraddle z hg hk
  unfold currentJumpPhysicalBracketOccupation
  rw [realizedJumpClock_of_good z.1 hg,
    integral_physicalJumpBracketDensity_remaining, hcount]
  rfl

/-- The next-arrival occupation splits into fixed-time occupation and the
remaining current-jump occupation.  No holding or overshoot term is discarded. -/
theorem firstArrivalPhysicalBracketOccupation_eq_fixed_add_current_of_good
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    firstArrivalPhysicalBracketOccupation i F ω start (s : ℝ) z =
      fixedTimePhysicalBracketOccupation i F ω start s z +
        currentJumpPhysicalBracketOccupation i F ω start s z := by
  let c := goodJumpClock z.1 hg
  let k := c.count (s : ℝ)
  have hk : z ∈ quenchedStraddle (s : ℝ) k :=
    mem_quenchedStraddle_count z hg s.coe_nonneg
  rw [firstArrivalPhysicalBracketOccupation_eq_good_straddle z hg i F ω start hk]
  unfold fixedTimePhysicalBracketOccupation currentJumpPhysicalBracketOccupation
  rw [realizedJumpClock_of_good z.1 hg]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable_subordinate
      (fun n => physicalJumpBracketDensity i F ω start n z) 0 (s : ℝ))
    (c.intervalIntegrable_subordinate
      (fun n => physicalJumpBracketDensity i F ω start n z) (s : ℝ)
      (c.jumpTime (c.count (s : ℝ))))).symm

/-- Measurability of the completed bracket in the sampled arrival index. -/
lemma measurable_completedJumpCumulativeBracket_uncurried
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Measurable (fun q : (RateTwoClockSpace × (ℕ → Choice)) × ℕ =>
      completedJumpCumulativeBracket i F ω start q.2 q.1) := by
  apply measurable_from_prod_countable_left
  intro n
  exact ((stronglyMeasurable_completedJumpCumulativeBracket i F ω start n).mono
    (completedJumpFiltration.le n)).measurable

/-- Measurability of physical outgoing jump energy in the sampled index. -/
lemma measurable_physicalJumpBracketDensity_uncurried
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Measurable (fun q : (RateTwoClockSpace × (ℕ → Choice)) × ℕ =>
      physicalJumpBracketDensity i F ω start q.2 q.1) := by
  apply measurable_from_prod_countable_left
  intro k
  simp_rw [physicalJumpBracketDensity_eq_two_completed]
  exact measurable_const.mul
    (((stronglyMeasurable_completedJumpBracketDensity i F ω start k).mono
      (completedJumpFiltration.le k)).measurable)

/-- The completed centered-holding defect, with the realized clock's explicit
regular fallback, is measurable jointly in its history and arrival index. -/
lemma measurable_realizedHoldingBracketDefect_uncurried
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Measurable (fun q : (RateTwoClockSpace × (ℕ → Choice)) × ℕ =>
      completedHoldingBracketDefect (realizedJumpClock q.1.1) i F ω start q.2 q.1) := by
  apply measurable_from_prod_countable_left
  intro n
  change Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
    ∑ k ∈ Finset.range n, 2 * (realizedHoldingTime z.1 k - 1 / 2) *
      completedJumpBracketDensity i F ω start k z)
  apply Finset.measurable_sum
  intro k _hk
  apply Measurable.mul
  · exact measurable_const.mul
      (((measurable_realizedHoldingTime k).comp measurable_fst).sub measurable_const)
  · exact ((stronglyMeasurable_completedJumpBracketDensity i F ω start k).mono
      (completedJumpFiltration.le k)).measurable

/-- The literal fixed-time occupation is measurable on every fibre, including
the regular-clock fallback.  This uses its proved finite-sum/age formula. -/
theorem measurable_fixedTimePhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Measurable (fixedTimePhysicalBracketOccupation i F ω start s) := by
  let Z := RateTwoClockSpace × (ℕ → Choice)
  have hcount : Measurable (fun z : Z => ClockBridge.realizedCount z.1 s) :=
    (measurable_realizedCount s).comp measurable_fst
  have hpair : Measurable (fun z : Z => (z, ClockBridge.realizedCount z.1 s)) :=
    measurable_id.prodMk hcount
  have hB : Measurable (fun z : Z => completedJumpCumulativeBracket i F ω start
      (ClockBridge.realizedCount z.1 s) z) :=
    (measurable_completedJumpCumulativeBracket_uncurried i F ω start).comp hpair
  have hD : Measurable (fun z : Z => completedHoldingBracketDefect
      (realizedJumpClock z.1) i F ω start (ClockBridge.realizedCount z.1 s) z) :=
    (measurable_realizedHoldingBracketDefect_uncurried i F ω start).comp hpair
  have hP : Measurable (fun z : Z => physicalJumpBracketDensity i F ω start
      (ClockBridge.realizedCount z.1 s) z) :=
    (measurable_physicalJumpBracketDensity_uncurried i F ω start).comp hpair
  have hHoldSum : Measurable (fun z : Z =>
      ∑ k ∈ Finset.range (ClockBridge.realizedCount z.1 s),
        realizedHoldingTime z.1 k) := by
    have hH : Measurable (fun q : Z × ℕ =>
        ∑ k ∈ Finset.range q.2, realizedHoldingTime q.1.1 k) := by
      apply measurable_from_prod_countable_left
      intro n
      change Measurable (fun z : Z =>
        ∑ k ∈ Finset.range n, realizedHoldingTime z.1 k)
      apply Finset.measurable_sum
      intro k _hk
      exact (measurable_realizedHoldingTime k).comp measurable_fst
    exact hH.comp hpair
  have hAge : Measurable (fun z : Z => (s : ℝ) -
      ∑ k ∈ Finset.range (ClockBridge.realizedCount z.1 s),
        realizedHoldingTime z.1 k) := measurable_const.sub hHoldSum
  have heq : fixedTimePhysicalBracketOccupation i F ω start s = fun z : Z =>
      completedJumpCumulativeBracket i F ω start (ClockBridge.realizedCount z.1 s) z +
      completedHoldingBracketDefect (realizedJumpClock z.1) i F ω start
        (ClockBridge.realizedCount z.1 s) z +
      ((s : ℝ) - ∑ k ∈ Finset.range (ClockBridge.realizedCount z.1 s),
        realizedHoldingTime z.1 k) *
        physicalJumpBracketDensity i F ω start (ClockBridge.realizedCount z.1 s) z := by
    funext z
    exact fixedTimePhysicalBracketOccupation_eq_explicit i F ω start s z
  rw [heq]
  exact (hB.add hD).add (hAge.mul hP)

/-- Fixed-time physical occupation is nonnegative on every fibre. -/
theorem fixedTimePhysicalBracketOccupation_nonneg
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : RateTwoClockSpace × (ℕ → Choice)) :
    0 ≤ fixedTimePhysicalBracketOccupation i F ω start s z := by
  unfold fixedTimePhysicalBracketOccupation
  apply intervalIntegral.integral_nonneg s.coe_nonneg
  intro u _hu
  exact physicalJumpBracketDensity_nonneg i F ω start _ z

/-- The retained current-jump occupation is nonnegative on every fibre. -/
theorem currentJumpPhysicalBracketOccupation_nonneg
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : RateTwoClockSpace × (ℕ → Choice)) :
    0 ≤ currentJumpPhysicalBracketOccupation i F ω start s z := by
  unfold currentJumpPhysicalBracketOccupation
  apply intervalIntegral.integral_nonneg
    ((realizedJumpClock z.1).lt_jumpTime_count (s : ℝ)).le
  intro u _hu
  exact physicalJumpBracketDensity_nonneg i F ω start _ z

/-- Fixed-time occupation is dominated by the next-arrival occupation on a
good clock fibre. -/
theorem fixedTimePhysicalBracketOccupation_le_firstArrival_of_good
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    fixedTimePhysicalBracketOccupation i F ω start s z ≤
      firstArrivalPhysicalBracketOccupation i F ω start (s : ℝ) z := by
  rw [firstArrivalPhysicalBracketOccupation_eq_fixed_add_current_of_good
    z hg i F ω start s]
  exact le_add_of_nonneg_right (currentJumpPhysicalBracketOccupation_nonneg
    i F ω start s z)

/-- Fixed-time physical occupation is integrable.  The proof uses the already
proved first-arrival integrability and nonnegative a.e. domination, not a new
uniform bracket hypothesis. -/
theorem integrable_fixedTimePhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Integrable (fixedTimePhysicalBracketOccupation i F ω start s)
      (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  have hO := integrable_firstArrivalPhysicalBracketOccupation i F ω start s
  apply Integrable.mono' hO
    (measurable_fixedTimePhysicalBracketOccupation i F ω start s).aestronglyMeasurable
  filter_upwards [ae_goodRateTwoGaps_independentQuenchedLaw ω start] with z hg
  rw [Real.norm_of_nonneg (fixedTimePhysicalBracketOccupation_nonneg i F ω start s z)]
  exact fixedTimePhysicalBracketOccupation_le_firstArrival_of_good
    z hg i F ω start s

/-- The retained remaining-current-jump occupation is also integrable. -/
theorem integrable_currentJumpPhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Integrable (currentJumpPhysicalBracketOccupation i F ω start s)
      (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  have hO := integrable_firstArrivalPhysicalBracketOccupation i F ω start s
  have hfixed := integrable_fixedTimePhysicalBracketOccupation i F ω start s
  apply (hO.sub hfixed).congr
  filter_upwards [ae_goodRateTwoGaps_independentQuenchedLaw ω start] with z hg
  change firstArrivalPhysicalBracketOccupation i F ω start (s : ℝ) z -
    fixedTimePhysicalBracketOccupation i F ω start s z = _
  rw [firstArrivalPhysicalBracketOccupation_eq_fixed_add_current_of_good
    z hg i F ω start s]
  ring

/-- The next-arrival/fixed-time occupation decomposition holds almost surely
on the actual independent quenched law. -/
theorem firstArrivalPhysicalBracketOccupation_ae_eq_fixed_add_current
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    firstArrivalPhysicalBracketOccupation i F ω start (s : ℝ) =ᵐ[
      independentQuenchedLaw ω start]
    fun z => fixedTimePhysicalBracketOccupation i F ω start s z +
      currentJumpPhysicalBracketOccupation i F ω start s z := by
  filter_upwards [ae_goodRateTwoGaps_independentQuenchedLaw ω start] with z hg
  exact firstArrivalPhysicalBracketOccupation_eq_fixed_add_current_of_good
    z hg i F ω start s

/-- Exact fixed-time physical-occupation bridge: the current-jump term and
original unfinished self/cross residue are both retained. -/
theorem integral_normSq_realizedContinuousCorrectedProcess_eq_fixedTime_occupation_add_current_add_residue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    (∫ z, Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ)) ∂independentQuenchedLaw ω start) =
    (∫ z, fixedTimePhysicalBracketOccupation i F ω start s z
      ∂independentQuenchedLaw ω start) +
    (∫ z, currentJumpPhysicalBracketOccupation i F ω start s z
      ∂independentQuenchedLaw ω start) +
    ∫ z, unfinishedSecondMomentResidue
      (stoppedValue (completedJumpRawProcess i F ω start)
        (firstArrivalAfter (s : ℝ)) z)
      (realizedUnfinishedCorrection i F ω start s z)
      ∂independentQuenchedLaw ω start := by
  rw [integral_normSq_realizedContinuousCorrectedProcess_firstArrivalAfter_eq_occupation_add_residue]
  rw [integral_congr_ae
    (firstArrivalPhysicalBracketOccupation_ae_eq_fixed_add_current i F ω start s),
    integral_add (integrable_fixedTimePhysicalBracketOccupation i F ω start s)
      (integrable_currentJumpPhysicalBracketOccupation i F ω start s)]

end

end SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
