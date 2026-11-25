import SquareIce.Probability.PhysicalSecondMomentEnvelope
import SquareIce.Probability.WhittContinuousBracketJump

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Path regularity of the actual physical occupation candidate

The fixed-time rate-two physical jump occupation is an integral of the actual
outgoing corrected-jump energy along the realized, nonexplosive clock.  This
file treats that integral as a process in nonnegative real time.  Its exact
interval increments are nonnegative and have the same physical energy-cap
bound as the occupied density.  Consequently every sample path is continuous,
monotone and locally of bounded variation, with an explicit variation formula.
Its Whitt maximal strict-left jump is exactly zero.

This is regularity of one diagonal physical candidate only.  No natural-past
predictability, product-compensating martingale, off-diagonal bracket,
normalized convergence, `qip`, or `MainMomentStatement` is asserted.  The
separate remaining-current and unfinished self/cross residue terms in the
second-moment bridge are not removed by this pathwise theorem.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

/-- The literal physical occupation starts at zero on every fibre, including
of course the regular-clock fallback. -/
@[simp] theorem fixedTimePhysicalBracketOccupation_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) :
    fixedTimePhysicalBracketOccupation i F ω start 0 z = 0 := by
  simp [fixedTimePhysicalBracketOccupation]

/-- Exact occupied-density increment of the physical candidate.  No completed
arrival approximation is made, and the current holding interval is included
in each endpoint integral. -/
theorem fixedTimePhysicalBracketOccupation_sub
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s t : ℝ≥0) (z : QuenchedSpace) :
    fixedTimePhysicalBracketOccupation i F ω start t z -
        fixedTimePhysicalBracketOccupation i F ω start s z =
      ∫ u in (s : ℝ)..(t : ℝ), physicalJumpBracketDensity i F ω start
        ((realizedJumpClock z.1).count u) z := by
  let c := realizedJumpClock z.1
  let A : ℕ → ℝ := fun k => physicalJumpBracketDensity i F ω start k z
  have h := intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable_subordinate A 0 (s : ℝ))
    (c.intervalIntegrable_subordinate A (s : ℝ) (t : ℝ))
  change (∫ u in (0 : ℝ)..(t : ℝ), A (c.count u)) -
    (∫ u in (0 : ℝ)..(s : ℝ), A (c.count u)) =
      ∫ u in (s : ℝ)..(t : ℝ), A (c.count u)
  linear_combination -h

/-- Every sample path of the actual occupied physical bracket is continuous.
The clock's nonexplosiveness supplies interval integrability on every bounded
interval; no continuity of the outgoing density is assumed. -/
theorem continuous_fixedTimePhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) :
    Continuous (fun s : ℝ≥0 => fixedTimePhysicalBracketOccupation i F ω start s z) := by
  let c := realizedJumpClock z.1
  let A : ℕ → ℝ := fun k => physicalJumpBracketDensity i F ω start k z
  have hR : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, A (c.count u)) :=
    intervalIntegral.continuous_primitive
      (fun a b => c.intervalIntegrable_subordinate A a b) 0
  exact hR.comp NNReal.continuous_coe

/-- Nonnegative outgoing jump energy makes the actual physical occupation a
nondecreasing process, on good and fallback clock fibres alike. -/
theorem monotone_fixedTimePhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) :
    Monotone (fun s : ℝ≥0 => fixedTimePhysicalBracketOccupation i F ω start s z) := by
  intro s t hst
  have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  have hnonneg : 0 ≤ ∫ u in (s : ℝ)..(t : ℝ),
      physicalJumpBracketDensity i F ω start ((realizedJumpClock z.1).count u) z := by
    apply intervalIntegral.integral_nonneg_of_forall hstR
    intro u
    exact physicalJumpBracketDensity_nonneg i F ω start _ z
  have hdiff := fixedTimePhysicalBracketOccupation_sub i F ω start s t z
  exact sub_nonneg.mp (hdiff.symm ▸ hnonneg)

/-- The interval energy bound uses only the literal outgoing physical density
and the completed-jump energy cap; the coefficient two is the rate-two clock
normalization. -/
theorem fixedTimePhysicalBracketOccupation_sub_le_two_energyCap_mul
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) (z : QuenchedSpace) :
    fixedTimePhysicalBracketOccupation i F ω start t z -
        fixedTimePhysicalBracketOccupation i F ω start s z ≤
      2 * completedJumpEnergyCap i F ω start * ((t : ℝ) - (s : ℝ)) := by
  rw [fixedTimePhysicalBracketOccupation_sub]
  let c := realizedJumpClock z.1
  let E := completedJumpEnergyCap i F ω start
  have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  have hIi : IntervalIntegrable (fun u => physicalJumpBracketDensity i F ω start
      (c.count u) z) volume (s : ℝ) (t : ℝ) :=
    c.intervalIntegrable_subordinate
      (fun n => physicalJumpBracketDensity i F ω start n z) (s : ℝ) (t : ℝ)
  have hconst : IntervalIntegrable (fun _ : ℝ => 2 * E) volume (s : ℝ) (t : ℝ) :=
    intervalIntegrable_const
  have hpoint (u : ℝ) (_hu : u ∈ Set.Icc (s : ℝ) (t : ℝ)) :
      physicalJumpBracketDensity i F ω start (c.count u) z ≤ 2 * E := by
    rw [physicalJumpBracketDensity_eq_two_completed]
    exact mul_le_mul_of_nonneg_left
      (completedJumpBracketDensity_le_energyCap i F ω start _ z) (by norm_num)
  calc
    (∫ u in (s : ℝ)..(t : ℝ), physicalJumpBracketDensity i F ω start
        (c.count u) z) ≤ ∫ _u in (s : ℝ)..(t : ℝ), 2 * E :=
      intervalIntegral.integral_mono_on hstR hIi hconst hpoint
    _ = 2 * E * ((t : ℝ) - (s : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring

/-- The same cap controls the norm of every ordered occupation increment. -/
theorem norm_fixedTimePhysicalBracketOccupation_sub_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) (z : QuenchedSpace) :
    ‖fixedTimePhysicalBracketOccupation i F ω start t z -
        fixedTimePhysicalBracketOccupation i F ω start s z‖ ≤
      2 * completedJumpEnergyCap i F ω start * ((t : ℝ) - (s : ℝ)) := by
  have hnonneg : 0 ≤ fixedTimePhysicalBracketOccupation i F ω start t z -
      fixedTimePhysicalBracketOccupation i F ω start s z :=
    sub_nonneg.mpr (monotone_fixedTimePhysicalBracketOccupation i F ω start z hst)
  rw [Real.norm_of_nonneg hnonneg]
  exact fixedTimePhysicalBracketOccupation_sub_le_two_energyCap_mul
    i F ω start hst z

/-- Exact total variation of the physical candidate on a compact interval.
This is not merely a finiteness assertion: the variation is the occupied
physical increment itself. -/
theorem eVariationOn_fixedTimePhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s t : ℝ≥0) (z : QuenchedSpace) :
    eVariationOn (fun r : ℝ≥0 => fixedTimePhysicalBracketOccupation i F ω start r z)
        (Set.univ ∩ Set.Icc s t) =
      ENNReal.ofReal (fixedTimePhysicalBracketOccupation i F ω start t z -
        fixedTimePhysicalBracketOccupation i F ω start s z) := by
  exact ((monotone_fixedTimePhysicalBracketOccupation i F ω start z).monotoneOn
    Set.univ).eVariationOn_eq (Set.mem_univ s) (Set.mem_univ t)

/-- Every physical occupation sample path has locally bounded variation. -/
theorem locallyBoundedVariationOn_fixedTimePhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) :
    LocallyBoundedVariationOn
      (fun s : ℝ≥0 => fixedTimePhysicalBracketOccupation i F ω start s z) Set.univ := by
  exact ((monotone_fixedTimePhysicalBracketOccupation i F ω start z).monotoneOn
    Set.univ).locallyBoundedVariationOn

/-- The exact variation is bounded by the rate-two physical energy cap times
elapsed time. -/
theorem eVariationOn_fixedTimePhysicalBracketOccupation_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) (z : QuenchedSpace) :
    eVariationOn (fun r : ℝ≥0 => fixedTimePhysicalBracketOccupation i F ω start r z)
        (Set.univ ∩ Set.Icc s t) ≤
      ENNReal.ofReal (2 * completedJumpEnergyCap i F ω start * ((t : ℝ) - (s : ℝ))) := by
  rw [eVariationOn_fixedTimePhysicalBracketOccupation]
  exact ENNReal.ofReal_le_ofReal
    (fixedTimePhysicalBracketOccupation_sub_le_two_energyCap_mul i F ω start hst z)

/-- The literal Whitt maximal strict-left jump of the physical candidate is
zero at every horizon and on every fibre. -/
theorem realPathMaxJump_fixedTimePhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) (z : QuenchedSpace) :
    realPathMaxJump (fun s : ℝ≥0 =>
      fixedTimePhysicalBracketOccupation i F ω start s z) T = 0 := by
  exact realPathMaxJump_eq_zero_of_continuous _ T
    (continuous_fixedTimePhysicalBracketOccupation i F ω start z)

/-- Integrability of the candidate's bracket-jump statistic is therefore an
exact zero calculation, not an additional moment assumption. -/
theorem integrable_realPathMaxJump_fixedTimePhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) :
    Integrable (fun z => realPathMaxJump (fun s : ℝ≥0 =>
      fixedTimePhysicalBracketOccupation i F ω start s z) T)
      (independentQuenchedLaw ω start) := by
  have hzero : (fun z => realPathMaxJump (fun s : ℝ≥0 =>
      fixedTimePhysicalBracketOccupation i F ω start s z) T) = (fun _ => 0) := by
    funext z
    exact realPathMaxJump_fixedTimePhysicalBracketOccupation i F ω start T z
  rw [hzero]
  exact integrable_zero _ _ _

/-- The expected bracket-jump statistic of the actual occupation candidate is
exactly zero under the independent quenched law. -/
theorem integral_realPathMaxJump_fixedTimePhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) :
    (∫ z, realPathMaxJump (fun s : ℝ≥0 =>
      fixedTimePhysicalBracketOccupation i F ω start s z) T
      ∂independentQuenchedLaw ω start) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with z
  exact realPathMaxJump_fixedTimePhysicalBracketOccupation i F ω start T z

end

end SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate
