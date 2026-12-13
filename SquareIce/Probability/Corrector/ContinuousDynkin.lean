import SquareIce.Probability.Trajectories.CadlagClock
import SquareIce.Probability.Corrector.SkeletonMartingale

/-!
# Cadlag continuous-time corrected square-ice paths

Given one nonexplosive jump clock and one outgoing-choice trajectory, this file
constructs the continuous-time corrected position/observable process with the
actual Lebesgue occupation compensator.  The state is subordinated at the jump
count, while the drift density is `drift + complexEnvironmentGenerator` (with
no skeleton factor `1/2`).

The main conclusions are pathwise and unconditional on any environmental law:

* the corrected process is cadlag and starts at zero;
* its value is the sum of jump-by-jump Dynkin innovations minus the unfinished
  current holding-time drift;
* each such innovation is the old centered skeleton innovation plus the exact
  holding-time correction `(1/2 - holdingTime) * driftDensity`.

This is a continuous-time Dynkin decomposition with a real Lebesgue integral.
It does not assert that the deterministic holding times are exponential, that
the clock and choices are independent, or that the decomposed process is a
martingale.  Those probabilistic inputs are not smuggled into the structures.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- Drift per unit Lebesgue time in the current outgoing-skeleton state. -/
def continuousCorrectedDrift (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (n : ℕ) : ℂ :=
  drift i (environmentSeen ω start C n) +
    complexEnvironmentGenerator F.toFun (environmentSeen ω start C n)

/-- Position plus corrector in a skeleton state, before the continuous-time
compensator is subtracted. -/
def continuousCorrectedState (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (n : ℕ) : ℂ :=
  latticeCoordinate i (displacement start C n) +
    F.toFun (environmentSeen ω start C n)

/-- One jump's contribution to continuous-time Dynkin decomposition.  The
first term is the existing skeleton innovation and the second changes its
`1/2` uniformization centering into the actual holding-time drift. -/
def continuousDynkinInnovation (clock : JumpClock) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (k : ℕ) : ℂ :=
  correctedSkeletonInnovation i F ω start C k +
    (((1 / 2 - clock.holdingTime k : ℝ) : ℂ) *
      continuousCorrectedDrift i F ω start C k)

/-- The raw jump-minus-occupied-drift form of the same term. -/
theorem continuousDynkinInnovation_eq_raw (clock : JumpClock) (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    continuousDynkinInnovation clock i F ω start C k =
      latticeCoordinate i (spatialJump (C k)) +
        F.toFun (environmentSeen ω start C (k + 1)) -
        F.toFun (environmentSeen ω start C k) -
        (clock.holdingTime k : ℂ) * continuousCorrectedDrift i F ω start C k := by
  unfold continuousDynkinInnovation correctedSkeletonInnovation continuousCorrectedDrift
  push_cast
  ring

/-- The common continuous-time path built from the same clock and outgoing
choices.  The integral is Bochner integration against Lebesgue measure. -/
def continuousCorrectedProcess (clock : JumpClock) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (t : ℝ) : ℂ :=
  continuousCorrectedState i F ω start C (clock.count t) -
    F.toFun (environmentSeen ω start C 0) -
    ∫ s in (0 : ℝ)..t, continuousCorrectedDrift i F ω start C (clock.count s)

@[simp] lemma continuousCorrectedProcess_zero (clock : JumpClock) (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (C : ℕ → Choice) :
    continuousCorrectedProcess clock i F ω start C 0 = 0 := by
  have hcount : clock.count 0 = 0 := (clock.count_eq_zero_iff 0).2 clock.first_pos
  simp [continuousCorrectedProcess, continuousCorrectedState, displacement_zero, hcount]

/-- Both the jump state and the Lebesgue primitive have the required regularity. -/
theorem isCadlagPath_continuousCorrectedProcess (clock : JumpClock) (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (C : ℕ → Choice) :
    JumpClock.IsCadlagPath (continuousCorrectedProcess clock i F ω start C) := by
  have hstate := clock.isCadlagPath_subordinate
    (fun n => continuousCorrectedState i F ω start C n)
  have hinitial := JumpClock.IsCadlagPath.const
    (F.toFun (environmentSeen ω start C 0))
  have hcontinuous : Continuous (fun t =>
      ∫ s in (0 : ℝ)..t, continuousCorrectedDrift i F ω start C (clock.count s)) :=
    intervalIntegral.continuous_primitive
      (fun a b => clock.intervalIntegrable_subordinate
        (fun n => continuousCorrectedDrift i F ω start C n) a b) 0
  exact (hstate.sub hinitial).sub (JumpClock.isCadlagPath_of_continuous hcontinuous)

/-- **Pathwise continuous-time Dynkin identity.**  Completed jumps carry their
full occupied holding-time drift; the unfinished last interval is subtracted
separately.  No expected value or fixed-time Poisson mixture is used. -/
theorem continuousCorrectedProcess_eq_sum_dynkinInnovations
    (clock : JumpClock) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (t : ℝ) :
    continuousCorrectedProcess clock i F ω start C t =
      (∑ k ∈ Finset.range (clock.count t), continuousDynkinInnovation clock i F ω start C k) -
        ((t - clock.holdingStart (clock.count t) : ℝ) : ℂ) *
          continuousCorrectedDrift i F ω start C (clock.count t) := by
  unfold continuousCorrectedProcess continuousCorrectedState continuousDynkinInnovation
  rw [clock.integral_subordinate (fun n => continuousCorrectedDrift i F ω start C n) t]
  rw [Finset.sum_add_distrib]
  rw [← correctedSkeletonMartingale_eq_sum_innovations i F ω start C (clock.count t)]
  have hterm (k : ℕ) :
      (((1 / 2 - clock.holdingTime k : ℝ) : ℂ) *
          continuousCorrectedDrift i F ω start C k) =
        continuousCorrectedDrift i F ω start C k / 2 -
          (clock.holdingTime k : ℂ) * continuousCorrectedDrift i F ω start C k := by
    push_cast
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  unfold correctedSkeletonMartingale correctedSkeletonDrift continuousCorrectedDrift
  simp only [Complex.real_smul]
  ring

/-- Explicit relation between the new continuous process and the previously
proved discrete skeleton martingale.  The displayed term is an occupation
defect, not assumed to vanish pathwise. -/
theorem continuousCorrectedProcess_eq_skeleton_add_occupationDefect
    (clock : JumpClock) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (t : ℝ) :
    continuousCorrectedProcess clock i F ω start C t =
      correctedSkeletonMartingale i F ω start C (clock.count t) +
        (∑ k ∈ Finset.range (clock.count t),
          (((1 / 2 - clock.holdingTime k : ℝ) : ℂ) *
            continuousCorrectedDrift i F ω start C k)) -
        ((t - clock.holdingStart (clock.count t) : ℝ) : ℂ) *
          continuousCorrectedDrift i F ω start C (clock.count t) := by
  rw [continuousCorrectedProcess_eq_sum_dynkinInnovations]
  unfold continuousDynkinInnovation
  rw [Finset.sum_add_distrib, ← correctedSkeletonMartingale_eq_sum_innovations]

/-- Specialization of the pathwise Dynkin identity to the actual constructed, bounded,
offset-marginal tiled-cell corrector; no band or cell equation is added. -/
theorem tiledTrial_continuousCorrectedProcess_eq_sum_dynkinInnovations
    (D : StationaryModel) (G : StationaryCellTrial.FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P : FiniteCell.Datum2)
    (clock : JumpClock) (i : Axis) (ω : Environment) (start : Lattice)
    (C : ℕ → Choice) (t : ℝ) :
    continuousCorrectedProcess clock i (tiledTrialObservable D G U ν hν P)
        ω start C t =
      (∑ k ∈ Finset.range (clock.count t),
        continuousDynkinInnovation clock i (tiledTrialObservable D G U ν hν P)
          ω start C k) -
        ((t - clock.holdingStart (clock.count t) : ℝ) : ℂ) *
          continuousCorrectedDrift i (tiledTrialObservable D G U ν hν P)
            ω start C (clock.count t) := by
  exact continuousCorrectedProcess_eq_sum_dynkinInnovations
    clock i (tiledTrialObservable D G U ν hν P) ω start C t

/-- The same actual tiled-cell path is cadlag, independently of `D`. -/
theorem isCadlagPath_tiledTrialContinuousCorrectedProcess
    (D : StationaryModel) (G : StationaryCellTrial.FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P : FiniteCell.Datum2)
    (clock : JumpClock) (i : Axis) (ω : Environment) (start : Lattice) (C : ℕ → Choice) :
    JumpClock.IsCadlagPath (continuousCorrectedProcess clock i
      (tiledTrialObservable D G U ν hν P) ω start C) := by
  exact isCadlagPath_continuousCorrectedProcess
    clock i (tiledTrialObservable D G U ν hν P) ω start C

end

end SquareIce.FullPlaneWalk
