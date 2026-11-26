/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

All constructions and proofs in this file are native to the pinned SquareIce
source revision. No external compiled artifacts are used.
-/
import SquareIce.Probability.CorrectedNaturalNormalizedGridOccupation
import SquareIce.Probability.CompletedJumpPredictableCovariation

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Mixed Hermitian occupation and normalized natural-grid covariation

The real diagonal occupation identity does not determine a complex mixed entry.
Here the existing completed-arrival Hermitian Doob compensator constructs its
occupied density and centered holding defect. The fixed-time and remaining-
current interval integrals and the full mixed unfinished self/cross residue
are kept separate. The resulting pathwise identity leaves an explicit
completed/holding residual. Its joint-natural conditional-increment equation
is the precise bridge needed for a mixed occupation/current-only formula.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation

private lemma untopA_natCast (k : ℕ) : (↑k : WithTop ℕ).untopA = k := by
  rw [WithTop.untopA_eq_untop (WithTop.natCast_ne_top k)]
  simp [WithTop.untop]

/-- The completed-arrival Hermitian bracket increment. Unlike the diagonal
real bracket density, this is genuinely complex and need not vanish for
`i ≠ j`. -/
noncomputable def completedHermitianBracketDensity
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) : ℂ :=
  completedJumpHermitianCovariation i j F ω start (k + 1) z -
    completedJumpHermitianCovariation i j F ω start k z

/-- The corresponding complex occupied physical density (outgoing rate two). -/
noncomputable def hermitianOccupationDensity
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) : ℂ :=
  2 * completedHermitianBracketDensity i j F ω start k z

/-- Centered-holding defect for the mixed Hermitian bracket. -/
noncomputable def hermitianHoldingDefectIncrement
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) : ℂ :=
  (centeredHoldingReal (z.1 k) : ℂ) *
    completedHermitianBracketDensity i j F ω start k z

/-- Cumulative mixed centered-holding defect. -/
noncomputable def hermitianHoldingDefectProcess
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (n : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) : ℂ :=
  ∑ k ∈ Finset.range n, hermitianHoldingDefectIncrement i j F ω start k z

/-- Mixed Hermitian occupation through the first arrival after real time. -/
noncomputable def firstArrivalHermitianOccupation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) (z : RateTwoClockSpace × (ℕ → Choice)) : ℂ :=
  ∫ u in (0 : ℝ)..(realizedJumpClock z.1).jumpTime
      ((firstArrivalAfter s z).untopA - 1),
    hermitianOccupationDensity i j F ω start ((realizedJumpClock z.1).count u) z

/-- Literal mixed Hermitian occupation on `[0,s]`. -/
noncomputable def fixedTimeHermitianOccupation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : RateTwoClockSpace × (ℕ → Choice)) : ℂ :=
  ∫ u in (0 : ℝ)..(s : ℝ),
    hermitianOccupationDensity i j F ω start ((realizedJumpClock z.1).count u) z

/-- The remaining mixed occupation on the unfinished current jump. -/
noncomputable def currentJumpHermitianOccupation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : RateTwoClockSpace × (ℕ → Choice)) : ℂ :=
  ∫ u in (s : ℝ)..(realizedJumpClock z.1).jumpTime
      ((realizedJumpClock z.1).count (s : ℝ)),
    hermitianOccupationDensity i j F ω start ((realizedJumpClock z.1).count u) z

/-- Exact occupied mixed bracket through a completed arrival. -/
theorem integral_hermitianOccupationDensity_jumpTime
    (clock : JumpClock) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : (ℕ → ℝ) × (ℕ → Choice)) (n : ℕ) :
    (∫ u in (0 : ℝ)..clock.jumpTime n,
      hermitianOccupationDensity i j F ω start (clock.count u) z) =
    completedJumpHermitianCovariation i j F ω start (n + 1) z +
      ∑ k ∈ Finset.range (n + 1),
        (((2 * (clock.holdingTime k - 1 / 2) : ℝ) : ℂ) *
          completedHermitianBracketDensity i j F ω start k z) := by
  rw [clock.integral_subordinate_jumpTime
    (fun k => hermitianOccupationDensity i j F ω start k z) n]
  have hsum : (∑ k ∈ Finset.range (n + 1), clock.holdingTime k •
      hermitianOccupationDensity i j F ω start k z) =
      completedJumpHermitianCovariation i j F ω start (n + 1) z +
        ∑ k ∈ Finset.range (n + 1),
          (((2 * (clock.holdingTime k - 1 / 2) : ℝ) : ℂ) *
            completedHermitianBracketDensity i j F ω start k z) := by
    have hcomp : (∑ k ∈ Finset.range (n + 1),
        completedHermitianBracketDensity i j F ω start k z) =
        completedJumpHermitianCovariation i j F ω start (n + 1) z := by
      calc
        _ = completedJumpHermitianCovariation i j F ω start (n + 1) z -
            completedJumpHermitianCovariation i j F ω start 0 z :=
          Finset.sum_range_sub
            (fun l => completedJumpHermitianCovariation i j F ω start l z) (n + 1)
        _ = _ := by rw [completedJumpHermitianCovariation_zero, sub_zero]
    unfold hermitianOccupationDensity
    rw [← hcomp, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _hk
    change (clock.holdingTime k : ℂ) *
      (2 * completedHermitianBracketDensity i j F ω start k z) = _
    push_cast
    ring
  exact hsum

/-- The next-arrival mixed occupation agrees with its completed Hermitian
bracket plus the accumulated centered-holding defect. -/
theorem firstArrivalHermitianOccupation_eq_good_straddle
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} {k : ℕ} (hk : z ∈ quenchedStraddle s k) :
    firstArrivalHermitianOccupation i j F ω start s z =
      completedJumpHermitianCovariation i j F ω start (k + 1) z +
        hermitianHoldingDefectProcess i j F ω start (k + 1) z := by
  have hstop : (firstArrivalAfter s z).untopA - 1 = k := by
    rw [firstArrivalAfter_eq_of_quenchedStraddle z hg hk]
    rfl
  unfold firstArrivalHermitianOccupation
  rw [hstop, realizedJumpClock_of_good z.1 hg,
    integral_hermitianOccupationDensity_jumpTime]
  unfold hermitianHoldingDefectProcess hermitianHoldingDefectIncrement
  have hclock (l : ℕ) : (goodJumpClock z.1 hg).holdingTime l = z.1 l :=
    goodJumpClock_holdingTime_eq_quenchedGap z hg l
  simp_rw [hclock]
  unfold centeredHoldingReal
  norm_num

/-- The mixed product left after removing the unfinished correction from the
real-time product. Its diagonal is the existing real unfinished residue. -/
noncomputable def unfinishedHermitianResidue (Mi Mj Ri Rj : ℂ) : ℂ :=
  Ri * conj Rj + Mi * conj Rj + Ri * conj Mj

@[simp] theorem unfinishedHermitianResidue_self (M R : ℂ) :
    unfinishedHermitianResidue M M R R =
      (unfinishedSecondMomentResidue M R : ℂ) := by
  unfold unfinishedHermitianResidue unfinishedSecondMomentResidue
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.normSq_apply] <;> ring

/-- Every two-axis product decomposition is retained, including both mixed
cross terms. -/
theorem mul_conj_add_unfinished (Mi Mj Ri Rj : ℂ) :
    (Mi + Ri) * conj (Mj + Rj) = Mi * conj Mj +
      unfinishedHermitianResidue Mi Mj Ri Rj := by
  unfold unfinishedHermitianResidue
  simp only [map_add]
  ring

/-- The mixed current/unfinished correction at a fixed real time. -/
noncomputable def hermitianCurrentResidueCorrection
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) : ℂ :=
  currentJumpHermitianOccupation i j F ω start s z +
    unfinishedHermitianResidue
      (stoppedValue (completedJumpRawProcess i F ω start)
        (firstArrivalAfter (s : ℝ)) z)
      (stoppedValue (completedJumpRawProcess j F ω start)
        (firstArrivalAfter (s : ℝ)) z)
      (realizedUnfinishedCorrection i F ω start s z)
      (realizedUnfinishedCorrection j F ω start s z)

/-- The exact completed-arrival product minus holding-defect residual. -/
noncomputable def hermitianCompletedHoldingResidual
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) : ℂ :=
  stoppedValue (completedJumpCompensatedHermitianProduct i j F ω start)
      (firstArrivalAfter (s : ℝ)) z -
    stoppedValue (hermitianHoldingDefectProcess i j F ω start)
      (firstArrivalAfter (s : ℝ)) z

/-- On every good fibre, next-arrival occupation is the fixed occupation plus
exactly the remaining-current occupation. -/
theorem firstArrivalHermitianOccupation_eq_fixed_add_current_of_good
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    firstArrivalHermitianOccupation i j F ω start (s : ℝ) z =
      fixedTimeHermitianOccupation i j F ω start s z +
        currentJumpHermitianOccupation i j F ω start s z := by
  let c := goodJumpClock z.1 hg
  let k := c.count (s : ℝ)
  have hk : z ∈ quenchedStraddle (s : ℝ) k :=
    mem_quenchedStraddle_count z hg s.coe_nonneg
  unfold firstArrivalHermitianOccupation fixedTimeHermitianOccupation
    currentJumpHermitianOccupation
  have hstop : (firstArrivalAfter (s : ℝ) z).untopA - 1 = k := by
    rw [firstArrivalAfter_eq_of_quenchedStraddle z hg hk]
    rw [untopA_natCast]
    simp
  rw [hstop]
  rw [realizedJumpClock_of_good z.1 hg]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable_subordinate
      (fun n => hermitianOccupationDensity i j F ω start n z) 0 (s : ℝ))
    (c.intervalIntegrable_subordinate
      (fun n => hermitianOccupationDensity i j F ω start n z) (s : ℝ)
      (c.jumpTime (c.count (s : ℝ))))).symm

/-- On a good straddle, the actual mixed fixed-time product is physical
occupation plus current/unfinished correction plus the explicit residual. -/
theorem realizedHermitianProduct_eq_fixedOccupation_currentResidue_add_residual_of_good
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {k : ℕ} (hk : z ∈ quenchedStraddle (s : ℝ) k)
    (hsplit : firstArrivalHermitianOccupation i j F ω start (s : ℝ) z =
      fixedTimeHermitianOccupation i j F ω start s z +
        currentJumpHermitianOccupation i j F ω start s z) :
    realizedCorrectedVectorProcess F ω start s z i *
        conj (realizedCorrectedVectorProcess F ω start s z j) =
      fixedTimeHermitianOccupation i j F ω start s z +
        hermitianCurrentResidueCorrection i j F ω start s z +
        hermitianCompletedHoldingResidual i j F ω start s z := by
  have hfirst := firstArrivalHermitianOccupation_eq_good_straddle z hg i j F ω start hk
  have hstopA : stoppedValue (completedJumpHermitianCovariation i j F ω start)
      (firstArrivalAfter (s : ℝ)) z =
      completedJumpHermitianCovariation i j F ω start (k + 1) z := by
    change completedJumpHermitianCovariation i j F ω start
      ((firstArrivalAfter (s : ℝ) z).untopA) z = _
    rw [firstArrivalAfter_eq_of_quenchedStraddle z hg hk]
    rw [untopA_natCast]
  have hstopH : stoppedValue (hermitianHoldingDefectProcess i j F ω start)
      (firstArrivalAfter (s : ℝ)) z =
      hermitianHoldingDefectProcess i j F ω start (k + 1) z := by
    change hermitianHoldingDefectProcess i j F ω start
      ((firstArrivalAfter (s : ℝ) z).untopA) z = _
    rw [firstArrivalAfter_eq_of_quenchedStraddle z hg hk]
    rw [untopA_natCast]
  have hstopQ : stoppedValue (completedJumpCompensatedHermitianProduct i j F ω start)
      (firstArrivalAfter (s : ℝ)) z =
      completedJumpRawProcess i F ω start (k + 1) z *
          conj (completedJumpRawProcess j F ω start (k + 1) z) -
        completedJumpHermitianCovariation i j F ω start (k + 1) z := by
    change (completedJumpRawProcess i F ω start
        ((firstArrivalAfter (s : ℝ) z).untopA) z *
      conj (completedJumpRawProcess j F ω start
        ((firstArrivalAfter (s : ℝ) z).untopA) z) -
      completedJumpHermitianCovariation i j F ω start
        ((firstArrivalAfter (s : ℝ) z).untopA) z) = _
    rw [firstArrivalAfter_eq_of_quenchedStraddle z hg hk]
    simp only [untopA_natCast]
  have hXi := continuousCorrectedProcess_eq_completedJump_add_unfinishedCorrection
    z hg i F ω start hk
  have hXj := continuousCorrectedProcess_eq_completedJump_add_unfinishedCorrection
    z hg j F ω start hk
  have hMi := stoppedValue_completedJumpRawProcess_straddle z hg i F ω start hk
  have hMj := stoppedValue_completedJumpRawProcess_straddle z hg j F ω start hk
  have hRi := realizedUnfinishedCorrection_eq_of_good_straddle i F ω start z hg hk
  have hRj := realizedUnfinishedCorrection_eq_of_good_straddle j F ω start z hg hk
  change continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (s : ℝ) *
    conj (continuousCorrectedProcess (realizedJumpClock z.1) j F ω start z.2 (s : ℝ)) = _
  rw [realizedJumpClock_of_good z.1 hg] at *
  rw [hXi, hXj]
  rw [mul_conj_add_unfinished]
  unfold hermitianCurrentResidueCorrection hermitianCompletedHoldingResidual
  rw [hstopQ, hstopH, hMi, hMj, hRi, hRj]
  rw [← add_assoc, ← hsplit, hfirst]
  ring

end

end SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
