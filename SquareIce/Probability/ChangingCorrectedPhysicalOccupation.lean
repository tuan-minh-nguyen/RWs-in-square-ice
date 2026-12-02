/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.QuenchedJ1ChangingTerminalL2Covariance
import SquareIce.Probability.PhysicalCorrectedTerminalRealMoment

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Physical occupation limits for a changing corrected observable

The observable used by the changing-cell argument is allowed to depend on the
terminal time.  This module transports the fixed-observable physical
occupation/current/unfinished-residue argument to that genuine family.  The
same `F T` occurs in the corrected process, the quenched occupation and the
annealed terminal second moment.

Uniform scalar envelopes for the changing energy and unfinished-jump bounds
are explicit hypotheses.  The result also requires pointwise-in-time annealed
`L²` coherence, one integrable environment dominant and an almost-everywhere
quenched occupation limit.  The diagonal-sum moment and the independent
corrector/drift residual are not supplied.  No bracket construction, FCLT,
QIP or main-moment claim is made.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.ChangingCorrectedPhysicalOccupation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.PhysicalSecondMomentEnvelope
open SquareIce.FullPlaneWalk.PhysicalCorrectedTerminalRealMoment
open SquareIce.FullPlaneWalk.PhysicalNormalizedDiagonalBracket
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.PoissonRestart

/-- The current endpoint density tends to zero under inverse-square
normalization for a genuinely changing observable, provided its physical
energy cap has one uniform bound. -/
theorem tendsto_normalizedChangingIntegratedPhysicalDensity
    {ι : Type*} {l : Filter ι} (a : ι → ℝ) (s : ι → ℝ≥0)
    (F : ι → BoundedObservable)
    (ha : Tendsto (fun n => (a n ^ 2)⁻¹) l (𝓝 0))
    (i : Axis) (ω : Environment) (start : Lattice)
    (E : ℝ) (hcap : ∀ n, completedJumpEnergyCap i (F n) ω start ≤ E) :
    Tendsto (fun n => normalizedIntegratedPhysicalDensity
      (a n) i (F n) ω start (s n)) l (𝓝 0) := by
  let P := fun (_n : ι) => independentQuenchedLaw ω start
  let D := fun (n : ι) => ∫ z, realizedPhysicalJumpBracketDensity
    i (F n) ω start (s n) z ∂P n
  have hDint (n : ι) : Integrable
      (realizedPhysicalJumpBracketDensity i (F n) ω start (s n)) (P n) := by
    apply Integrable.of_bound
      (measurable_realizedPhysicalJumpBracketDensity i (F n) ω start (s n)).aestronglyMeasurable
      (2 * E)
    filter_upwards with z
    exact (norm_realizedPhysicalJumpBracketDensity_le i (F n) ω start (s n) z).trans
      (mul_le_mul_of_nonneg_left (hcap n) (by norm_num))
  have hD0 (n : ι) : 0 ≤ D n := integral_nonneg fun z =>
    realizedPhysicalJumpBracketDensity_nonneg i (F n) ω start (s n) z
  have hDle (n : ι) : D n ≤ 2 * E := by
    calc
      D n ≤ ∫ _z, 2 * E ∂P n := by
        apply integral_mono (hDint n) (integrable_const _)
        intro z
        rw [← Real.norm_of_nonneg
          (realizedPhysicalJumpBracketDensity_nonneg i (F n) ω start (s n) z)]
        exact (norm_realizedPhysicalJumpBracketDensity_le i (F n) ω start (s n) z).trans
          (mul_le_mul_of_nonneg_left (hcap n) (by norm_num))
      _ = 2 * E := by rw [integral_const, probReal_univ, one_smul]
  apply squeeze_zero
    (fun n => mul_nonneg (inv_nonneg.mpr (sq_nonneg (a n))) (hD0 n))
    (fun n => mul_le_mul_of_nonneg_left (hDle n) (inv_nonneg.mpr (sq_nonneg (a n))))
  simpa using ha.mul_const (2 * E)

private lemma changing_tendsto_normalizedResidue_of_budget
    {ι : Type*} {l : Filter ι} (C L : ℝ) (b O V M ρ : ι → ℝ)
    (hb : Tendsto b l (𝓝 0)) (hb0 : ∀ n, 0 ≤ b n)
    (hM0 : ∀ n, 0 ≤ M n)
    (hO : Tendsto (fun n => b n * O n) l (𝓝 L))
    (hV : ∀ᶠ n in l, V n ≤ 2 * O n + 11 * C)
    (hM : ∀ᶠ n in l, M n ≤ 2 * V n + 2 * C)
    (hρ : ∀ᶠ n in l, |ρ n| ≤ C + 2 * Real.sqrt (M n * C)) :
    Tendsto (fun n => b n * ρ n) l (𝓝 0) := by
  have hbC : Tendsto (fun n => b n * C) l (𝓝 0) := by
    simpa using hb.mul_const C
  have hbM_le : ∀ᶠ n in l,
      b n * M n ≤ 4 * (b n * O n) + (24 * C) * b n := by
    filter_upwards [hV, hM] with n hVn hMn
    calc
      b n * M n ≤ b n * (2 * V n + 2 * C) :=
        mul_le_mul_of_nonneg_left hMn (hb0 n)
      _ ≤ b n * (2 * (2 * O n + 11 * C) + 2 * C) := by
        apply mul_le_mul_of_nonneg_left _ (hb0 n)
        linarith
      _ = 4 * (b n * O n) + (24 * C) * b n := by ring
  have hg : Tendsto (fun n => 4 * (b n * O n) + (24 * C) * b n)
      l (𝓝 (4 * L)) := by
    simpa only [mul_zero, add_zero] using
      (hO.const_mul 4).add (hb.const_mul (24 * C))
  have hgbound : ∀ᶠ n in l,
      4 * (b n * O n) + (24 * C) * b n ≤ 4 * L + 1 :=
    hg.eventually_le_const (by linarith)
  have hbounded : IsBoundedUnder (· ≤ ·) l
      ((‖·‖) ∘ fun n => b n * M n) := by
    apply isBoundedUnder_of_eventually_le (a := 4 * L + 1)
    filter_upwards [hgbound, hbM_le] with n hn hMle
    change ‖b n * M n‖ ≤ 4 * L + 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb0 n) (hM0 n))]
    exact hMle.trans hn
  have hprod : Tendsto (fun n => (b n * M n) * (b n * C)) l (𝓝 0) :=
    Filter.isBoundedUnder_le_mul_tendsto_zero hbounded hbC
  have hsqrt : Tendsto (fun n => Real.sqrt ((b n * M n) * (b n * C)))
      l (𝓝 0) := by
    simpa using hprod.sqrt
  have hmajor : Tendsto
      (fun n => b n * C + 2 * Real.sqrt ((b n * M n) * (b n * C))) l (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hbC.add (hsqrt.const_mul 2)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (g := fun n =>
    b n * C + 2 * Real.sqrt ((b n * M n) * (b n * C)))
  · filter_upwards with n
    exact norm_nonneg _
  · filter_upwards [hρ] with n hρn
    calc
      ‖b n * ρ n‖ = b n * |ρ n| := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb0 n)]
      _ ≤ b n * (C + 2 * Real.sqrt (M n * C)) :=
        mul_le_mul_of_nonneg_left hρn (hb0 n)
      _ = b n * C + 2 * Real.sqrt ((b n * M n) * (b n * C)) := by
        have hsqrt_point : Real.sqrt ((b n * M n) * (b n * C)) =
            b n * Real.sqrt (M n * C) := by
          rw [show (b n * M n) * (b n * C) = b n ^ 2 * (M n * C) by ring,
            Real.sqrt_mul (sq_nonneg (b n)), Real.sqrt_sq (hb0 n)]
        rw [hsqrt_point]
        ring
  · exact hmajor

/-- Full-filter changing-observable physical diagonal reduction.  The current
and complete unfinished self/cross residue are controlled by uniform scalar
envelopes, not by replacing `F n` with a fixed corrector. -/
theorem tendsto_normalizedChangingCorrectedSecondMoment_of_occupation
    {ι : Type*} {l : Filter ι} (a : ι → ℝ) (s : ι → ℝ≥0)
    (F : ι → BoundedObservable) (L : ℝ)
    (ha : Tendsto (fun n => (a n ^ 2)⁻¹) l (𝓝 0))
    (hs : ∀ᶠ n in l, 0 < s n)
    (i : Axis) (ω : Environment) (start : Lattice)
    (E C : ℝ) (hcap : ∀ n, completedJumpEnergyCap i (F n) ω start ≤ E)
    (hres : ∀ n, unfinishedJumpL2Bound (F n) ≤ C)
    (hocc : Tendsto (fun n => normalizedFixedTimePhysicalOccupation
      (a n) i (F n) ω start (s n)) l (𝓝 L)) :
    Tendsto (fun n => normalizedCorrectedSecondMoment
      (a n) i (F n) ω start (s n)) l (𝓝 L) := by
  have hcurrent := tendsto_normalizedChangingIntegratedPhysicalDensity
    a s F ha i ω start E hcap
  have hO : Tendsto (fun n => normalizedPhysicalBudget
      (a n) i (F n) ω start (s n)) l (𝓝 L) := by
    have heq : (fun n => normalizedPhysicalBudget (a n) i (F n) ω start (s n)) =
        fun n => normalizedFixedTimePhysicalOccupation (a n) i (F n) ω start (s n) +
          (1 / 2 : ℝ) * normalizedIntegratedPhysicalDensity
            (a n) i (F n) ω start (s n) := by
      funext n
      exact normalizedPhysicalBudget_eq_occupation_add_half_density
        (a n) i (F n) ω start (s n)
    rw [heq]
    simpa using hocc.add (hcurrent.const_mul (1 / 2 : ℝ))
  have hρ : Tendsto (fun n => normalizedUnfinishedResidue
      (a n) i (F n) ω start (s n)) l (𝓝 0) := by
    apply changing_tendsto_normalizedResidue_of_budget
      (C := C) (L := L)
      (b := fun n => (a n ^ 2)⁻¹)
      (O := fun n => physicalCurrentSecondMomentBudget i (F n) ω start (s n))
      (V := fun n => correctedTerminalSecondMoment i (F n) ω start (s n))
      (M := fun n => ∫ z, Complex.normSq
        (stoppedValue (completedJumpRawProcess i (F n) ω start)
          (firstArrivalAfter ((s n : ℝ≥0) : ℝ)) z)
        ∂independentQuenchedLaw ω start)
      (ρ := fun n => ∫ z, unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i (F n) ω start)
          (firstArrivalAfter ((s n : ℝ≥0) : ℝ)) z)
        (realizedUnfinishedCorrection i (F n) ω start (s n) z)
        ∂independentQuenchedLaw ω start)
    · exact ha
    · exact fun n => inv_nonneg.mpr (sq_nonneg (a n))
    · exact fun n => integral_nonneg fun z => Complex.normSq_nonneg _
    · exact hO
    · filter_upwards [hs] with n hn
      have h := correctedTerminalSecondMoment_le_two_budget_add_eleven
        i (F n) ω start hn
      have hbound := hres n
      have hnonneg := unfinishedJumpL2Bound_nonneg (F n)
      calc
        _ ≤ 2 * physicalCurrentSecondMomentBudget i (F n) ω start (s n) +
            11 * unfinishedJumpL2Bound (F n) := h
        _ ≤ 2 * physicalCurrentSecondMomentBudget i (F n) ω start (s n) +
            11 * C := by linarith
    · filter_upwards [hs] with n hn
      have h := integral_normSq_firstArrival_le_two_add_two_unfinishedBound
        i (F n) ω start hn
      have hbound := hres n
      have hnonneg := unfinishedJumpL2Bound_nonneg (F n)
      calc
        _ ≤ 2 * correctedTerminalSecondMoment i (F n) ω start (s n) +
            2 * unfinishedJumpL2Bound (F n) := h
        _ ≤ 2 * correctedTerminalSecondMoment i (F n) ω start (s n) +
            2 * C := by linarith
    · filter_upwards [hs] with n hn
      have h := abs_integral_unfinishedResidue_le i (F n) ω start hn
      have hbound := hres n
      have hM0 : 0 ≤ ∫ z, Complex.normSq
          (stoppedValue (completedJumpRawProcess i (F n) ω start)
            (firstArrivalAfter ((s n : ℝ≥0) : ℝ)) z)
          ∂independentQuenchedLaw ω start :=
        integral_nonneg fun z => Complex.normSq_nonneg _
      calc
        _ ≤ unfinishedJumpL2Bound (F n) + 2 * Real.sqrt
            ((∫ z, Complex.normSq
              (stoppedValue (completedJumpRawProcess i (F n) ω start)
                (firstArrivalAfter ((s n : ℝ≥0) : ℝ)) z)
              ∂independentQuenchedLaw ω start) * unfinishedJumpL2Bound (F n)) := h
        _ ≤ C + 2 * Real.sqrt
            ((∫ z, Complex.normSq
              (stoppedValue (completedJumpRawProcess i (F n) ω start)
                (firstArrivalAfter ((s n : ℝ≥0) : ℝ)) z)
              ∂independentQuenchedLaw ω start) * C) := by
          apply add_le_add hbound
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
          exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbound hM0)
  have hlim := hO.add hρ
  have heq : (fun n => normalizedPhysicalBudget (a n) i (F n) ω start (s n) +
      normalizedUnfinishedResidue (a n) i (F n) ω start (s n)) =ᶠ[l]
      (fun n => normalizedCorrectedSecondMoment (a n) i (F n) ω start (s n)) := by
    filter_upwards [hs] with n hn
    exact (normalizedCorrectedSecondMoment_eq_budget_add_residue
      (a n) i (F n) ω start hn).symm
  simpa using hlim.congr' heq

/-- Real-valued changing correctors inherit the same physical occupation
limit, with no imaginary component left implicit. -/
theorem tendsto_normalizedChangingCorrectedRealSecondMoment_of_occupation
    {ι : Type*} {l : Filter ι} (a : ι → ℝ) (s : ι → ℝ≥0)
    (F : ι → BoundedObservable) (L : ℝ)
    (ha : Tendsto (fun n => (a n ^ 2)⁻¹) l (𝓝 0))
    (hs : ∀ᶠ n in l, 0 < s n)
    (hF : ∀ n, RealValuedObservable (F n))
    (i : Axis) (ω : Environment) (start : Lattice)
    (E C : ℝ) (hcap : ∀ n, completedJumpEnergyCap i (F n) ω start ≤ E)
    (hres : ∀ n, unfinishedJumpL2Bound (F n) ≤ C)
    (hocc : Tendsto (fun n => normalizedFixedTimePhysicalOccupation
      (a n) i (F n) ω start (s n)) l (𝓝 L)) :
    Tendsto (fun n => normalizedCorrectedRealSecondMoment
      (a n) i (F n) ω start (s n)) l (𝓝 L) := by
  have hcomplex := tendsto_normalizedChangingCorrectedSecondMoment_of_occupation
    a s F L ha hs i ω start E C hcap hres hocc
  apply hcomplex.congr'
  filter_upwards with n
  exact (normalizedCorrectedRealSecondMoment_eq_complex_of_realValued
    (hF n) (a n) i ω start (s n)).symm


private abbrev ChangingAnnealedRawSpace :=
  (ℕ → ℝ) × (Environment × (ℕ → Choice))

private def changingAnnealedRawCorrectedValue
    (i : Axis) (F : BoundedObservable) (start : Lattice) (n : ℕ) (t : ℝ)
    (z : ChangingAnnealedRawSpace) : ℂ :=
  rawCorrectedValue z.1 i F z.2.1 start z.2.2 n t

private lemma measurable_changingAnnealedEnvironmentSeen (start : Lattice) (n : ℕ) :
    Measurable (fun z : ChangingAnnealedRawSpace =>
      environmentSeen z.2.1 start z.2.2 n) :=
  (measurable_environmentSeen_joint start n).comp measurable_snd

private lemma measurable_changingAnnealedContinuousCorrectedDrift
    (i : Axis) (F : BoundedObservable) (start : Lattice) (n : ℕ) :
    Measurable (fun z : ChangingAnnealedRawSpace =>
      continuousCorrectedDrift i F z.2.1 start z.2.2 n) := by
  unfold continuousCorrectedDrift
  exact ((measurable_drift i).comp
      (measurable_changingAnnealedEnvironmentSeen start n)).add
    ((measurable_complexEnvironmentGenerator F.measurable).comp
      (measurable_changingAnnealedEnvironmentSeen start n))

private lemma measurable_changingAnnealedCorrectedSkeletonInnovation
    (i : Axis) (F : BoundedObservable) (start : Lattice) (k : ℕ) :
    Measurable (fun z : ChangingAnnealedRawSpace =>
      correctedSkeletonInnovation i F z.2.1 start z.2.2 k) := by
  have hC : Measurable (fun z : ChangingAnnealedRawSpace => z.2.2 k) :=
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  have hx : Measurable (fun z : ChangingAnnealedRawSpace =>
      latticeCoordinate i (spatialJump (z.2.2 k))) :=
    (measurable_of_countable
      (fun c : Choice => latticeCoordinate i (spatialJump c))).comp hC
  have hnext : Measurable (fun z : ChangingAnnealedRawSpace =>
      F.toFun (environmentSeen z.2.1 start z.2.2 (k + 1))) :=
    F.measurable.comp (measurable_changingAnnealedEnvironmentSeen start (k + 1))
  have hcurr : Measurable (fun z : ChangingAnnealedRawSpace =>
      F.toFun (environmentSeen z.2.1 start z.2.2 k)) :=
    F.measurable.comp (measurable_changingAnnealedEnvironmentSeen start k)
  exact ((hx.add hnext).sub hcurr).sub
    ((measurable_changingAnnealedContinuousCorrectedDrift i F start k).div_const 2)

private lemma measurable_changingAnnealedRawCorrectedValue_at_count
    (i : Axis) (F : BoundedObservable) (start : Lattice) (n : ℕ) (t : ℝ) :
    Measurable (changingAnnealedRawCorrectedValue i F start n t) := by
  have hT (k : ℕ) : Measurable (fun z : ChangingAnnealedRawSpace => z.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have hcenter (k : ℕ) : Measurable (fun z : ChangingAnnealedRawSpace =>
      rateTwoCenteredHolding z.1 k) :=
    Complex.measurable_ofReal.comp (measurable_const.sub (hT k))
  have hinnov (k : ℕ) : Measurable (fun z : ChangingAnnealedRawSpace =>
      rawContinuousDynkinInnovation z.1 i F z.2.1 start z.2.2 k) :=
    (measurable_changingAnnealedCorrectedSkeletonInnovation i F start k).add
      ((hcenter k).mul (measurable_changingAnnealedContinuousCorrectedDrift i F start k))
  have hcompleted : Measurable (fun z : ChangingAnnealedRawSpace =>
      completedJumpRawProcess i (F) z.2.1 start n (z.1, z.2.2)) :=
    Finset.measurable_sum _ (fun k _hk => hinnov k)
  have hage : Measurable (fun z : ChangingAnnealedRawSpace =>
      (((t - ∑ k ∈ Finset.range n, z.1 k : ℝ) : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp
      (measurable_const.sub (Finset.measurable_sum _ (fun k _hk => hT k)))
  exact hcompleted.sub
    (hage.mul (measurable_changingAnnealedContinuousCorrectedDrift i F start n))

private lemma measurable_changingAnnealedRawCorrectedValue_uncurried
    (i : Axis) (F : BoundedObservable) (start : Lattice) (t : ℝ) :
    Measurable (fun q : ChangingAnnealedRawSpace × ℕ =>
      changingAnnealedRawCorrectedValue i F start q.2 t q.1) := by
  apply measurable_from_prod_countable_left
  intro n
  exact measurable_changingAnnealedRawCorrectedValue_at_count i F start n t

private lemma measurable_changingAnnealedContinuousCorrectedProcess
    (i : Axis) (F : BoundedObservable) (start : Lattice) (t : ℝ≥0) :
    Measurable (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
      continuousCorrectedProcess (realizedJumpClock z.1) i F z.2.1 start z.2.2
        (t : ℝ)) := by
  have hT : Measurable (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
      (fun k => realizedHoldingTime z.1 k)) :=
    measurable_pi_lambda _ (fun k => (measurable_realizedHoldingTime k).comp measurable_fst)
  have hTC : Measurable (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
      ((fun k => realizedHoldingTime z.1 k), z.2)) := hT.prodMk measurable_snd
  have hn : Measurable (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
      ClockBridge.realizedCount z.1 t) := (measurable_realizedCount t).comp measurable_fst
  have hcomp := (measurable_changingAnnealedRawCorrectedValue_uncurried
    i F start (t : ℝ)).comp (hTC.prodMk hn)
  rw [show (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
      continuousCorrectedProcess (realizedJumpClock z.1) i F z.2.1 start z.2.2
        (t : ℝ)) =
      (fun q : ChangingAnnealedRawSpace × ℕ =>
        changingAnnealedRawCorrectedValue i F start q.2 (t : ℝ) q.1) ∘
      (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
        (((fun k => realizedHoldingTime z.1 k), z.2),
          ClockBridge.realizedCount z.1 t)) by
    funext z
    exact continuousCorrectedProcess_realized_eq_rawCorrectedValue
      i F z.2.1 start t (z.1, z.2.2)]
  exact hcomp

private lemma measurable_changingJointCorrectedProcess_re
    (i : Axis) (F : BoundedObservable) (start : Lattice) (t : ℝ≥0) :
    Measurable (fun q : Environment × QuenchedSpace =>
      (continuousCorrectedProcess (realizedJumpClock q.2.1) i F q.1 start q.2.2
        (t : ℝ)).re) := by
  let r : Environment × QuenchedSpace →
      RateTwoClockSpace × (Environment × (ℕ → Choice)) :=
    fun q => (q.2.1, (q.1, q.2.2))
  have hr : Measurable r :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have h := (measurable_changingAnnealedContinuousCorrectedProcess i F start t).comp hr
  exact Complex.continuous_re.measurable.comp h

/-- Environment measurability of the quenched normalized second moment for
any member of a changing observable family.  The proof uses the actual finite
raw corrected process, including the unfinished holding term. -/
theorem stronglyMeasurable_changingNormalizedCorrectedRealSecondMoment_environment
    (a : ℝ) (i : Axis) (F : BoundedObservable) (start : Lattice) (T : ℝ≥0) :
    StronglyMeasurable (fun ω =>
      normalizedCorrectedRealSecondMoment a i F ω start T) := by
  let H : Environment × QuenchedSpace → ℝ := fun q =>
    ((continuousCorrectedProcess (realizedJumpClock q.2.1) i F q.1 start q.2.2
      (T : ℝ)).re) ^ 2
  have hH : StronglyMeasurable H :=
    ((measurable_changingJointCorrectedProcess_re i F start T).pow_const 2).stronglyMeasurable
  have hinner : StronglyMeasurable (fun ω => ∫ z,
      ((continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2
        (T : ℝ)).re) ^ 2 ∂independentQuenchedLaw ω start) := by
    have h := hH.integral_kernel_prod_right' (κ := quenchedClockSkeletonKernel start)
    simpa only [quenchedClockSkeletonKernel_apply, H] using h
  exact hinner.const_mul ((a ^ 2)⁻¹)

/-- **Changing-observable annealed occupation-to-moment reduction.**  At each
terminal time the statistical quantities use the same `F T`.  Current endpoint
and unfinished self/cross residue terms vanish by the changing physical
second-moment theorem above; only the occupation limit, scalar envelopes and
integration dominant are assumed here. -/
theorem tendsto_integral_annealedChangingCorrectedTerminalCoordinate_sq_of_occupation
    (D : StationaryModel) (sbar : ℝ → ℝ) (F : ℝ≥0 → BoundedObservable)
    (hF : ∀ T, RealValuedObservable (F T)) (L : ℝ)
    (hscale : Tendsto (fun T : ℝ≥0 => ((paperSpatialScale sbar T) ^ 2)⁻¹)
      atTop (𝓝 0))
    (i : Axis) (E C : ℝ)
    (hcap : ∀ (ω : Environment) (T : ℝ≥0),
      completedJumpEnergyCap i (F T) ω 0 ≤ E)
    (hres : ∀ T, unfinishedJumpL2Bound (F T) ≤ C)
    (hM : ∀ T : ℝ≥0, MemLp (fun z =>
      annealedChangingCorrectedTerminalCoordinate F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (b : Environment → ℝ) (hbint : Integrable b D.π)
    (hb : ∀ᶠ T : ℝ≥0 in atTop, ∀ᵐ ω ∂D.π,
      ‖normalizedCorrectedRealSecondMoment (paperSpatialScale sbar T)
        i (F T) ω 0 T‖ ≤ b ω)
    (hocc : ∀ᵐ ω ∂D.π, Tendsto
      (fun T : ℝ≥0 => normalizedFixedTimePhysicalOccupation
        (paperSpatialScale sbar T) i (F T) ω 0 T) atTop (𝓝 L)) :
    Tendsto (fun T : ℝ≥0 => ∫ z,
      (annealedChangingCorrectedTerminalCoordinate F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 L) := by
  have hpos : ∀ᶠ T : ℝ≥0 in atTop, 0 < T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
    exact hT
  have hlim : ∀ᵐ ω ∂D.π, Tendsto
      (fun T : ℝ≥0 => normalizedCorrectedRealSecondMoment
        (paperSpatialScale sbar T) i (F T) ω 0 T) atTop (𝓝 L) := by
    filter_upwards [hocc] with ω hω
    exact tendsto_normalizedChangingCorrectedRealSecondMoment_of_occupation
      (fun T : ℝ≥0 => paperSpatialScale sbar T) (fun T : ℝ≥0 => T) F L
      hscale hpos hF i ω 0 E C (hcap ω) hres hω
  have hdct : Tendsto
      (fun T : ℝ≥0 => ∫ ω, normalizedCorrectedRealSecondMoment
        (paperSpatialScale sbar T) i (F T) ω 0 T ∂D.π) atTop (𝓝 L) := by
    have hmain := tendsto_integral_filter_of_dominated_convergence
      (μ := D.π) (l := atTop) (F := fun (T : ℝ≥0) (ω : Environment) =>
        normalizedCorrectedRealSecondMoment (paperSpatialScale sbar T)
          i (F T) ω 0 T)
      (f := fun _ : Environment => L) b
      (Eventually.of_forall (fun T =>
        (stronglyMeasurable_changingNormalizedCorrectedRealSecondMoment_environment
          (paperSpatialScale sbar T) i (F T) 0 T).aestronglyMeasurable))
      hb hbint hlim
    simpa using hmain
  have heq : (fun T : ℝ≥0 => ∫ z,
      (annealedChangingCorrectedTerminalCoordinate F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) =
      (fun T : ℝ≥0 => ∫ ω, normalizedCorrectedRealSecondMoment
        (paperSpatialScale sbar T) i (F T) ω 0 T ∂D.π) := by
    funext T
    exact integral_annealedCorrectedTerminalCoordinate_sq_eq_mixture
      D sbar (F T) T i (hM T)
  rw [heq]
  exact hdct

end

end SquareIce.FullPlaneWalk.ChangingCorrectedPhysicalOccupation
