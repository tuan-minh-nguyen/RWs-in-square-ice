/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.QuenchedJ1TerminalL2Covariance
import SquareIce.Probability.PhysicalNormalizedDiagonalBracket

/-!
# Real corrected terminal moments from physical occupation

The terminal covariance interface uses real coordinates of the complex
corrected process.  This file separates the real and imaginary second moments,
then transports the physical occupation/current/unfinished-residue argument to
the real corrected terminal moment on the full `ℝ≥0` filter.  An annealed
mixture identity expresses the resulting quenched moment in exactly the
coordinates consumed by `QuenchedJ1TerminalL2Covariance`.

A real-valued bounded observable makes the imaginary term identically zero.
For such an observable, an almost-everywhere quenched occupation limit and an
integrable dominant imply the annealed real corrected terminal second-moment
limit.  No diagonal-sum polarization, off-diagonal limit, terminal
corrector/drift residual estimate, tightness, or QIP conclusion is supplied.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology ProbabilityTheory ComplexConjugate

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace SquareIce.FullPlaneWalk.PhysicalCorrectedTerminalRealMoment

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.PhysicalSecondMomentEnvelope
open SquareIce.FullPlaneWalk.PhysicalNormalizedDiagonalBracket
open SquareIce.FullPlaneWalk.QuenchedJ1

/-- A bounded complex observable which takes only real values.  The physical
cell correctors are real scalar functions bundled into this complex type. -/
def RealValuedObservable (F : BoundedObservable) : Prop :=
  ∀ ω, (F.toFun ω).im = 0

private lemma im_drift (i : Axis) (ω : Environment) : (drift i ω).im = 0 := by
  simp [drift]

private lemma im_continuousCorrectedDrift_of_realValued
    {F : BoundedObservable} (hF : RealValuedObservable F)
    (i : Axis) (ω : Environment) (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    (continuousCorrectedDrift i F ω start C n).im = 0 := by
  rw [continuousCorrectedDrift, Complex.add_im, im_drift, zero_add,
    complexEnvironmentGenerator_im]
  have hF' (η : Environment) : (F.toFun η).im = 0 := hF η
  simp_rw [hF']
  simp [environmentGenerator]

/-- The entire continuous corrected process is real-valued whenever its
bounded corrector is real-valued.  This includes the unfinished occupation
integral and the regular/fallback clock, with no probabilistic hypothesis. -/
theorem im_continuousCorrectedProcess_of_realValued
    {F : BoundedObservable} (hF : RealValuedObservable F)
    (clock : JumpClock) (i : Axis) (ω : Environment) (start : Lattice)
    (C : ℕ → Choice) (t : ℝ) :
    (continuousCorrectedProcess clock i F ω start C t).im = 0 := by
  have hF' (η : Environment) : (F.toFun η).im = 0 := hF η
  unfold continuousCorrectedProcess continuousCorrectedState
  have hdrift (u : ℝ) :
      (continuousCorrectedDrift i F ω start C (clock.count u)).im = 0 :=
    im_continuousCorrectedDrift_of_realValued hF i ω start C (clock.count u)
  have hi : IntervalIntegrable
      (fun u => continuousCorrectedDrift i F ω start C (clock.count u))
      volume 0 t :=
    clock.intervalIntegrable_subordinate
      (fun n => continuousCorrectedDrift i F ω start C n) 0 t
  have him := intervalIntegral.intervalIntegral_im hi
  change (∫ u in (0 : ℝ)..t, (continuousCorrectedDrift i F ω start C
    (clock.count u)).im) = (∫ u in (0 : ℝ)..t, continuousCorrectedDrift i F ω start C
      (clock.count u)).im at him
  simp_rw [hdrift] at him
  simp only [intervalIntegral.integral_zero, Complex.zero_im] at him
  have him0 : (∫ u in (0 : ℝ)..t, continuousCorrectedDrift i F ω start C
      (clock.count u)).im = 0 := him.symm
  have hlattice : (latticeCoordinate i (displacement start C (clock.count t))).im = 0 := by
    fin_cases i <;> rfl
  simp [Complex.sub_im, Complex.add_im, hF', him0, hlattice]

/-- Real-part second moment of the literal corrected coordinate at time `s`. -/
noncomputable def correctedTerminalRealSecondMoment
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : ℝ :=
  ∫ z, ((continuousCorrectedProcess (realizedJumpClock z.1)
    i F ω start z.2 (s : ℝ)).re) ^ 2 ∂independentQuenchedLaw ω start

/-- Imaginary-part second moment at the same time and on the same fibre. -/
noncomputable def correctedTerminalImagSecondMoment
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : ℝ :=
  ∫ z, ((continuousCorrectedProcess (realizedJumpClock z.1)
    i F ω start z.2 (s : ℝ)).im) ^ 2 ∂independentQuenchedLaw ω start

private lemma memLp_realizedContinuousCorrectedProcess_re_im
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    MemLp (fun z => (continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ)).re) 2 (independentQuenchedLaw ω start) ∧
    MemLp (fun z => (continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ)).im) 2 (independentQuenchedLaw ω start) := by
  have h := memLp_realizedContinuousCorrectedProcess_two i F ω start s
  exact ⟨h.re, h.im⟩

/-- Exact real/imaginary partition of the physical complex second moment. -/
theorem correctedTerminalRealSecondMoment_add_imag
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    correctedTerminalRealSecondMoment i F ω start s +
      correctedTerminalImagSecondMoment i F ω start s =
    correctedTerminalSecondMoment i F ω start s := by
  obtain ⟨hre, him⟩ := memLp_realizedContinuousCorrectedProcess_re_im i F ω start s
  have hre2 : Integrable (fun z => ((continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ)).re) ^ 2) (independentQuenchedLaw ω start) :=
    (memLp_two_iff_integrable_sq hre.1).mp hre
  have him2 : Integrable (fun z => ((continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ)).im) ^ 2) (independentQuenchedLaw ω start) :=
    (memLp_two_iff_integrable_sq him.1).mp him
  unfold correctedTerminalRealSecondMoment correctedTerminalImagSecondMoment
    correctedTerminalSecondMoment
  rw [← integral_add hre2 him2]
  apply integral_congr_ae
  filter_upwards with z
  rw [Complex.normSq_apply]
  ring

/-- For a real-valued corrector the physical complex terminal moment is
exactly the real-part second moment; no imaginary residue is hidden. -/
theorem correctedTerminalRealSecondMoment_eq_of_realValued
    {F : BoundedObservable} (hF : RealValuedObservable F)
    (i : Axis) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    correctedTerminalRealSecondMoment i F ω start s =
      correctedTerminalSecondMoment i F ω start s := by
  have him : correctedTerminalImagSecondMoment i F ω start s = 0 := by
    unfold correctedTerminalImagSecondMoment
    simp [im_continuousCorrectedProcess_of_realValued hF]
  have h := correctedTerminalRealSecondMoment_add_imag i F ω start s
  rw [him, add_zero] at h
  exact h

/-- Inverse-square normalized real terminal corrected second moment. -/
noncomputable def normalizedCorrectedRealSecondMoment
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s : ℝ≥0) : ℝ :=
  (a ^ 2)⁻¹ * correctedTerminalRealSecondMoment i F ω start s

/-- Normalization preserves the exact real/imaginary partition. -/
theorem normalizedCorrectedRealSecondMoment_eq_complex_of_realValued
    {F : BoundedObservable} (hF : RealValuedObservable F)
    (a : ℝ) (i : Axis) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    normalizedCorrectedRealSecondMoment a i F ω start s =
      normalizedCorrectedSecondMoment a i F ω start s := by
  unfold normalizedCorrectedRealSecondMoment normalizedCorrectedSecondMoment
  rw [correctedTerminalRealSecondMoment_eq_of_realValued hF]


private lemma tendsto_normalizedResidue_of_budget_filter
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
      (fun n => b n * C + 2 * Real.sqrt ((b n * M n) * (b n * C)))
      l (𝓝 0) := by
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

/-- The current-density endpoint term vanishes on every filter, not just on
natural-number sequences. -/
private lemma tendsto_normalizedIntegratedPhysicalDensity_filter
    {ι : Type*} {l : Filter ι} (a : ι → ℝ) (s : ι → ℝ≥0)
    (ha : Tendsto (fun n => (a n ^ 2)⁻¹) l (𝓝 0))
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Tendsto (fun n => normalizedIntegratedPhysicalDensity (a n) i F ω start (s n))
      l (𝓝 0) := by
  let P := fun (_n : ι) => independentQuenchedLaw ω start
  let D := fun (n : ι) => ∫ z, realizedPhysicalJumpBracketDensity i F ω start (s n) z ∂P n
  have hDint (n : ι) : Integrable
      (realizedPhysicalJumpBracketDensity i F ω start (s n)) (P n) := by
    apply Integrable.of_bound
      (measurable_realizedPhysicalJumpBracketDensity i F ω start (s n)).aestronglyMeasurable
      (2 * completedJumpEnergyCap i F ω start)
    filter_upwards with z
    exact norm_realizedPhysicalJumpBracketDensity_le i F ω start (s n) z
  have hD0 (n : ι) : 0 ≤ D n := integral_nonneg fun z =>
    realizedPhysicalJumpBracketDensity_nonneg i F ω start (s n) z
  have hDle (n : ι) : D n ≤ 2 * completedJumpEnergyCap i F ω start := by
    calc
      D n ≤ ∫ _z, 2 * completedJumpEnergyCap i F ω start ∂P n := by
        apply integral_mono (hDint n) (integrable_const _)
        intro z
        rw [← Real.norm_of_nonneg
          (realizedPhysicalJumpBracketDensity_nonneg i F ω start (s n) z)]
        exact norm_realizedPhysicalJumpBracketDensity_le i F ω start (s n) z
      _ = 2 * completedJumpEnergyCap i F ω start := by rw [integral_const, probReal_univ, one_smul]
  apply squeeze_zero (fun n => mul_nonneg (inv_nonneg.mpr (sq_nonneg (a n))) (hD0 n))
    (fun n => mul_le_mul_of_nonneg_left (hDle n) (inv_nonneg.mpr (sq_nonneg (a n))))
  simpa using ha.mul_const (2 * completedJumpEnergyCap i F ω start)

/-- Full-filter form of the physical diagonal theorem.  Positive times are
needed only eventually; the current endpoint and the complete unfinished
self/cross residue are both proved to vanish. -/
private lemma tendsto_normalizedCorrectedSecondMoment_of_occupation_filter
    {ι : Type*} {l : Filter ι} (a : ι → ℝ) (s : ι → ℝ≥0) (L : ℝ)
    (ha : Tendsto (fun n => (a n ^ 2)⁻¹) l (𝓝 0))
    (hs : ∀ᶠ n in l, 0 < s n)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hocc : Tendsto
      (fun n => normalizedFixedTimePhysicalOccupation (a n) i F ω start (s n))
      l (𝓝 L)) :
    Tendsto (fun n => normalizedCorrectedSecondMoment (a n) i F ω start (s n))
      l (𝓝 L) := by
  have hcurrent := tendsto_normalizedIntegratedPhysicalDensity_filter a s ha i F ω start
  have hO : Tendsto (fun n => normalizedPhysicalBudget (a n) i F ω start (s n))
      l (𝓝 L) := by
    have heq : (fun n => normalizedPhysicalBudget (a n) i F ω start (s n)) =
        fun n => normalizedFixedTimePhysicalOccupation (a n) i F ω start (s n) +
          (1 / 2 : ℝ) * normalizedIntegratedPhysicalDensity (a n) i F ω start (s n) := by
      funext n
      exact normalizedPhysicalBudget_eq_occupation_add_half_density
        (a n) i F ω start (s n)
    rw [heq]
    simpa using hocc.add (hcurrent.const_mul (1 / 2 : ℝ))
  have hρ : Tendsto (fun n => normalizedUnfinishedResidue (a n) i F ω start (s n))
      l (𝓝 0) := by
    apply tendsto_normalizedResidue_of_budget_filter
      (C := unfinishedJumpL2Bound F) (L := L)
      (b := fun n => (a n ^ 2)⁻¹)
      (O := fun n => physicalCurrentSecondMomentBudget i F ω start (s n))
      (V := fun n => correctedTerminalSecondMoment i F ω start (s n))
      (M := fun n => ∫ z, Complex.normSq
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter ((s n : ℝ≥0) : ℝ)) z)
        ∂independentQuenchedLaw ω start)
      (ρ := fun n => ∫ z, unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter ((s n : ℝ≥0) : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start (s n) z)
        ∂independentQuenchedLaw ω start)
    · exact ha
    · exact fun n => inv_nonneg.mpr (sq_nonneg (a n))
    · exact fun n => integral_nonneg fun z => Complex.normSq_nonneg _
    · exact hO
    · filter_upwards [hs] with n hn
      exact correctedTerminalSecondMoment_le_two_budget_add_eleven i F ω start hn
    · filter_upwards [hs] with n hn
      exact integral_normSq_firstArrival_le_two_add_two_unfinishedBound i F ω start hn
    · filter_upwards [hs] with n hn
      exact abs_integral_unfinishedResidue_le i F ω start hn
  have hlim := hO.add hρ
  have heq : (fun n => normalizedPhysicalBudget (a n) i F ω start (s n) +
      normalizedUnfinishedResidue (a n) i F ω start (s n)) =ᶠ[l]
      (fun n => normalizedCorrectedSecondMoment (a n) i F ω start (s n)) := by
    filter_upwards [hs] with n hn
    exact (normalizedCorrectedSecondMoment_eq_budget_add_residue
      (a n) i F ω start hn).symm
  have hlim' := hlim.congr' heq
  simpa using hlim'

/-- Real-valued corrected terminal second moments inherit the full-filter
physical occupation limit.  This theorem keeps the actual scale and the
quenched law fixed and makes no statement about annealing or covariance. -/
theorem tendsto_normalizedCorrectedRealSecondMoment_of_occupation
    {ι : Type*} {l : Filter ι} (a : ι → ℝ) (s : ι → ℝ≥0) (L : ℝ)
    (ha : Tendsto (fun n => (a n ^ 2)⁻¹) l (𝓝 0))
    (hs : ∀ᶠ n in l, 0 < s n)
    {F : BoundedObservable} (hF : RealValuedObservable F)
    (i : Axis) (ω : Environment) (start : Lattice)
    (hocc : Tendsto
      (fun n => normalizedFixedTimePhysicalOccupation (a n) i F ω start (s n))
      l (𝓝 L)) :
    Tendsto (fun n => normalizedCorrectedRealSecondMoment (a n) i F ω start (s n))
      l (𝓝 L) := by
  have hcomplex := tendsto_normalizedCorrectedSecondMoment_of_occupation_filter
    a s L ha hs i F ω start hocc
  have heq : (fun n => normalizedCorrectedRealSecondMoment (a n) i F ω start (s n)) =
      (fun n => normalizedCorrectedSecondMoment (a n) i F ω start (s n)) := by
    funext n
    exact normalizedCorrectedRealSecondMoment_eq_complex_of_realValued hF
      (a n) i ω start (s n)
  rw [heq]
  exact hcomplex


private abbrev AnnealedRawSpace := (ℕ → ℝ) × (Environment × (ℕ → Choice))

private def annealedRawCorrectedValue
    (i : Axis) (F : BoundedObservable) (start : Lattice) (n : ℕ) (t : ℝ)
    (z : AnnealedRawSpace) : ℂ :=
  rawCorrectedValue z.1 i F z.2.1 start z.2.2 n t

private lemma measurable_annealedEnvironmentSeen (start : Lattice) (n : ℕ) :
    Measurable (fun z : AnnealedRawSpace => environmentSeen z.2.1 start z.2.2 n) :=
  (measurable_environmentSeen_joint start n).comp measurable_snd

private lemma measurable_annealedContinuousCorrectedDrift
    (i : Axis) (F : BoundedObservable) (start : Lattice) (n : ℕ) :
    Measurable (fun z : AnnealedRawSpace =>
      continuousCorrectedDrift i F z.2.1 start z.2.2 n) := by
  unfold continuousCorrectedDrift
  exact ((measurable_drift i).comp (measurable_annealedEnvironmentSeen start n)).add
    ((measurable_complexEnvironmentGenerator F.measurable).comp
      (measurable_annealedEnvironmentSeen start n))

private lemma measurable_annealedCorrectedSkeletonInnovation
    (i : Axis) (F : BoundedObservable) (start : Lattice) (k : ℕ) :
    Measurable (fun z : AnnealedRawSpace =>
      correctedSkeletonInnovation i F z.2.1 start z.2.2 k) := by
  have hC : Measurable (fun z : AnnealedRawSpace => z.2.2 k) :=
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  have hx : Measurable (fun z : AnnealedRawSpace =>
      latticeCoordinate i (spatialJump (z.2.2 k))) :=
    (measurable_of_countable (fun c : Choice => latticeCoordinate i (spatialJump c))).comp hC
  have hnext : Measurable (fun z : AnnealedRawSpace =>
      F.toFun (environmentSeen z.2.1 start z.2.2 (k + 1))) :=
    F.measurable.comp (measurable_annealedEnvironmentSeen start (k + 1))
  have hcurr : Measurable (fun z : AnnealedRawSpace =>
      F.toFun (environmentSeen z.2.1 start z.2.2 k)) :=
    F.measurable.comp (measurable_annealedEnvironmentSeen start k)
  exact ((hx.add hnext).sub hcurr).sub
    ((measurable_annealedContinuousCorrectedDrift i F start k).div_const 2)

private lemma measurable_annealedRawCorrectedValue_at_count
    (i : Axis) (F : BoundedObservable) (start : Lattice) (n : ℕ) (t : ℝ) :
    Measurable (annealedRawCorrectedValue i F start n t) := by
  have hT (k : ℕ) : Measurable (fun z : AnnealedRawSpace => z.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have hcenter (k : ℕ) : Measurable (fun z : AnnealedRawSpace =>
      rateTwoCenteredHolding z.1 k) := by
    exact Complex.measurable_ofReal.comp (measurable_const.sub (hT k))
  have hinnov (k : ℕ) : Measurable (fun z : AnnealedRawSpace =>
      rawContinuousDynkinInnovation z.1 i F z.2.1 start z.2.2 k) := by
    exact (measurable_annealedCorrectedSkeletonInnovation i F start k).add
      ((hcenter k).mul (measurable_annealedContinuousCorrectedDrift i F start k))
  have hcompleted : Measurable (fun z : AnnealedRawSpace =>
      completedJumpRawProcess i F z.2.1 start n (z.1, z.2.2)) := by
    exact Finset.measurable_sum _ (fun k _hk => hinnov k)
  have hage : Measurable (fun z : AnnealedRawSpace =>
      (((t - ∑ k ∈ Finset.range n, z.1 k : ℝ) : ℝ) : ℂ)) := by
    exact Complex.measurable_ofReal.comp
      (measurable_const.sub (Finset.measurable_sum _ (fun k _hk => hT k)))
  exact hcompleted.sub
    (hage.mul (measurable_annealedContinuousCorrectedDrift i F start n))

private lemma measurable_annealedRawCorrectedValue_uncurried
    (i : Axis) (F : BoundedObservable) (start : Lattice) (t : ℝ) :
    Measurable (fun q : AnnealedRawSpace × ℕ =>
      annealedRawCorrectedValue i F start q.2 t q.1) := by
  apply measurable_from_prod_countable_left
  intro n
  exact measurable_annealedRawCorrectedValue_at_count i F start n t

private lemma measurable_annealedContinuousCorrectedProcess
    (i : Axis) (F : BoundedObservable) (start : Lattice) (t : ℝ≥0) :
    Measurable (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
      continuousCorrectedProcess (realizedJumpClock z.1) i F z.2.1 start z.2.2
        (t : ℝ)) := by
  have hT : Measurable (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
      (fun k => realizedHoldingTime z.1 k)) := by
    exact measurable_pi_lambda _ (fun k =>
      (measurable_realizedHoldingTime k).comp measurable_fst)
  have hTC : Measurable (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
      ((fun k => realizedHoldingTime z.1 k), z.2)) := hT.prodMk measurable_snd
  have hn : Measurable (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
      ClockBridge.realizedCount z.1 t) :=
    (measurable_realizedCount t).comp measurable_fst
  have hcomp := (measurable_annealedRawCorrectedValue_uncurried i F start (t : ℝ)).comp
    (hTC.prodMk hn)
  rw [show (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
      continuousCorrectedProcess (realizedJumpClock z.1) i F z.2.1 start z.2.2
        (t : ℝ)) =
      (fun q : AnnealedRawSpace × ℕ =>
        annealedRawCorrectedValue i F start q.2 (t : ℝ) q.1) ∘
      (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
        (((fun k => realizedHoldingTime z.1 k), z.2),
          ClockBridge.realizedCount z.1 t)) by
    funext z
    exact continuousCorrectedProcess_realized_eq_rawCorrectedValue
      i F z.2.1 start t (z.1, z.2.2)]
  exact hcomp

private lemma measurable_jointCorrectedProcess_re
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
  have h := (measurable_annealedContinuousCorrectedProcess i F start t).comp hr
  exact Complex.continuous_re.measurable.comp h

/-- Reassociate the actual annealed sample without forgetting its recorded
environment. -/
private def splitAnnealedEnvironment
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) :
    Environment × QuenchedSpace :=
  (z.2.1, (z.1, z.2.2))

private lemma measurable_splitAnnealedEnvironment :
    Measurable splitAnnealedEnvironment :=
  (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

private lemma map_splitAnnealedEnvironment_independentAnnealedLaw
    (D : StationaryModel) (start : Lattice) :
    (independentAnnealedLaw D start).map splitAnnealedEnvironment =
      D.π ⊗ₘ quenchedClockSkeletonKernel start := by
  refine Measure.ext_of_lintegral _ fun Φ hΦ => ?_
  rw [lintegral_map hΦ measurable_splitAnnealedEnvironment]
  have hcomp : Measurable (fun z => Φ (splitAnnealedEnvironment z)) := by
    simpa only [Function.comp_def] using hΦ.comp measurable_splitAnnealedEnvironment
  calc
    (∫⁻ z, Φ (splitAnnealedEnvironment z) ∂independentAnnealedLaw D start) =
        ∫⁻ g, ∫⁻ ω, ∫⁻ C, Φ (ω, (g, C)) ∂skeletonLaw ω start ∂D.π
          ∂rateTwoGapLaw := by
      unfold independentAnnealedLaw
      rw [lintegral_prod _ hcomp.aemeasurable]
      have htonelli (g : RateTwoClockSpace) :
          (∫⁻ x : Environment × (ℕ → Choice), Φ (x.1, (g, x.2))
            ∂annealedSkeletonLaw D start) =
            ∫⁻ ω, ∫⁻ C, Φ (ω, (g, C)) ∂skeletonLaw ω start ∂D.π := by
        exact Measure.lintegral_compProd (by fun_prop)
      simp only [splitAnnealedEnvironment]
      simp_rw [htonelli]
    _ = ∫⁻ ω, ∫⁻ g, ∫⁻ C, Φ (ω, (g, C)) ∂skeletonLaw ω start
          ∂rateTwoGapLaw ∂D.π := by
      let H : RateTwoClockSpace × Environment → ℝ≥0∞ := fun q =>
        ∫⁻ C, Φ (q.2, (q.1, C)) ∂skeletonLaw q.2 start
      have hinner : Measurable (fun q : (RateTwoClockSpace × Environment) × (ℕ → Choice) =>
          Φ (q.1.2, (q.1.1, q.2))) :=
        hΦ.comp (by fun_prop)
      have hH : Measurable H := by
        exact Measurable.lintegral_kernel_prod_right
          (κ := (skeletonKernel start).prodMkLeft RateTwoClockSpace) hinner
      change (∫⁻ g, ∫⁻ ω, H (g, ω) ∂D.π ∂rateTwoGapLaw) =
        ∫⁻ ω, ∫⁻ g, H (g, ω) ∂rateTwoGapLaw ∂D.π
      rw [← lintegral_prod H hH.aemeasurable,
        lintegral_prod_symm H hH.aemeasurable]
    _ = ∫⁻ z, Φ z ∂(D.π ⊗ₘ quenchedClockSkeletonKernel start) := by
      rw [Measure.lintegral_compProd hΦ]
      apply lintegral_congr
      intro ω
      rw [quenchedClockSkeletonKernel_apply, independentQuenchedLaw,
        lintegral_prod _ (by fun_prop)]

private lemma integral_annealedCorrectedTerminalCoordinate_sq_eq_aux
    (D : StationaryModel) (sbar : ℝ → ℝ) (F : BoundedObservable)
    (T : ℝ≥0) (i : Axis)
    (hM : MemLp (fun z => annealedCorrectedTerminalCoordinate F sbar T i z) 2
      (independentAnnealedLaw D 0)) :
    (∫ z, (annealedCorrectedTerminalCoordinate F sbar T i z) ^ 2
      ∂independentAnnealedLaw D 0) =
    ∫ ω, normalizedCorrectedRealSecondMoment (paperSpatialScale sbar T)
      i F ω 0 T ∂D.π := by
  let a := paperSpatialScale sbar T
  let H : Environment × QuenchedSpace → ℝ := fun q =>
    ((continuousCorrectedProcess (realizedJumpClock q.2.1) i F q.1 0 q.2.2
      (T : ℝ)).re) ^ 2
  have hH : StronglyMeasurable H :=
    ((measurable_jointCorrectedProcess_re i F 0 T).pow_const 2).stronglyMeasurable
  have hG : StronglyMeasurable (fun q : Environment × QuenchedSpace =>
      (a⁻¹ * (continuousCorrectedProcess (realizedJumpClock q.2.1) i F q.1 0 q.2.2
        (T : ℝ)).re) ^ 2) :=
    ((measurable_const.mul (measurable_jointCorrectedProcess_re i F 0 T)).pow_const 2).stronglyMeasurable
  have hInt : Integrable (fun z => (annealedCorrectedTerminalCoordinate F sbar T i z) ^ 2)
      (independentAnnealedLaw D 0) :=
    (memLp_two_iff_integrable_sq hM.1).mp hM
  have hIntMap : Integrable (fun q : Environment × QuenchedSpace =>
      (a⁻¹ * (continuousCorrectedProcess (realizedJumpClock q.2.1) i F q.1 0 q.2.2
        (T : ℝ)).re) ^ 2) (D.π ⊗ₘ quenchedClockSkeletonKernel 0) := by
    rw [← map_splitAnnealedEnvironment_independentAnnealedLaw D 0]
    apply (integrable_map_measure hG.aestronglyMeasurable
      measurable_splitAnnealedEnvironment.aemeasurable).2
    exact hInt
  change (∫ z, (a⁻¹ * (continuousCorrectedProcess (realizedJumpClock z.1) i F z.2.1 0 z.2.2
      (T : ℝ)).re) ^ 2 ∂independentAnnealedLaw D 0) = _
  change (∫ z, (a⁻¹ * (continuousCorrectedProcess
      (realizedJumpClock (splitAnnealedEnvironment z).2.1) i F
      (splitAnnealedEnvironment z).1 0 (splitAnnealedEnvironment z).2.2 (T : ℝ)).re) ^ 2
    ∂independentAnnealedLaw D 0) = _
  rw [← integral_map measurable_splitAnnealedEnvironment.aemeasurable hG.aestronglyMeasurable,
    map_splitAnnealedEnvironment_independentAnnealedLaw,
    Measure.integral_compProd hIntMap]
  apply integral_congr_ae
  filter_upwards with ω
  rw [quenchedClockSkeletonKernel_apply]
  unfold normalizedCorrectedRealSecondMoment correctedTerminalRealSecondMoment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← inv_pow]
  ring

/-- Exact annealed mixture of the real corrected terminal second moment.
The identity holds at every nonnegative time, including scale zero. -/
theorem integral_annealedCorrectedTerminalCoordinate_sq_eq_mixture
    (D : StationaryModel) (sbar : ℝ → ℝ) (F : BoundedObservable)
    (T : ℝ≥0) (i : Axis)
    (hM : MemLp (fun z => annealedCorrectedTerminalCoordinate F sbar T i z) 2
      (independentAnnealedLaw D 0)) :
    (∫ z, (annealedCorrectedTerminalCoordinate F sbar T i z) ^ 2
      ∂independentAnnealedLaw D 0) =
    ∫ ω, normalizedCorrectedRealSecondMoment (paperSpatialScale sbar T)
      i F ω 0 T ∂D.π :=
  integral_annealedCorrectedTerminalCoordinate_sq_eq_aux D sbar F T i hM

private lemma measurable_normalizedCorrectedRealSecondMoment_environment
    (a : ℝ) (i : Axis) (F : BoundedObservable) (start : Lattice) (T : ℝ≥0) :
    StronglyMeasurable (fun ω => normalizedCorrectedRealSecondMoment a i F ω start T) := by
  let H : Environment × QuenchedSpace → ℝ := fun q =>
    ((continuousCorrectedProcess (realizedJumpClock q.2.1) i F q.1 start q.2.2
      (T : ℝ)).re) ^ 2
  have hH : StronglyMeasurable H :=
    ((measurable_jointCorrectedProcess_re i F start T).pow_const 2).stronglyMeasurable
  have hinner : StronglyMeasurable (fun ω => ∫ z,
      ((continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2
        (T : ℝ)).re) ^ 2 ∂independentQuenchedLaw ω start) := by
    have h := hH.integral_kernel_prod_right' (κ := quenchedClockSkeletonKernel start)
    simpa only [quenchedClockSkeletonKernel_apply, H] using h
  exact hinner.const_mul ((a ^ 2)⁻¹)


/-- **Annealed real corrected terminal moments from actual physical
occupation.**  On almost every environment, the quenched normalized occupation
is assumed to converge to `L` on the literal `ℝ≥0` filter.  The physical
argument supplies the current and unfinished-residue limits.  A single
integrable environment dominant then gives the annealed corrected moment
limit in precisely the real coordinates used by the covariance reduction.

The dominant is an integration premise, not an assumed version of the desired
limit.  The diagonal-sum moment, off-diagonal moments and the separate
walk-minus-corrected corrector/drift residual remain outside this theorem. -/
theorem tendsto_integral_annealedCorrectedTerminalCoordinate_sq_of_occupation
    (D : StationaryModel) (sbar : ℝ → ℝ) {F : BoundedObservable}
    (hF : RealValuedObservable F) (L : ℝ)
    (hscale : Tendsto (fun T : ℝ≥0 => ((paperSpatialScale sbar T) ^ 2)⁻¹)
      atTop (𝓝 0))
    (i : Axis)
    (hM : ∀ T : ℝ≥0,
      MemLp (fun z => annealedCorrectedTerminalCoordinate F sbar T i z) 2
        (independentAnnealedLaw D 0))
    (b : Environment → ℝ) (hbint : Integrable b D.π)
    (hb : ∀ᶠ T : ℝ≥0 in atTop, ∀ᵐ ω ∂D.π,
      ‖normalizedCorrectedRealSecondMoment (paperSpatialScale sbar T)
        i F ω 0 T‖ ≤ b ω)
    (hocc : ∀ᵐ ω ∂D.π, Tendsto
      (fun T : ℝ≥0 => normalizedFixedTimePhysicalOccupation
        (paperSpatialScale sbar T) i F ω 0 T) atTop (𝓝 L)) :
    Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedCorrectedTerminalCoordinate F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 L) := by
  have hpos : ∀ᶠ T : ℝ≥0 in atTop, 0 < T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
    exact hT
  have hlim : ∀ᵐ ω ∂D.π, Tendsto
      (fun T : ℝ≥0 => normalizedCorrectedRealSecondMoment
        (paperSpatialScale sbar T) i F ω 0 T) atTop (𝓝 L) := by
    filter_upwards [hocc] with ω hω
    exact tendsto_normalizedCorrectedRealSecondMoment_of_occupation
      (fun T : ℝ≥0 => paperSpatialScale sbar T) (fun T : ℝ≥0 => T) L
      hscale hpos hF i ω 0 hω
  have hdct : Tendsto
      (fun T : ℝ≥0 => ∫ ω, normalizedCorrectedRealSecondMoment
        (paperSpatialScale sbar T) i F ω 0 T ∂D.π) atTop (𝓝 L) := by
    have hmain := tendsto_integral_filter_of_dominated_convergence
      (μ := D.π) (l := atTop) (F := fun (T : ℝ≥0) (ω : Environment) =>
        normalizedCorrectedRealSecondMoment (paperSpatialScale sbar T) i F ω 0 T)
      (f := fun _ : Environment => L) b
      (Eventually.of_forall (fun T =>
        (measurable_normalizedCorrectedRealSecondMoment_environment
          (paperSpatialScale sbar T) i F 0 T).aestronglyMeasurable))
      hb hbint hlim
    simpa using hmain
  have heq : (fun T : ℝ≥0 =>
      ∫ z, (annealedCorrectedTerminalCoordinate F sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) =
      (fun T : ℝ≥0 => ∫ ω, normalizedCorrectedRealSecondMoment
        (paperSpatialScale sbar T) i F ω 0 T ∂D.π) := by
    funext T
    exact integral_annealedCorrectedTerminalCoordinate_sq_eq_mixture
      D sbar F T i (hM T)
  rw [heq]
  exact hdct

end

end SquareIce.FullPlaneWalk.PhysicalCorrectedTerminalRealMoment
