import SquareIce.Probability.Martingale.CompletedJumpStoppedBracket

/-!
# Integrated real-time second moment with its unfinished residue

The unfinished correction is square integrable at every deterministic time.
At positive time this is proved on the actual exponential-overshoot/skeleton
conditional laws and then deconditioned over the Poisson-weighted good clock
strata.  At time zero it is identified with the first completed innovation.

Consequently the first-arrival self/cross residue is integrable and the exact
pathwise second-moment decomposition can be integrated.  The completed-arrival
bracket is still an arrival sum, not a physical occupation integral, and the
unfinished self and cross terms remain explicit.  No continuous-time
martingale, natural-filtration, tightness, `thm:main`, or `qip` claim is made.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.RealTimeSecondMoment

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FixedTimePoisson

/-- Uniform second-moment envelope for one unfinished correction.  The first
term controls the bounded corrected jump and the second is the rate-two
exponential variance multiplied by the squared drift bound. -/
noncomputable def unfinishedJumpL2Bound (F : BoundedObservable) : ℝ :=
  2 * (1 + 2 * F.bound + (1 + 8 * F.bound) / 2) ^ 2 +
    (1 / 2 : ℝ) * (1 + 8 * F.bound) ^ 2

lemma unfinishedJumpL2Bound_nonneg (F : BoundedObservable) :
    0 ≤ unfinishedJumpL2Bound F := by
  unfold unfinishedJumpL2Bound
  positivity

/-- Pointwise square domination of a fixed-stratum unfinished correction by
its bounded jump part and its centered exponential holding part. -/
lemma normSq_unfinishedStraddleCorrection_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) (k : ℕ) (z : RateTwoClockSpace × (ℕ → Choice)) :
    Complex.normSq (unfinishedStraddleCorrection i F ω start s k z) ≤
      2 * (1 + 2 * F.bound + (1 + 8 * F.bound) / 2) ^ 2 +
        2 * (1 + 8 * F.bound) ^ 2 *
          Complex.normSq (rateTwoCenteredValue (quenchedOvershoot s k z)) := by
  let A : ℝ := 1 + 2 * F.bound + (1 + 8 * F.bound) / 2
  let B : ℝ := 1 + 8 * F.bound
  have hF : 0 ≤ F.bound :=
    (norm_nonneg (F.toFun (translate start ω))).trans (F.norm_le _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnorm := norm_unfinishedStraddleCorrection_le i F ω start s k z
  change ‖unfinishedStraddleCorrection i F ω start s k z‖ ≤
    A + ‖rateTwoCenteredValue (quenchedOvershoot s k z)‖ * B at hnorm
  have hsquare : ‖unfinishedStraddleCorrection i F ω start s k z‖ ^ 2 ≤
      (A + ‖rateTwoCenteredValue (quenchedOvershoot s k z)‖ * B) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg hA (mul_nonneg (norm_nonneg _) hB))).2 hnorm
  rw [Complex.normSq_eq_norm_sq]
  change _ ≤ 2 * A ^ 2 + 2 * B ^ 2 *
    Complex.normSq (rateTwoCenteredValue (quenchedOvershoot s k z))
  calc
    _ ≤ (A + ‖rateTwoCenteredValue (quenchedOvershoot s k z)‖ * B) ^ 2 := hsquare
    _ ≤ 2 * A ^ 2 + 2 *
        (‖rateTwoCenteredValue (quenchedOvershoot s k z)‖ * B) ^ 2 := by
      nlinarith [sq_nonneg (A - ‖rateTwoCenteredValue (quenchedOvershoot s k z)‖ * B)]
    _ = 2 * A ^ 2 + 2 * B ^ 2 *
        Complex.normSq (rateTwoCenteredValue (quenchedOvershoot s k z)) := by
      rw [Complex.normSq_eq_norm_sq]
      ring

/-- Square integrability on a positive-time fixed-straddle conditional law.
The skeleton is not assumed independent of the past; only the proved residual
clock law and the deterministic observable bounds are used. -/
lemma integrable_normSq_unfinishedStraddleCorrection_cond
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Integrable (fun z => Complex.normSq (unfinishedStraddleCorrection i F ω start s k z))
      ((independentQuenchedLaw ω start)[|quenchedStraddle s k]) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle s k]
  let A : ℝ := 1 + 2 * F.bound + (1 + 8 * F.bound) / 2
  let B : ℝ := 1 + 8 * F.bound
  have hRlaw := hasLaw_quenchedOvershoot_cond_straddle ω start hs k
  have hV : Integrable
      (fun z => Complex.normSq (rateTwoCenteredValue (quenchedOvershoot s k z))) Q := by
    change Integrable
      ((fun r => Complex.normSq (rateTwoCenteredValue r)) ∘ quenchedOvershoot s k) Q
    exact (hRlaw.measurePreserving (measurable_quenchedOvershoot s k)).integrable_comp
      integrable_normSq_rateTwoCenteredValue.1 |>.2 integrable_normSq_rateTwoCenteredValue
  have hdom : Integrable (fun z => 2 * A ^ 2 + 2 * B ^ 2 *
      Complex.normSq (rateTwoCenteredValue (quenchedOvershoot s k z))) Q :=
    (integrable_const _).add (hV.const_mul _)
  apply Integrable.mono' hdom
  · exact (Complex.continuous_normSq.comp_stronglyMeasurable
      (measurable_unfinishedStraddleCorrection i F ω start s k).stronglyMeasurable).aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_of_nonneg (Complex.normSq_nonneg _)]
    exact normSq_unfinishedStraddleCorrection_le i F ω start s k z

/-- The exact fixed-stratum conditional second moment is bounded by the same
constant for every arrival index and every positive deterministic time. -/
theorem integral_normSq_unfinishedStraddleCorrection_cond_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    (∫ z, Complex.normSq (unfinishedStraddleCorrection i F ω start s k z)
      ∂((independentQuenchedLaw ω start)[|quenchedStraddle s k])) ≤
        unfinishedJumpL2Bound F := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle s k]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start hs k)
  let A : ℝ := 1 + 2 * F.bound + (1 + 8 * F.bound) / 2
  let B : ℝ := 1 + 8 * F.bound
  have hRlaw := hasLaw_quenchedOvershoot_cond_straddle ω start hs k
  have hV : Integrable
      (fun z => Complex.normSq (rateTwoCenteredValue (quenchedOvershoot s k z))) Q := by
    change Integrable
      ((fun r => Complex.normSq (rateTwoCenteredValue r)) ∘ quenchedOvershoot s k) Q
    exact (hRlaw.measurePreserving (measurable_quenchedOvershoot s k)).integrable_comp
      integrable_normSq_rateTwoCenteredValue.1 |>.2 integrable_normSq_rateTwoCenteredValue
  have hVint : (∫ z, Complex.normSq (rateTwoCenteredValue (quenchedOvershoot s k z)) ∂Q) =
      (1 / 4 : ℝ) := by
    have h := hRlaw.integral_comp
      (f := fun r => Complex.normSq (rateTwoCenteredValue r))
      integrable_normSq_rateTwoCenteredValue.1
    simpa only [Function.comp_apply, integral_normSq_rateTwoCenteredValue] using h
  have hR := integrable_normSq_unfinishedStraddleCorrection_cond i F ω start hs k
  have hdom : Integrable (fun z => 2 * A ^ 2 + 2 * B ^ 2 *
      Complex.normSq (rateTwoCenteredValue (quenchedOvershoot s k z))) Q :=
    (integrable_const _).add (hV.const_mul _)
  calc
    _ ≤ ∫ z, (2 * A ^ 2 + 2 * B ^ 2 *
        Complex.normSq (rateTwoCenteredValue (quenchedOvershoot s k z))) ∂Q := by
      apply integral_mono_ae hR hdom
      filter_upwards with z
      exact normSq_unfinishedStraddleCorrection_le i F ω start s k z
    _ = unfinishedJumpL2Bound F := by
      rw [integral_add (integrable_const _) (hV.const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul, hVint]
      dsimp [A, B, unfinishedJumpL2Bound]
      ring

/-- The realized correction and the fixed-index correction have the same
square on a good-clock straddle, away from the common bad-clock null set. -/
lemma normSq_realizedUnfinishedCorrection_ae_eq_on_straddle
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (k : ℕ) :
    (fun z => Complex.normSq (realizedUnfinishedCorrection i F ω start s z)) =ᵐ[
      (independentQuenchedLaw ω start).restrict (quenchedStraddle (s : ℝ) k)]
    (fun z => Complex.normSq (unfinishedStraddleCorrection i F ω start (s : ℝ) k z)) := by
  filter_upwards [realizedUnfinishedCorrection_ae_eq_on_straddle i F ω start s k]
    with z hz
  rw [hz]

lemma integrableOn_normSq_realizedUnfinishedCorrection_straddle
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    IntegrableOn (fun z => Complex.normSq (realizedUnfinishedCorrection i F ω start s z))
      (quenchedStraddle (s : ℝ) k) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let E := quenchedStraddle (s : ℝ) k
  have hbase : Integrable
      (fun z => Complex.normSq (unfinishedStraddleCorrection i F ω start (s : ℝ) k z))
      (P.restrict E) := by
    by_cases hzero : P E = 0
    · rw [Measure.restrict_eq_zero.mpr hzero]
      exact integrable_zero_measure
    · exact integrable_restrict_of_integrable_cond hzero
        (integrable_normSq_unfinishedStraddleCorrection_cond i F ω start
          (s.coe_pos.mpr hs) k)
  exact hbase.congr (normSq_realizedUnfinishedCorrection_ae_eq_on_straddle
    i F ω start s k).symm

/-- Unnormalised second moment on one clock stratum, weighted by its exact
Poisson mass. -/
lemma setIntegral_normSq_realizedUnfinishedCorrection_straddle_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    (∫ z in quenchedStraddle (s : ℝ) k,
      Complex.normSq (realizedUnfinishedCorrection i F ω start s z)
        ∂independentQuenchedLaw ω start) ≤
      (independentQuenchedLaw ω start).real (quenchedStraddle (s : ℝ) k) *
        unfinishedJumpL2Bound F := by
  rw [integral_congr_ae (normSq_realizedUnfinishedCorrection_ae_eq_on_straddle
    i F ω start s k), setIntegral_eq_measureReal_mul_cond, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_normSq_unfinishedStraddleCorrection_cond_le i F ω start
      (s.coe_pos.mpr hs) k) measureReal_nonneg

/-- The stratumwise norms required for countable deconditioning are summable. -/
lemma summable_setIntegral_norm_normSq_realizedUnfinishedCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    Summable (fun k => ∫ z in quenchedStraddle (s : ℝ) k,
      ‖Complex.normSq (realizedUnfinishedCorrection i F ω start s z)‖
        ∂independentQuenchedLaw ω start) := by
  have hmajor : Summable (fun k =>
      (independentQuenchedLaw ω start).real (quenchedStraddle (s : ℝ) k) *
        unfinishedJumpL2Bound F) := by
    have h := (summable_rateTwoPoissonWeight (s : ℝ)).mul_right (unfinishedJumpL2Bound F)
    apply h.congr
    intro k
    rw [measureReal_quenchedStraddle]
  apply Summable.of_nonneg_of_le
    (fun k => integral_nonneg (fun z => norm_nonneg _)) _ hmajor
  intro k
  calc
    _ = ∫ z in quenchedStraddle (s : ℝ) k,
        Complex.normSq (realizedUnfinishedCorrection i F ω start s z)
          ∂independentQuenchedLaw ω start := by
      apply integral_congr_ae
      filter_upwards with z
      exact Real.norm_of_nonneg (Complex.normSq_nonneg _)
    _ ≤ _ := setIntegral_normSq_realizedUnfinishedCorrection_straddle_le
      i F ω start hs k

lemma integrableOn_iUnion_normSq_realizedUnfinishedCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    IntegrableOn (fun z => Complex.normSq (realizedUnfinishedCorrection i F ω start s z))
      (⋃ k, quenchedStraddle (s : ℝ) k) (independentQuenchedLaw ω start) := by
  exact integrableOn_iUnion_of_summable_integral_norm
    (integrableOn_normSq_realizedUnfinishedCorrection_straddle i F ω start hs)
    (summable_setIntegral_norm_normSq_realizedUnfinishedCorrection i F ω start hs)

/-- Global square integrability of the actual count-varying unfinished
correction at positive deterministic time. -/
theorem integrable_normSq_realizedUnfinishedCorrection_pos
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    Integrable (fun z => Complex.normSq (realizedUnfinishedCorrection i F ω start s z))
      (independentQuenchedLaw ω start) := by
  have h := integrableOn_iUnion_normSq_realizedUnfinishedCorrection i F ω start hs
  change Integrable (fun z => Complex.normSq (realizedUnfinishedCorrection i F ω start s z))
    ((independentQuenchedLaw ω start).restrict (⋃ k, quenchedStraddle (s : ℝ) k)) at h
  rw [Measure.restrict_eq_self_of_ae_mem (quenchedStraddle_aePartition ω start s).2] at h
  exact h

/-- A uniform global second-moment bound at every positive deterministic time.
Its constants come only from the bounded observable and rate-two exponential
variance; all Poisson masses sum to one. -/
theorem integral_normSq_realizedUnfinishedCorrection_pos_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, Complex.normSq (realizedUnfinishedCorrection i F ω start s z)
      ∂independentQuenchedLaw ω start) ≤ unfinishedJumpL2Bound F := by
  let P := independentQuenchedLaw ω start
  let E : ℕ → Set (RateTwoClockSpace × (ℕ → Choice)) :=
    fun k => quenchedStraddle (s : ℝ) k
  have hdisj := (quenchedStraddle_aePartition ω start s).1
  have hcover := (quenchedStraddle_aePartition ω start s).2
  have hint := integrableOn_iUnion_normSq_realizedUnfinishedCorrection i F ω start hs
  have hsumNorm := summable_setIntegral_norm_normSq_realizedUnfinishedCorrection
    i F ω start hs
  have hsum : Summable (fun k => ∫ z in E k,
      Complex.normSq (realizedUnfinishedCorrection i F ω start s z) ∂P) := by
    apply hsumNorm.congr
    intro k
    apply integral_congr_ae
    filter_upwards with z
    exact Real.norm_of_nonneg (Complex.normSq_nonneg _)
  have hmajor : Summable (fun k => P.real (E k) * unfinishedJumpL2Bound F) := by
    have h := (summable_rateTwoPoissonWeight (s : ℝ)).mul_right (unfinishedJumpL2Bound F)
    apply h.congr
    intro k
    rw [measureReal_quenchedStraddle]
  calc
    _ = ∫ z in ⋃ k, E k, Complex.normSq (realizedUnfinishedCorrection i F ω start s z) ∂P := by
      rw [Measure.restrict_eq_self_of_ae_mem hcover]
    _ = ∑' k, ∫ z in E k, Complex.normSq (realizedUnfinishedCorrection i F ω start s z) ∂P := by
      exact integral_iUnion_ae (fun k => (measurableSet_quenchedStraddle
        (s : ℝ) k).nullMeasurableSet) hdisj hint
    _ ≤ ∑' k, P.real (E k) * unfinishedJumpL2Bound F := by
      apply Summable.tsum_le_tsum
        (fun k => setIntegral_normSq_realizedUnfinishedCorrection_straddle_le
          i F ω start hs k) hsum hmajor
    _ = unfinishedJumpL2Bound F := by
      have hreal (k : ℕ) : P.real (E k) = rateTwoPoissonWeight (s : ℝ) k :=
        measureReal_quenchedStraddle ω start s k
      simp_rw [hreal]
      rw [tsum_mul_right, tsum_rateTwoPoissonWeight, one_mul]

/-- At time zero the unfinished correction is minus the first completed
innovation, whose second moment is already finite. -/
theorem integrable_normSq_realizedUnfinishedCorrection_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Integrable (fun z => Complex.normSq (realizedUnfinishedCorrection i F ω start 0 z))
      (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  have hcompleted : Integrable
      (fun z => Complex.normSq (completedJumpRawProcess i F ω start 1 z)) P := by
    change Integrable (fun z => Complex.normSq (completedJumpRawProcess i F ω start 1 z))
      (independentQuenchedLaw ω start)
    rw [independentQuenchedLaw_eq_dynkin]
    exact integrable_normSq_completedJumpRawProcess i F ω start 1
  have heq : (fun z => Complex.normSq (realizedUnfinishedCorrection i F ω start 0 z)) =ᵐ[P]
      (fun z => Complex.normSq (completedJumpRawProcess i F ω start 1 z)) := by
    filter_upwards [ae_goodRateTwoGaps_quenched ω start] with z hg
    rw [realizedUnfinishedCorrection_zero_eq_neg_completed_of_good z hg i F ω start]
    simp
  exact hcompleted.congr heq.symm

/-- Square integrability at every nonnegative deterministic time, including
the degenerate initial stratum. -/
theorem integrable_normSq_realizedUnfinishedCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Integrable (fun z => Complex.normSq (realizedUnfinishedCorrection i F ω start s z))
      (independentQuenchedLaw ω start) := by
  by_cases hs : s = 0
  · subst s
    exact integrable_normSq_realizedUnfinishedCorrection_zero i F ω start
  · exact integrable_normSq_realizedUnfinishedCorrection_pos i F ω start
      (pos_iff_ne_zero.mpr hs)

/-- The actual unfinished correction belongs to `L²` on the original quenched
clock/choice product. -/
theorem memLp_realizedUnfinishedCorrection_two
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    MemLp (realizedUnfinishedCorrection i F ω start s) 2
      (independentQuenchedLaw ω start) := by
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_realizedUnfinishedCorrection i F ω start s).aestronglyMeasurable).2
  simpa only [Complex.normSq_eq_norm_sq] using
    integrable_normSq_realizedUnfinishedCorrection i F ω start s

/-- First-arrival terminal `L²` control transported to the definitionally
independent clock/skeleton product used by the real-time correction. -/
theorem memLp_completedJumpRawProcess_firstArrivalAfter_two_independent
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    MemLp (stoppedValue (completedJumpRawProcess i F ω start)
      (firstArrivalAfter (s : ℝ))) 2 (independentQuenchedLaw ω start) := by
  rw [independentQuenchedLaw_eq_dynkin]
  exact memLp_completedJumpRawProcess_firstArrivalAfter_two i F ω start s

/-- The literal unfinished self/cross residue is integrable: each factor is in
`L²`, so Hölder controls the complex cross product before taking its real part. -/
theorem integrable_unfinishedSecondMomentResidue_firstArrivalAfter
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Integrable (fun z => unfinishedSecondMomentResidue
      (stoppedValue (completedJumpRawProcess i F ω start)
        (firstArrivalAfter (s : ℝ)) z)
      (realizedUnfinishedCorrection i F ω start s z))
      (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let M := stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ))
  let R := realizedUnfinishedCorrection i F ω start s
  have hM : MemLp M 2 P :=
    memLp_completedJumpRawProcess_firstArrivalAfter_two_independent i F ω start s
  have hR : MemLp R 2 P := memLp_realizedUnfinishedCorrection_two i F ω start s
  have hRstar : MemLp (fun z => conj (R z)) 2 P := by
    change MemLp (star R) 2 P
    exact hR.star
  have hprod : Integrable (fun z => M z * conj (R z)) P := by
    have hmul := hM.integrable_mul hRstar
    change Integrable (M * fun z => conj (R z)) P at hmul
    exact hmul
  have hRtwo : Integrable (fun z => Complex.normSq (R z)) P :=
    integrable_normSq_realizedUnfinishedCorrection i F ω start s
  change Integrable (fun z => Complex.normSq (R z) + 2 * (M z * conj (R z)).re) P
  exact hRtwo.add (hprod.re.const_mul 2)

/-- The actual continuous corrected trajectory has finite second moment at
every deterministic time.  This is an `L²` statement, not a martingale or
natural-filtration statement. -/
theorem memLp_realizedContinuousCorrectedProcess_two
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    MemLp (fun z => continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ)) 2 (independentQuenchedLaw ω start) := by
  let M := stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ))
  let R := realizedUnfinishedCorrection i F ω start s
  have hM : MemLp M 2 (independentQuenchedLaw ω start) :=
    memLp_completedJumpRawProcess_firstArrivalAfter_two_independent i F ω start s
  have hR : MemLp R 2 (independentQuenchedLaw ω start) :=
    memLp_realizedUnfinishedCorrection_two i F ω start s
  have hsum : MemLp (fun z => M z + R z) 2 (independentQuenchedLaw ω start) := by
    have h := hM.add hR
    exact h
  exact MemLp.ae_eq
    (stopped_continuous_process_ae_eq_completed_add_unfinished i F ω start s) hsum

/-- **Integrated real-time second-moment/residue identity.**  The optional
completed-arrival compensated square integrates to zero by its proved stopping
tail.  The unfinished self/cross residue is not erased, and the first term is
still the literal completed-arrival bracket. -/
theorem integral_normSq_realizedContinuousCorrectedProcess_firstArrivalAfter_eq_bracket_add_residue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    (∫ z, Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ)) ∂independentQuenchedLaw ω start) =
    (∫ z, stoppedValue (completedJumpCumulativeBracket i F ω start)
        (firstArrivalAfter (s : ℝ)) z ∂independentQuenchedLaw ω start) +
      ∫ z, unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (s : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start s z)
        ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let B := stoppedValue (completedJumpCumulativeBracket i F ω start)
    (firstArrivalAfter (s : ℝ))
  let C := completedJumpTerminalCompensatedSquare i F ω start (firstArrivalAfter (s : ℝ))
  let R := fun z => unfinishedSecondMomentResidue
    (stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) z)
    (realizedUnfinishedCorrection i F ω start s z)
  have hB : Integrable B P := by
    change Integrable (stoppedValue (completedJumpCumulativeBracket i F ω start)
      (firstArrivalAfter (s : ℝ))) (independentQuenchedLaw ω start)
    rw [independentQuenchedLaw_eq_dynkin]
    exact integrable_completedJumpBracket_firstArrivalAfter i F ω start s
  have hC : Integrable C P := by
    change Integrable (completedJumpTerminalCompensatedSquare i F ω start
      (firstArrivalAfter (s : ℝ))) (independentQuenchedLaw ω start)
    rw [independentQuenchedLaw_eq_dynkin]
    exact integrable_completedJumpTerminalCompensatedSquare i F ω start
      (isStoppingTime_firstArrivalAfter s.coe_nonneg)
      (firstArrivalAfter_ne_top_ae ω start s) (summable_tail_firstArrivalAfter ω start s)
  have hR : Integrable R P :=
    integrable_unfinishedSecondMomentResidue_firstArrivalAfter i F ω start s
  have hCzero : (∫ z, C z ∂P) = 0 := by
    change (∫ z, completedJumpTerminalCompensatedSquare i F ω start
      (firstArrivalAfter (s : ℝ)) z ∂independentQuenchedLaw ω start) = 0
    rw [independentQuenchedLaw_eq_dynkin]
    exact integral_completedJumpTerminalCompensatedSquare i F ω start
      (isStoppingTime_firstArrivalAfter s.coe_nonneg)
      (firstArrivalAfter_ne_top_ae ω start s) (summable_tail_firstArrivalAfter ω start s)
  have hdecomp := normSq_realizedContinuousCorrectedProcess_firstArrivalAfter_residue
    i F ω start s
  change (∫ z, Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
    i F ω start z.2 (s : ℝ)) ∂P) = (∫ z, B z ∂P) + ∫ z, R z ∂P
  calc
    _ = ∫ z, (B z + C z + R z) ∂P := integral_congr_ae hdecomp
    _ = (∫ z, B z ∂P) + (∫ z, C z ∂P) + ∫ z, R z ∂P := by
      rw [integral_add (f := fun z => B z + C z) (g := R) (hB.add hC) hR,
        integral_add hB hC]
    _ = (∫ z, B z ∂P) + ∫ z, R z ∂P := by rw [hCzero]; ring

/-- Complex-normalized form of the integrated identity.  In particular a real
spatial/time normalization is retained as its square, multiplying both the
arrival bracket and the unfinished occupation correction. -/
theorem integral_normSq_scaled_realizedContinuousCorrectedProcess_firstArrivalAfter_eq
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (c : ℂ) :
    (∫ z, Complex.normSq (c * continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ)) ∂independentQuenchedLaw ω start) =
    Complex.normSq c *
      ((∫ z, stoppedValue (completedJumpCumulativeBracket i F ω start)
          (firstArrivalAfter (s : ℝ)) z ∂independentQuenchedLaw ω start) +
        ∫ z, unfinishedSecondMomentResidue
          (stoppedValue (completedJumpRawProcess i F ω start)
            (firstArrivalAfter (s : ℝ)) z)
          (realizedUnfinishedCorrection i F ω start s z)
          ∂independentQuenchedLaw ω start) := by
  calc
    _ = ∫ z, Complex.normSq c * Complex.normSq
        (continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (s : ℝ))
        ∂independentQuenchedLaw ω start := by
      apply integral_congr_ae
      filter_upwards with z
      exact Complex.normSq_mul _ _
    _ = Complex.normSq c * ∫ z, Complex.normSq
        (continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (s : ℝ))
        ∂independentQuenchedLaw ω start := integral_const_mul _ _
    _ = _ := by rw [
      integral_normSq_realizedContinuousCorrectedProcess_firstArrivalAfter_eq_bracket_add_residue]

end

end SquareIce.FullPlaneWalk.RealTimeSecondMoment
