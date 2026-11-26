import SquareIce.Probability.RawSpatialEscapeTopology

/-!
# Exact unit-radius finite-exit probabilities for the raw walk

Every unit skeleton step has Euclidean length one. Consequently, for every
square-ice environment, every start and every choice sequence, the first exit
from the closed unit-radius threshold occurs at skeleton index one. On the
literal independent clock/skeleton product, the realized exit by nonnegative
time `t` is therefore exactly the event that the realized count is positive.
Its probability is `1 - exp (-(2*t))`.

This is deliberately a one-step, unit-radius result. It supplies no large-
radius or uniform-family escape estimate, no corrector localization, no
Brownian comparison, no tightness statement and no QIP input.
-/

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SquareIce.FullPlaneWalk.RawFiniteExitProbability

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RawSpatialEscapeTopology

noncomputable section

/-- At unit radius the raw skeleton first exit is exactly index one, for every
choice sequence; the outgoing-edge law is irrelevant to this path fact. -/
theorem rawFirstExit_one (start : Lattice) (C : ℕ → Choice) :
    rawFirstExit (1 : ℝ) start C = ((1 : ℕ) : WithTop ℕ) := by
  have hnorm : ‖SquareIce.euclideanEmbed (displacement start C 1)‖ = 1 := by
    have h := unitStep_increment_norm (isUnitStepPath_displacement start C) 0
    simpa [displacement_zero, SquareIce.euclideanEmbed_zero] using h
  rw [rawFirstExit_eq_coe_iff]
  constructor
  · rw [hnorm]
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    simp [displacement_zero, SquareIce.euclideanEmbed_zero]

/-- More generally, every positive radius at most one has the same exact first
exit. Keeping the positive lower bound preserves the strict initial-inside
condition used by `rawFirstExit`. -/
theorem rawFirstExit_eq_one_of_pos_le_one {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (start : Lattice) (C : ℕ → Choice) :
    rawFirstExit a start C = ((1 : ℕ) : WithTop ℕ) := by
  have hnorm : ‖SquareIce.euclideanEmbed (displacement start C 1)‖ = 1 := by
    have h := unitStep_increment_norm (isUnitStepPath_displacement start C) 0
    simpa [displacement_zero, SquareIce.euclideanEmbed_zero] using h
  rw [rawFirstExit_eq_coe_iff]
  constructor
  · rw [hnorm]
    exact ha1
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    simpa [displacement_zero, SquareIce.euclideanEmbed_zero] using ha

/-- The skeleton-one exit event at unit radius is the whole choice-sequence
space. -/
theorem rawExitWithin_one_one (start : Lattice) :
    rawExitWithin (1 : ℝ) start 1 = Set.univ := by
  apply Set.eq_univ_iff_forall.2
  intro C
  exact (mem_rawExitWithin_iff (1 : ℝ) start 1 C).2
    ⟨1, rawFirstExit_one start C, le_rfl⟩

/-- Every probability law on choice sequences assigns probability one to raw
exit by skeleton index one at unit radius. -/
theorem measure_rawExitWithin_one_one (μ : Measure (ℕ → Choice))
    [IsProbabilityMeasure μ] (start : Lattice) :
    μ (rawExitWithin (1 : ℝ) start 1) = 1 := by
  rw [rawExitWithin_one_one]
  exact measure_univ

/-- The special case for the actual quenched outgoing-skeleton law. -/
theorem measure_skeletonLaw_rawExitWithin_one_one
    (ω : Environment) (start : Lattice) :
    skeletonLaw ω start (rawExitWithin (1 : ℝ) start 1) = 1 :=
  measure_rawExitWithin_one_one (skeletonLaw ω start) start

/-- The full-horizon escape event from `RawSpatialEscapeTopology` is also
universal at unit radius, witnessed already at skeleton index one. -/
theorem rawEscapeEvent_one (start : Lattice) :
    rawEscapeEvent (1 : ℝ) start = Set.univ := by
  rw [rawEscapeEvent_eq_iUnion]
  apply Set.eq_univ_iff_forall.2
  intro C
  apply Set.mem_iUnion.2
  refine ⟨1, ?_⟩
  rw [rawExitWithin_one_one]
  exact Set.mem_univ C

/-- The literal quenched full real-time escape has probability one.  This uses
the skeleton-marginal measure identity from `RawSpatialEscapeTopology`; it is
not a finite-horizon statement for any radius larger than one. -/
theorem measure_realizedRawEscapeEvent_one
    (ω : Environment) (start : Lattice) :
    independentQuenchedLaw ω start
        (realizedRawEscapeEvent (1 : ℝ) start) = 1 := by
  rw [measure_realizedRawEscapeEvent_eq_map]
  change (independentQuenchedLaw ω start).snd (rawEscapeEvent (1 : ℝ) start) = 1
  rw [snd_independentQuenchedLaw, rawEscapeEvent_one]
  exact measure_univ

/-- On the actual clock/skeleton space, unit-radius exit by time `t` is exactly
positivity of the realized count. No good-clock AE modification is needed. -/
theorem realizedRawExitEvent_one_eq (start : Lattice) (t : ℝ≥0) :
    realizedRawExitEvent (1 : ℝ) start t =
      {z : QuenchedSpace | 1 ≤ realizedCount z.1 t} := by
  ext z
  change (∃ k : ℕ, rawFirstExit (1 : ℝ) start z.2 = (k : WithTop ℕ) ∧
    k ≤ realizedCount z.1 t) ↔ _
  constructor
  · rintro ⟨k, hk, hkt⟩
    have hk' : (k : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ) := by
      rw [← hk]
      exact rawFirstExit_one start z.2
    have hk1 : k = 1 := by exact_mod_cast hk'
    simpa [hk1] using hkt
  · intro hz
    exact ⟨1, rawFirstExit_one start z.2, hz⟩

/-- The fixed-time realized count on the literal independent quenched product
has the native rate-two Poisson law. -/
theorem hasLaw_quenchedRealizedCount
    (ω : Environment) (start : Lattice) (t : ℝ≥0) :
    HasLaw (fun z : QuenchedSpace => realizedCount z.1 t)
      (poissonMeasure ((2 : ℝ≥0) * t)) (independentQuenchedLaw ω start) := by
  simpa only [Function.comp_def] using
    (hasLaw_realizedCount t).fun_comp
      (hasLaw_independentQuenched_clock ω start)

/-- Exact real probability of the literal unit-radius raw exit by time `t`.
The formula includes both the good exponential clocks and the regular
fallback, because it uses the proved law of `realizedCount` itself. -/
theorem measureReal_realizedRawExitEvent_one
    (ω : Environment) (start : Lattice) (t : ℝ≥0) :
    (independentQuenchedLaw ω start).real
        (realizedRawExitEvent (1 : ℝ) start t) =
      1 - Real.exp (-(2 * (t : ℝ))) := by
  let P := independentQuenchedLaw ω start
  let N := fun z : QuenchedSpace => realizedCount z.1 t
  have hN : HasLaw N (poissonMeasure ((2 : ℝ≥0) * t)) P :=
    hasLaw_quenchedRealizedCount ω start t
  have hset : realizedRawExitEvent (1 : ℝ) start t = {z | N z = 0}ᶜ := by
    rw [realizedRawExitEvent_one_eq]
    ext z
    simp only [N, Set.mem_ofPred_eq, Set.mem_compl_iff]
    omega
  have hNmeas : Measurable N :=
    (ContinuousNaturalFiltration.measurable_realizedCount t).comp measurable_fst
  have hzero : MeasurableSet {z : QuenchedSpace | N z = 0} :=
    hNmeas (measurableSet_singleton 0)
  rw [hset, measureReal_compl hzero]
  have hmass : P.real {z | N z = 0} = Real.exp (-(2 * (t : ℝ))) := by
    calc
      P.real {z | N z = 0} = (poissonMeasure ((2 : ℝ≥0) * t)).real {0} := by
        simpa only [ofPred_eq_eq_singleton] using
          hN.measureReal_eq (p := fun n : ℕ => n = 0) (measurableSet_singleton 0)
      _ = SquareIce.rateTwoPoissonWeight (t : ℝ) 0 := by
        exact SquareIce.FixedTimePoisson.poissonMeasure_real_singleton_rateTwo t 0
      _ = Real.exp (-(2 * (t : ℝ))) := by
        simp [SquareIce.rateTwoPoissonWeight]
  rw [hmass]
  simp

/-- The same exact probability as the distribution function of the literal
extended-real-valued raw first-exit time at the deterministic horizon `t`. -/
theorem measureReal_rawFirstExitRealTime_one_le
    (ω : Environment) (start : Lattice) (t : ℝ≥0) :
    (independentQuenchedLaw ω start).real
        {z : QuenchedSpace | rawFirstExitRealTime (1 : ℝ) start z ≤
          (t : WithTop ℝ≥0)} =
      1 - Real.exp (-(2 * (t : ℝ))) := by
  have hset : {z : QuenchedSpace | rawFirstExitRealTime (1 : ℝ) start z ≤
      (t : WithTop ℝ≥0)} = realizedRawExitEvent (1 : ℝ) start t := by
    ext z
    exact rawFirstExitRealTime_le_iff_mem_realizedRawExitEvent
      (by norm_num) start z t
  rw [hset, measureReal_realizedRawExitEvent_one]

/-- At every strictly positive deterministic horizon, the exact unit-radius
exit probability is strictly positive. -/
theorem measureReal_realizedRawExitEvent_one_pos
    (ω : Environment) (start : Lattice) {t : ℝ≥0} (ht : 0 < t) :
    0 < (independentQuenchedLaw ω start).real
      (realizedRawExitEvent (1 : ℝ) start t) := by
  rw [measureReal_realizedRawExitEvent_one]
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hexp : Real.exp (-(2 * (t : ℝ))) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  linarith

end
end SquareIce.FullPlaneWalk.RawFiniteExitProbability
