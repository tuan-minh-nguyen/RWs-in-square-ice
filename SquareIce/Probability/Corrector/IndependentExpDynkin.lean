import SquareIce.Probability.Poisson.ExponentialMean
import SquareIce.Probability.Corrector.ContinuousDynkin
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Independent exponential holding times integrated against the square-ice Dynkin path

This file integrates the *completed-jump* part of the pathwise continuous-time
Dynkin decomposition on a concrete product probability space. The first factor
is the infinite product of rate-two exponential gap laws and the second is the
actual outgoing-choice `skeletonLaw` at a fixed environment. Thus every
expectation below is quenched, not annealed.

The main probabilistic content is the exact cancellation of the uniformization
bias `1/2` by the mean of a rate-two holding time, independently of the bounded
square-ice drift. For a `JumpClock` realization whose holding times agree almost
surely with these product coordinates, the corrected continuous process has
mean zero at every fixed completed-arrival time. The actual unbanded tiled-cell
corrector is a specialization.

This is not a fixed-real-time optional-sampling theorem: at deterministic real
`t`, the random count and the unfinished holding defect remain. Nor is it a
proof of independent increments, `thm:main`, or `qip`.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- The concrete law of all independent rate-two exponential waiting
coordinates. No positivity or nonexplosion assertion is folded into this
definition. -/
noncomputable def dynkinRateTwoGapLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => expMeasure (2 : ℝ))

instance rateTwoExpMeasure_isProbability : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

instance dynkinRateTwoGapLaw_isProbability : IsProbabilityMeasure dynkinRateTwoGapLaw := by
  unfold dynkinRateTwoGapLaw
  infer_instance

/-- The concrete quenched product of the exponential gap trajectory and the
actual square-ice outgoing skeleton. The tensor order is clock, then skeleton. -/
noncomputable def dynkinQuenchedClockSkeletonLaw (ω : Environment) (start : Lattice) :
    Measure ((ℕ → ℝ) × (ℕ → Choice)) :=
  dynkinRateTwoGapLaw.prod (skeletonLaw ω start)

instance dynkinQuenchedClockSkeletonLaw_isProbability (ω : Environment) (start : Lattice) :
    IsProbabilityMeasure (dynkinQuenchedClockSkeletonLaw ω start) := by
  unfold dynkinQuenchedClockSkeletonLaw
  infer_instance

/-- Every waiting coordinate has the stated exponential law on the concrete
infinite-product realization. -/
theorem hasLaw_dynkinRateTwoGapLaw_apply (k : ℕ) :
    HasLaw (fun T : ℕ → ℝ => T k) (expMeasure (2 : ℝ)) dynkinRateTwoGapLaw where
  aemeasurable := (measurable_pi_apply k).aemeasurable
  map_eq := by
    unfold dynkinRateTwoGapLaw
    exact Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure (2 : ℝ)) k

/-- Independence of all waiting coordinates on the explicit product. This is
coordinate independence only, not independent increments of a counting
process. -/
theorem iIndepFun_dynkinRateTwoGapLaw_apply :
    iIndepFun (fun k (T : ℕ → ℝ) => T k) dynkinRateTwoGapLaw := by
  unfold dynkinRateTwoGapLaw
  exact iIndepFun_infinitePi (fun _ : ℕ => measurable_id)

lemma integrable_dynkinRateTwoGapLaw_apply (k : ℕ) :
    Integrable (fun T : ℕ → ℝ => T k) dynkinRateTwoGapLaw := by
  have hmp := (hasLaw_dynkinRateTwoGapLaw_apply k).measurePreserving (measurable_pi_apply k)
  have h := (hmp.integrable_comp
    (g := id) aestronglyMeasurable_id).2 SquareIce.Probability.integrable_id_expMeasure_two
  simpa [Function.comp_def, id_eq] using h

lemma integral_dynkinRateTwoGapLaw_apply (k : ℕ) :
    ∫ T : ℕ → ℝ, T k ∂dynkinRateTwoGapLaw = (1 / 2 : ℝ) := by
  rw [(hasLaw_dynkinRateTwoGapLaw_apply k).integral_eq]
  exact SquareIce.Probability.integral_id_expMeasure_two

/-- The real centered holding coordinate, transported to `ℂ` below. -/
def rateTwoCenteredHolding (T : ℕ → ℝ) (k : ℕ) : ℂ :=
  (((1 / 2 : ℝ) - T k : ℝ) : ℂ)

lemma integrable_rateTwoCenteredHolding (k : ℕ) :
    Integrable (fun T : ℕ → ℝ => rateTwoCenteredHolding T k) dynkinRateTwoGapLaw := by
  exact ((integrable_const (1 / 2 : ℝ)).sub (integrable_dynkinRateTwoGapLaw_apply k)).ofReal

/-- Rate two is exactly the rate which centers the continuous Dynkin
holding-time correction. -/
theorem integral_rateTwoCenteredHolding (k : ℕ) :
    ∫ T : ℕ → ℝ, rateTwoCenteredHolding T k ∂dynkinRateTwoGapLaw = 0 := by
  unfold rateTwoCenteredHolding
  rw [show (∫ T : ℕ → ℝ, (((1 / 2 : ℝ) - T k : ℝ) : ℂ) ∂dynkinRateTwoGapLaw) =
      ((∫ T : ℕ → ℝ, (1 / 2 : ℝ) - T k ∂dynkinRateTwoGapLaw : ℝ) : ℂ) from integral_ofReal,
    integral_sub (integrable_const _) (integrable_dynkinRateTwoGapLaw_apply k),
    integral_const, probReal_univ, one_smul, integral_dynkinRateTwoGapLaw_apply]
  norm_num

/-- The explicit-gap version of one continuous Dynkin innovation on the product
space. Unlike a fixed-time sum, this single jump has no random endpoint. -/
def rawContinuousDynkinInnovation (T : ℕ → ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (k : ℕ) : ℂ :=
  correctedSkeletonInnovation i F ω start C k +
    rateTwoCenteredHolding T k * continuousCorrectedDrift i F ω start C k

lemma norm_continuousCorrectedDrift_le (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    ‖continuousCorrectedDrift i F ω start C n‖ ≤ 1 + 8 * F.bound := by
  exact (norm_add_le _ _).trans
    (add_le_add (norm_drift i _)
      (norm_complexEnvironmentGenerator_le_of_bound F.toFun F.norm_le _))

lemma stronglyMeasurable_continuousCorrectedDrift (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    StronglyMeasurable (fun C => continuousCorrectedDrift i F ω start C n) := by
  apply StronglyMeasurable.mono _ (Filtration.piLE.le n)
  apply stronglyMeasurable_of_dependsOn_piLE
  intro C D hCD
  have hw : walkState start C n = walkState start D n := by
    apply walkState_congr_of_choice_prefix
    intro j hj
    exact hCD j (Nat.le_of_lt hj)
  simp only [continuousCorrectedDrift, environmentSeen, hw]

lemma integrable_continuousCorrectedDrift (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    Integrable (fun C => continuousCorrectedDrift i F ω start C n)
      (skeletonLaw ω start) := by
  exact Integrable.of_bound
    (stronglyMeasurable_continuousCorrectedDrift i F ω start n).aestronglyMeasurable
    (1 + 8 * F.bound)
    (ae_of_all _ (norm_continuousCorrectedDrift_le i F ω start · n))

/-- The marginal expectation of every corrected outgoing-skeleton innovation
is zero. This follows from the actual conditional Dynkin law, including the
initial trivial history. -/
theorem integral_correctedSkeletonInnovation (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    ∫ C, correctedSkeletonInnovation i F ω start C n ∂skeletonLaw ω start = 0 := by
  cases n with
  | zero =>
      calc
        (∫ C, correctedSkeletonInnovation i F ω start C 0 ∂skeletonLaw ω start) =
            ∫ C, correctedSkeletonMartingale i F ω start C 1 ∂skeletonLaw ω start := by
          apply integral_congr_ae
          exact ae_of_all _ (fun C => by
            change correctedSkeletonInnovation i F ω start C 0 =
              correctedSkeletonMartingale i F ω start C 1
            symm
            rw [show 1 = 0 + 1 by omega,
              correctedSkeletonMartingale_succ_eq_add_innovation,
              correctedSkeletonMartingale_zero, zero_add])
        _ = 0 := integral_correctedSkeletonMartingale_one i F ω start
  | succ a =>
      calc
        (∫ C, correctedSkeletonInnovation i F ω start C (a + 1) ∂skeletonLaw ω start) =
            ∫ C, (skeletonLaw ω start)[
              fun C => correctedSkeletonInnovation i F ω start C (a + 1) |
                Filtration.piLE a] C ∂skeletonLaw ω start :=
          (integral_condExp (Filtration.piLE.le a)).symm
        _ = ∫ _C, (0 : ℂ) ∂skeletonLaw ω start := by
          apply integral_congr_ae
          exact condExp_correctedSkeletonInnovation_succ i F ω start a
        _ = 0 := by simp

lemma integrable_rawContinuousDynkinInnovation (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (k : ℕ) :
    Integrable
      (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
        rawContinuousDynkinInnovation z.1 i F ω start z.2 k)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  apply Integrable.add
  · exact (integrable_correctedSkeletonInnovation i F ω start k).comp_snd dynkinRateTwoGapLaw
  · exact (integrable_rateTwoCenteredHolding k).mul_prod
      (integrable_continuousCorrectedDrift i F ω start k)

/-- **Completed-jump compensation.** On the actual independent product, the
unconditional expectation of a continuous Dynkin innovation is zero. Both
summands are integrated, with no hidden conditional-Dynkin substitution. -/
theorem integral_rawContinuousDynkinInnovation (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (k : ℕ) :
    ∫ z : (ℕ → ℝ) × (ℕ → Choice),
      rawContinuousDynkinInnovation z.1 i F ω start z.2 k
      ∂dynkinQuenchedClockSkeletonLaw ω start = 0 := by
  have hI : Integrable
      (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
        correctedSkeletonInnovation i F ω start z.2 k)
      (dynkinQuenchedClockSkeletonLaw ω start) :=
    (integrable_correctedSkeletonInnovation i F ω start k).comp_snd dynkinRateTwoGapLaw
  have hH : Integrable
      (fun z : (ℕ → ℝ) × (ℕ → Choice) => rateTwoCenteredHolding z.1 k *
        continuousCorrectedDrift i F ω start z.2 k)
      (dynkinQuenchedClockSkeletonLaw ω start) :=
    (integrable_rateTwoCenteredHolding k).mul_prod
      (integrable_continuousCorrectedDrift i F ω start k)
  unfold rawContinuousDynkinInnovation
  rw [integral_add hI hH]
  change (∫ z, correctedSkeletonInnovation i F ω start z.2 k
      ∂dynkinRateTwoGapLaw.prod (skeletonLaw ω start)) +
    (∫ z, rateTwoCenteredHolding z.1 k * continuousCorrectedDrift i F ω start z.2 k
      ∂dynkinRateTwoGapLaw.prod (skeletonLaw ω start)) = 0
  have hskel : (∫ z : (ℕ → ℝ) × (ℕ → Choice),
      correctedSkeletonInnovation i F ω start z.2 k
      ∂dynkinRateTwoGapLaw.prod (skeletonLaw ω start)) =
      ∫ C, correctedSkeletonInnovation i F ω start C k ∂skeletonLaw ω start := by
    simpa only [probReal_univ, one_smul] using
      (integral_fun_snd (μ := dynkinRateTwoGapLaw) (ν := skeletonLaw ω start)
        (fun C => correctedSkeletonInnovation i F ω start C k))
  have hprod : (∫ z : (ℕ → ℝ) × (ℕ → Choice),
      rateTwoCenteredHolding z.1 k * continuousCorrectedDrift i F ω start z.2 k
      ∂dynkinRateTwoGapLaw.prod (skeletonLaw ω start)) =
      (∫ T, rateTwoCenteredHolding T k ∂dynkinRateTwoGapLaw) *
        ∫ C, continuousCorrectedDrift i F ω start C k ∂skeletonLaw ω start := by
    exact integral_prod_mul (L := ℂ)
      (fun T => rateTwoCenteredHolding T k)
      (fun C => continuousCorrectedDrift i F ω start C k)
  rw [hskel, hprod, integral_correctedSkeletonInnovation,
    integral_rateTwoCenteredHolding, zero_mul, add_zero]

/-- Every fixed finite collection of successive completed-jump innovations has
integral zero. Integrability justifies interchange with the finite sum. -/
theorem integral_sum_rawContinuousDynkinInnovation (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (N : ℕ) :
    ∫ z : (ℕ → ℝ) × (ℕ → Choice),
      (∑ k ∈ Finset.range N, rawContinuousDynkinInnovation z.1 i F ω start z.2 k)
      ∂dynkinQuenchedClockSkeletonLaw ω start = 0 := by
  rw [integral_finsetSum]
  · simp [integral_rawContinuousDynkinInnovation]
  · intro k _hk
    exact integrable_rawContinuousDynkinInnovation i F ω start k

/-- On a good holding-time fibre, the explicit-gap innovation is exactly the
project's original `JumpClock` innovation. -/
lemma continuousDynkinInnovation_eq_raw_of_holdingTime
    (clock : JumpClock) (T : ℕ → ℝ)
    (hclock : ∀ k, clock.holdingTime k = T k)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (C : ℕ → Choice) (k : ℕ) :
    continuousDynkinInnovation clock i F ω start C k =
      rawContinuousDynkinInnovation T i F ω start C k := by
  simp [continuousDynkinInnovation, rawContinuousDynkinInnovation,
    rateTwoCenteredHolding, hclock]

/-- At a completed-arrival endpoint there is no unfinished holding defect.
The endpoint convention is the root's exact `count_jumpTime = n + 1`. -/
theorem continuousCorrectedProcess_jumpTime_eq_sum
    (clock : JumpClock) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    continuousCorrectedProcess clock i F ω start C (clock.jumpTime n) =
      ∑ k ∈ Finset.range (n + 1), continuousDynkinInnovation clock i F ω start C k := by
  rw [continuousCorrectedProcess_eq_sum_dynkinInnovations, clock.count_jumpTime]
  simp [JumpClock.holdingStart]

/-- **Quenched Dynkin expectation at completed arrivals.** The only supplied
realization premise is the a.e. identification of holding times with the
explicit product's exponential coordinates. The underlying path and count
endpoint are the actual `JumpClock` objects, not a Poisson fixed-time mixture. -/
theorem integral_continuousCorrectedProcess_jumpTime
    (clock : (ℕ → ℝ) → JumpClock)
    (hclock : ∀ᵐ T ∂dynkinRateTwoGapLaw, ∀ k, (clock T).holdingTime k = T k)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (n : ℕ) :
    ∫ z : (ℕ → ℝ) × (ℕ → Choice),
      continuousCorrectedProcess (clock z.1) i F ω start z.2 ((clock z.1).jumpTime n)
      ∂dynkinQuenchedClockSkeletonLaw ω start = 0 := by
  calc
    _ = ∫ z : (ℕ → ℝ) × (ℕ → Choice),
        (∑ k ∈ Finset.range (n + 1),
          continuousDynkinInnovation (clock z.1) i F ω start z.2 k)
        ∂dynkinQuenchedClockSkeletonLaw ω start := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => continuousCorrectedProcess_jumpTime_eq_sum
        (clock z.1) i F ω start z.2 n)
    _ = ∫ z : (ℕ → ℝ) × (ℕ → Choice),
        (∑ k ∈ Finset.range (n + 1), rawContinuousDynkinInnovation z.1 i F ω start z.2 k)
        ∂dynkinQuenchedClockSkeletonLaw ω start := by
      apply integral_congr_ae
      have hz : ∀ᵐ z ∂dynkinRateTwoGapLaw.prod (skeletonLaw ω start),
          ∀ k, (clock z.1).holdingTime k = z.1 k :=
        Measure.quasiMeasurePreserving_fst.ae hclock
      exact hz.mono (fun z hz => Finset.sum_congr rfl (fun k _ =>
        continuousDynkinInnovation_eq_raw_of_holdingTime
          (clock z.1) z.1 hz i F ω start z.2 k))
    _ = 0 := integral_sum_rawContinuousDynkinInnovation i F ω start (n + 1)

/-- The completed-arrival expectation for the actual constructed, unbanded,
offset-marginal tiled-cell corrector. No environmental average or cell equation
is added. -/
theorem integral_tiledTrialContinuousCorrectedProcess_jumpTime
    (D : StationaryModel) (G : StationaryCellTrial.FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P : FiniteCell.Datum2)
    (clock : (ℕ → ℝ) → JumpClock)
    (hclock : ∀ᵐ T ∂dynkinRateTwoGapLaw, ∀ k, (clock T).holdingTime k = T k)
    (i : Axis) (ω : Environment) (start : Lattice) (n : ℕ) :
    ∫ z : (ℕ → ℝ) × (ℕ → Choice),
      continuousCorrectedProcess (clock z.1) i (tiledTrialObservable D G U ν hν P)
        ω start z.2 ((clock z.1).jumpTime n)
      ∂dynkinQuenchedClockSkeletonLaw ω start = 0 := by
  exact integral_continuousCorrectedProcess_jumpTime clock hclock i
    (tiledTrialObservable D G U ν hν P) ω start n

/-- A deterministic-real-time integrated decomposition with its remaining two
integrability requirements visible. This deliberately does not evaluate either
integral as zero: the count is random and the last holding interval is
unfinished. -/
theorem integral_continuousCorrectedProcess_eq_integral_sum_sub_unfinished
    (clock : (ℕ → ℝ) → JumpClock)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (t : ℝ)
    (hsum : Integrable
      (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
        ∑ k ∈ Finset.range ((clock z.1).count t),
          continuousDynkinInnovation (clock z.1) i F ω start z.2 k)
      (dynkinQuenchedClockSkeletonLaw ω start))
    (hunfinished : Integrable
      (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
        (((t - (clock z.1).holdingStart ((clock z.1).count t) : ℝ) : ℂ) *
          continuousCorrectedDrift i F ω start z.2 ((clock z.1).count t)))
      (dynkinQuenchedClockSkeletonLaw ω start)) :
    ∫ z : (ℕ → ℝ) × (ℕ → Choice), continuousCorrectedProcess (clock z.1)
        i F ω start z.2 t ∂dynkinQuenchedClockSkeletonLaw ω start =
      (∫ z : (ℕ → ℝ) × (ℕ → Choice),
        (∑ k ∈ Finset.range ((clock z.1).count t),
          continuousDynkinInnovation (clock z.1) i F ω start z.2 k)
        ∂dynkinQuenchedClockSkeletonLaw ω start) -
      (∫ z : (ℕ → ℝ) × (ℕ → Choice),
        (((t - (clock z.1).holdingStart ((clock z.1).count t) : ℝ) : ℂ) *
          continuousCorrectedDrift i F ω start z.2 ((clock z.1).count t))
        ∂dynkinQuenchedClockSkeletonLaw ω start) := by
  calc
    _ = ∫ z : (ℕ → ℝ) × (ℕ → Choice),
        ((∑ k ∈ Finset.range ((clock z.1).count t),
          continuousDynkinInnovation (clock z.1) i F ω start z.2 k) -
        (((t - (clock z.1).holdingStart ((clock z.1).count t) : ℝ) : ℂ) *
          continuousCorrectedDrift i F ω start z.2 ((clock z.1).count t)))
        ∂dynkinQuenchedClockSkeletonLaw ω start := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => continuousCorrectedProcess_eq_sum_dynkinInnovations
        (clock z.1) i F ω start z.2 t)
    _ = _ := integral_sub hsum hunfinished

end

end SquareIce.FullPlaneWalk
