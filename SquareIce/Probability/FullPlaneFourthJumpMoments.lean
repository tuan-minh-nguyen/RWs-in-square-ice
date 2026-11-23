/-
Fourth-jump energy of the genuine full-plane square-ice walk.

Every outgoing skeleton jump has Euclidean squared norm one.  Consequently
its total fourth-power jump energy up to the Poisson time cutoff is exactly
the realized clock count, not merely bounded by the fourth displacement
moment.  We compute its quenched and annealed means exactly and state the
normalized decay needed for the bounded-jump part of a martingale limit
argument.  The corrector jumps of the martingales in `qip` are a separate
input and are not constructed here.
-/
import SquareIce.Probability.FullPlaneContinuousMoments

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- The sum of fourth powers of all actual skeleton jumps up to the realized
clock count.  Since `sqNorm` is squared Euclidean norm, squaring it gives the
fourth power of Euclidean jump length. -/
def fullPlaneFourthJumpEnergy (q : ℕ × (ℕ → Choice)) : ℝ :=
  ∑ k ∈ Finset.range q.1, (sqNorm (spatialJump (q.2 k))) ^ 2

/-- Pathwise exact identity: each genuine nearest-neighbour jump contributes
exactly one to fourth-jump energy. -/
@[simp] lemma fullPlaneFourthJumpEnergy_eq_clockCount
    (q : ℕ × (ℕ → Choice)) :
    fullPlaneFourthJumpEnergy q = (q.1 : ℝ) := by
  simp [fullPlaneFourthJumpEnergy]

/-- Integrability of the identity map under the rate-two Poisson clock. -/
lemma integrable_nat_clock (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun k : ℕ => (k : ℝ)) Po(clockRate t ht) := by
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  apply (summable_nat_mul_rateTwoPoissonWeight t).congr
  intro k
  rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
  simp only [rateTwoPoissonWeight, coe_clockRate]
  ring

/-- Exact Poisson mean of the clock, in integral form. -/
lemma integral_nat_clock (t : ℝ) (ht : 0 ≤ t) :
    (∫ k : ℕ, (k : ℝ) ∂Po(clockRate t ht)) = 2 * t := by
  rw [ProbabilityTheory.integral_poissonMeasure' (integrable_nat_clock t ht)]
  calc
    (∑' k : ℕ, (Real.exp (-(clockRate t ht : ℝ)) * (clockRate t ht : ℝ) ^ k /
        (k.factorial : ℝ)) • (k : ℝ)) =
        ∑' k : ℕ, (k : ℝ) * rateTwoPoissonWeight t k := by
      apply tsum_congr
      intro k
      simp only [coe_clockRate, smul_eq_mul, rateTwoPoissonWeight]
      ring
    _ = 2 * t := tsum_nat_mul_rateTwoPoissonWeight t

/-- Quenched fourth-jump moment on the actual full-plane clock--skeleton law,
with the same nonnegative-time cutoff used by the continuous second moment. -/
noncomputable def fullPlaneQuenchedFourthJumpMoment
    (ω : Environment) (start : Lattice) (t : ℝ) : ℝ :=
  ∫ q, fullPlaneFourthJumpEnergy q ∂jointClockSkeletonLaw ω start
    (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)

/-- The quenched fourth-jump moment is exactly `2 * max t 0`, uniformly in
both the environment and the starting point. -/
theorem fullPlaneQuenchedFourthJumpMoment_eq
    (ω : Environment) (start : Lattice) (t : ℝ) :
    fullPlaneQuenchedFourthJumpMoment ω start t = 2 * TorusWalk.timeCut t := by
  let ht := TorusWalk.timeCut_nonneg t
  have hclock : Integrable (fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ))
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut t) ht) := by
    rw [jointClockSkeletonLaw]
    exact (integrable_nat_clock (TorusWalk.timeCut t) ht).comp_fst
      (skeletonLaw ω start)
  unfold fullPlaneQuenchedFourthJumpMoment
  simp_rw [fullPlaneFourthJumpEnergy_eq_clockCount]
  change (∫ q : ℕ × (ℕ → Choice), (q.1 : ℝ)
    ∂jointClockSkeletonLaw ω start (TorusWalk.timeCut t) ht) = _
  rw [jointClockSkeletonLaw, integral_prod _ hclock]
  simpa using integral_nat_clock (TorusWalk.timeCut t) ht

/-- Annealed fourth-jump moment against the supplied full-plane environment
law. -/
noncomputable def fullPlaneAnnealedFourthJumpMoment
    (D : StationaryModel) (start : Lattice) (t : ℝ) : ℝ :=
  ∫ ω, fullPlaneQuenchedFourthJumpMoment ω start t ∂D.π

/-- The exact fourth-jump mean survives annealing with no stationarity or
independence premise beyond those already packaged in `D`. -/
theorem fullPlaneAnnealedFourthJumpMoment_eq
    (D : StationaryModel) (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedFourthJumpMoment D start t = 2 * TorusWalk.timeCut t := by
  unfold fullPlaneAnnealedFourthJumpMoment
  simp_rw [fullPlaneQuenchedFourthJumpMoment_eq]
  simp

/-- Fourth-jump energy after deterministic spatial normalization `a`. -/
noncomputable def normalizedFullPlaneQuenchedFourthJumpMoment
    (a : ℝ) (ω : Environment) (start : Lattice) (t : ℝ) : ℝ :=
  fullPlaneQuenchedFourthJumpMoment ω start t / a ^ 4

@[simp] lemma normalizedFullPlaneQuenchedFourthJumpMoment_eq
    (a : ℝ) (ω : Environment) (start : Lattice) (t : ℝ) :
    normalizedFullPlaneQuenchedFourthJumpMoment a ω start t =
      2 * TorusWalk.timeCut t / a ^ 4 := by
  rw [normalizedFullPlaneQuenchedFourthJumpMoment,
    fullPlaneQuenchedFourthJumpMoment_eq]

/-- The normalized fourth-jump means vanish along any time/normalization
scales satisfying `T n / a n ^ 4 → 0`.  This is a quenched statement for
every fixed environment, with no convergence-in-probability relaxation. -/
theorem tendsto_normalizedFullPlaneQuenchedFourthJumpMoment
    (ω : Environment) (start : Lattice) (T a : ℕ → ℝ) {s : ℝ}
    (hT : ∀ n, 0 ≤ T n) (hs : 0 ≤ s)
    (hscale : Tendsto (fun n => T n / a n ^ 4) atTop (𝓝 0)) :
    Tendsto (fun n => normalizedFullPlaneQuenchedFourthJumpMoment
      (a n) ω start (T n * s)) atTop (𝓝 0) := by
  have h := hscale.const_mul (2 * s)
  convert h using 1
  · funext n
    rw [normalizedFullPlaneQuenchedFourthJumpMoment_eq,
      TorusWalk.timeCut_of_nonneg (mul_nonneg (hT n) hs)]
    ring
  · simp

/-- A real two-dimensional corrector evaluated before and after one actual
skeleton transition. -/
def correctorSkeletonJump
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    WithLp 2 (ℝ × ℝ) :=
  u (environmentSeen ω start C (k + 1)) - u (environmentSeen ω start C k)

/-- The jump of the corrected displacement.  Additive drift integrals do not
jump, so this is also the jump of the corrected-martingale expression in the
paper whenever `u` is its corrector. -/
def correctedSkeletonJump
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    WithLp 2 (ℝ × ℝ) :=
  euclideanEmbed (spatialJump (C k)) + correctorSkeletonJump u ω start C k

/-- Corrected jumps decompose exactly along one skeleton step. -/
lemma correctedSkeletonJump_eq_displacement_add_corrector
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    correctedSkeletonJump u ω start C k =
      euclideanEmbed (displacement start C (k + 1) - displacement start C k) +
        correctorSkeletonJump u ω start C k := by
  rw [displacement_succ]
  simp [correctedSkeletonJump]

/-- Fourth-power energy of just the corrector jumps up to the clock count. -/
def correctorFourthJumpEnergy
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (q : ℕ × (ℕ → Choice)) : ℝ :=
  ∑ k ∈ Finset.range q.1, ‖correctorSkeletonJump u ω start q.2 k‖ ^ 4

/-- Fourth-power energy of all corrected displacement jumps up to the clock
count. -/
def correctedFourthJumpEnergy
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (q : ℕ × (ℕ → Choice)) : ℝ :=
  ∑ k ∈ Finset.range q.1, ‖correctedSkeletonJump u ω start q.2 k‖ ^ 4

@[simp] lemma norm_euclideanEmbed_spatialJump (c : Choice) :
    ‖euclideanEmbed (spatialJump c)‖ = 1 := by
  have hsq : ‖euclideanEmbed (spatialJump c)‖ ^ 2 = 1 := by
    rw [euclideanEmbed_norm_sq, sqNorm_spatialJump]
  nlinarith [norm_nonneg (euclideanEmbed (spatialJump c))]

/-- The fourth-power triangle inequality, with the sharp two-term convexity
constant `2^(4-1) = 8`. -/
lemma norm_add_pow_four_le_eight {E : Type*} [NormedAddCommGroup E]
    (x y : E) : ‖x + y‖ ^ 4 ≤ 8 * (‖x‖ ^ 4 + ‖y‖ ^ 4) := by
  calc
    ‖x + y‖ ^ 4 ≤ (‖x‖ + ‖y‖) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 4
    _ ≤ 8 * (‖x‖ ^ 4 + ‖y‖ ^ 4) := by
      have h := add_pow_le (norm_nonneg x) (norm_nonneg y) 4
      norm_num at h
      exact h

/-- Exact pointwise reduction: the corrected fourth-jump energy is bounded by
eight times the original clock count plus the corrector fourth-jump energy. -/
lemma correctedFourthJumpEnergy_le
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (q : ℕ × (ℕ → Choice)) :
    correctedFourthJumpEnergy u ω start q ≤
      8 * ((q.1 : ℝ) + correctorFourthJumpEnergy u ω start q) := by
  unfold correctedFourthJumpEnergy correctorFourthJumpEnergy correctedSkeletonJump
  calc
    (∑ k ∈ Finset.range q.1,
        ‖euclideanEmbed (spatialJump (q.2 k)) +
          correctorSkeletonJump u ω start q.2 k‖ ^ 4) ≤
        ∑ k ∈ Finset.range q.1,
          8 * (1 + ‖correctorSkeletonJump u ω start q.2 k‖ ^ 4) := by
      apply Finset.sum_le_sum
      intro k _hk
      calc
        ‖euclideanEmbed (spatialJump (q.2 k)) +
            correctorSkeletonJump u ω start q.2 k‖ ^ 4 ≤
            8 * (‖euclideanEmbed (spatialJump (q.2 k))‖ ^ 4 +
              ‖correctorSkeletonJump u ω start q.2 k‖ ^ 4) :=
          norm_add_pow_four_le_eight _ _
        _ = 8 * (1 + ‖correctorSkeletonJump u ω start q.2 k‖ ^ 4) := by
          rw [norm_euclideanEmbed_spatialJump]
          norm_num
    _ = 8 * ((q.1 : ℝ) +
        ∑ k ∈ Finset.range q.1, ‖correctorSkeletonJump u ω start q.2 k‖ ^ 4) := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      ring

lemma correctorFourthJumpEnergy_nonneg
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (q : ℕ × (ℕ → Choice)) :
    0 ≤ correctorFourthJumpEnergy u ω start q := by
  unfold correctorFourthJumpEnergy
  positivity

lemma correctedFourthJumpEnergy_nonneg
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (q : ℕ × (ℕ → Choice)) :
    0 ≤ correctedFourthJumpEnergy u ω start q := by
  unfold correctedFourthJumpEnergy
  positivity

lemma measurable_correctorSkeletonJump
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (k : ℕ) :
    Measurable (fun C : ℕ → Choice => correctorSkeletonJump u ω start C k) := by
  exact (hu.comp (measurable_environmentSeen ω start (k + 1))).sub
    (hu.comp (measurable_environmentSeen ω start k))

lemma measurable_correctedSkeletonJump
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (k : ℕ) :
    Measurable (fun C : ℕ → Choice => correctedSkeletonJump u ω start C k) := by
  apply Measurable.add _ (measurable_correctorSkeletonJump hu ω start k)
  exact (measurable_of_countable
    (fun c : Choice => euclideanEmbed (spatialJump c))).comp (measurable_pi_apply k)

/-- Measurability of the finite, randomly truncated corrector jump sum. -/
lemma measurable_correctorFourthJumpEnergy
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) :
    Measurable (fun q : ℕ × (ℕ → Choice) => correctorFourthJumpEnergy u ω start q) := by
  let F : (ℕ → Choice) → ℕ → ℝ := fun C n =>
    ∑ k ∈ Finset.range n, ‖correctorSkeletonJump u ω start C k‖ ^ 4
  have hF : Measurable F := measurable_pi_lambda _ (fun n => by
    apply Finset.measurable_sum
    intro k _hk
    exact (measurable_correctorSkeletonJump hu ω start k).norm.pow_const 4)
  change Measurable (fun q : ℕ × (ℕ → Choice) => F q.2 q.1)
  exact measurable_nat_eval.comp
    (measurable_fst.prodMk (hF.comp measurable_snd))

/-- Measurability of the corrected fourth-jump energy, including its random
finite upper limit. -/
lemma measurable_correctedFourthJumpEnergy
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) :
    Measurable (fun q : ℕ × (ℕ → Choice) => correctedFourthJumpEnergy u ω start q) := by
  let F : (ℕ → Choice) → ℕ → ℝ := fun C n =>
    ∑ k ∈ Finset.range n, ‖correctedSkeletonJump u ω start C k‖ ^ 4
  have hF : Measurable F := measurable_pi_lambda _ (fun n => by
    apply Finset.measurable_sum
    intro k _hk
    exact (measurable_correctedSkeletonJump hu ω start k).norm.pow_const 4)
  change Measurable (fun q : ℕ × (ℕ → Choice) => F q.2 q.1)
  exact measurable_nat_eval.comp
    (measurable_fst.prodMk (hF.comp measurable_snd))

/-- Quenched integral of the corrector-only fourth-jump energy. -/
noncomputable def fullPlaneQuenchedCorrectorFourthJumpMoment
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t : ℝ) : ℝ :=
  ∫ q, correctorFourthJumpEnergy u ω start q ∂jointClockSkeletonLaw ω start
    (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)

/-- Quenched fourth-jump moment of the corrected full-plane displacement. -/
noncomputable def fullPlaneQuenchedCorrectedFourthJumpMoment
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t : ℝ) : ℝ :=
  ∫ q, correctedFourthJumpEnergy u ω start q ∂jointClockSkeletonLaw ω start
    (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)

/-- The clock-count integral in the same form used in the corrected bound. -/
lemma integral_clockCount_jointClockSkeletonLaw_timeCut
    (ω : Environment) (start : Lattice) (t : ℝ) :
    (∫ q : ℕ × (ℕ → Choice), (q.1 : ℝ) ∂jointClockSkeletonLaw ω start
      (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)) =
      2 * TorusWalk.timeCut t := by
  have h := fullPlaneQuenchedFourthJumpMoment_eq ω start t
  unfold fullPlaneQuenchedFourthJumpMoment at h
  simpa only [fullPlaneFourthJumpEnergy_eq_clockCount] using h

/-- **Quenched corrected-jump reduction.**  For every measurable real
corrector, integrability of its literal fourth-jump energy implies both
integrability of the corrected energy and the displayed estimate.  The
remaining probabilistic input is exactly
`fullPlaneQuenchedCorrectorFourthJumpMoment`; no moment or independence of the
corrector is invented. -/
theorem fullPlaneQuenchedCorrectedFourthJumpMoment_le
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (t : ℝ)
    (hcorr : Integrable (fun q : ℕ × (ℕ → Choice) =>
      correctorFourthJumpEnergy u ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
        (TorusWalk.timeCut_nonneg t))) :
    fullPlaneQuenchedCorrectedFourthJumpMoment u ω start t ≤
      8 * (2 * TorusWalk.timeCut t +
        fullPlaneQuenchedCorrectorFourthJumpMoment u ω start t) := by
  have hN : Integrable (fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ))
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
        (TorusWalk.timeCut_nonneg t)) := by
    rw [jointClockSkeletonLaw]
    exact (integrable_nat_clock (TorusWalk.timeCut t)
      (TorusWalk.timeCut_nonneg t)).comp_fst (skeletonLaw ω start)
  have hdom : Integrable (fun q : ℕ × (ℕ → Choice) =>
      8 * ((q.1 : ℝ) + correctorFourthJumpEnergy u ω start q))
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
        (TorusWalk.timeCut_nonneg t)) := (hN.add hcorr).const_mul 8
  have hcorrected : Integrable (fun q : ℕ × (ℕ → Choice) =>
      correctedFourthJumpEnergy u ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
        (TorusWalk.timeCut_nonneg t)) := by
    apply hdom.mono'
      (measurable_correctedFourthJumpEnergy hu ω start).aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_of_nonneg (correctedFourthJumpEnergy_nonneg u ω start q)]
    exact correctedFourthJumpEnergy_le u ω start q
  unfold fullPlaneQuenchedCorrectedFourthJumpMoment
    fullPlaneQuenchedCorrectorFourthJumpMoment
  calc
    (∫ q, correctedFourthJumpEnergy u ω start q
      ∂jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
        (TorusWalk.timeCut_nonneg t)) ≤
        ∫ q, 8 * ((q.1 : ℝ) + correctorFourthJumpEnergy u ω start q)
          ∂jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
            (TorusWalk.timeCut_nonneg t) :=
      integral_mono hcorrected hdom (correctedFourthJumpEnergy_le u ω start)
    _ = 8 * ((∫ q : ℕ × (ℕ → Choice), (q.1 : ℝ)
          ∂jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
            (TorusWalk.timeCut_nonneg t)) +
        ∫ q, correctorFourthJumpEnergy u ω start q
          ∂jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
            (TorusWalk.timeCut_nonneg t)) := by
      rw [integral_const_mul, integral_add hN hcorr]
    _ = 8 * (2 * TorusWalk.timeCut t +
        ∫ q, correctorFourthJumpEnergy u ω start q
          ∂jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
            (TorusWalk.timeCut_nonneg t)) := by
      rw [integral_clockCount_jointClockSkeletonLaw_timeCut]

/-- Normalized Lindeberg fourth-jump consequence of the quenched reduction.
The corrector is explicitly allowed to vary with the scale, as in `qip`.
The sole corrector premise, beyond integrability at each time horizon, is
convergence to zero of its normalized quenched fourth-jump moment. -/
theorem tendsto_normalized_fullPlaneQuenchedCorrectedFourthJumpMoment
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ))
    (hu : ∀ n, Measurable (U n))
    (ω : Environment) (start : Lattice) (T a : ℕ → ℝ) {s : ℝ}
    (hT : ∀ n, 0 ≤ T n) (hs : 0 ≤ s)
    (hscale : Tendsto (fun n => T n / a n ^ 4) atTop (𝓝 0))
    (hcorr : ∀ n, Integrable (fun q : ℕ × (ℕ → Choice) =>
      correctorFourthJumpEnergy (U n) ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut (T n * s))
        (TorusWalk.timeCut_nonneg (T n * s))))
    (hcorr_lim : Tendsto (fun n =>
      fullPlaneQuenchedCorrectorFourthJumpMoment (U n) ω start (T n * s) /
        a n ^ 4) atTop (𝓝 0)) :
    Tendsto (fun n =>
      fullPlaneQuenchedCorrectedFourthJumpMoment (U n) ω start (T n * s) /
        a n ^ 4) atTop (𝓝 0) := by
  have horig := tendsto_normalizedFullPlaneQuenchedFourthJumpMoment
    ω start T a hT hs hscale
  have hupper : Tendsto (fun n =>
      8 * (normalizedFullPlaneQuenchedFourthJumpMoment (a n) ω start (T n * s) +
        fullPlaneQuenchedCorrectorFourthJumpMoment (U n) ω start (T n * s) /
          a n ^ 4)) atTop (𝓝 0) := by
    have h := (horig.add hcorr_lim).const_mul 8
    simpa using h
  apply squeeze_zero (fun n => ?_) (fun n => ?_) hupper
  · apply div_nonneg _ (by positivity)
    exact integral_nonneg fun q => correctedFourthJumpEnergy_nonneg (U n) ω start q
  · calc
      fullPlaneQuenchedCorrectedFourthJumpMoment (U n) ω start (T n * s) /
          a n ^ 4 ≤
        (8 * (2 * TorusWalk.timeCut (T n * s) +
          fullPlaneQuenchedCorrectorFourthJumpMoment (U n) ω start (T n * s))) /
            a n ^ 4 := by
        exact div_le_div_of_nonneg_right
          (fullPlaneQuenchedCorrectedFourthJumpMoment_le (hu n) ω start (T n * s)
            (hcorr n)) (by positivity)
      _ = 8 * (normalizedFullPlaneQuenchedFourthJumpMoment
          (a n) ω start (T n * s) +
          fullPlaneQuenchedCorrectorFourthJumpMoment (U n) ω start (T n * s) /
            a n ^ 4) := by
        rw [normalizedFullPlaneQuenchedFourthJumpMoment_eq]
        ring

end
end SquareIce.FullPlaneWalk

#print axioms SquareIce.FullPlaneWalk.fullPlaneFourthJumpEnergy_eq_clockCount
#print axioms SquareIce.FullPlaneWalk.integral_nat_clock
#print axioms SquareIce.FullPlaneWalk.fullPlaneQuenchedFourthJumpMoment_eq
#print axioms SquareIce.FullPlaneWalk.fullPlaneAnnealedFourthJumpMoment_eq
#print axioms SquareIce.FullPlaneWalk.tendsto_normalizedFullPlaneQuenchedFourthJumpMoment
#print axioms SquareIce.FullPlaneWalk.correctedSkeletonJump_eq_displacement_add_corrector
#print axioms SquareIce.FullPlaneWalk.correctedFourthJumpEnergy_le
#print axioms SquareIce.FullPlaneWalk.fullPlaneQuenchedCorrectedFourthJumpMoment_le
#print axioms SquareIce.FullPlaneWalk.tendsto_normalized_fullPlaneQuenchedCorrectedFourthJumpMoment
