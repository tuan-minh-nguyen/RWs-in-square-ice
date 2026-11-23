/-
Bounded-band fourth-jump control for genuine scale-dependent correctors of the
full-plane square-ice skeleton.

The radial band below is a construction, not an assertion that the cell
corrector is uniformly bounded.  It converts any real environment field into
a measurable field with prescribed norm band.  We then estimate the literal
corrector jumps, integrate against the actual independent Poisson clock and
square-ice skeleton law, and derive normalized decay and summability tests.
No cell equation, phase lift or martingale property is assumed or proved here.
-/
import SquareIce.Probability.FullPlaneFourthJumpMoments

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- Radial restriction of a vector to the closed norm ball of radius `B`.
The coefficient is one inside the ball and `B / ‖x‖` outside it (with the
natural zero convention when `x = 0`). -/
def radialBand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℝ) (x : E) : E := min 1 (B / ‖x‖) • x

@[simp] lemma radialBand_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : ℝ) : radialBand B (0 : E) = 0 := by
  simp [radialBand]

lemma radialBand_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ} (_hB : 0 ≤ B) {x : E} (hx : ‖x‖ ≤ B) : radialBand B x = x := by
  by_cases hzero : ‖x‖ = 0
  · have : x = 0 := norm_eq_zero.mp hzero
    simp [this]
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hzero)
    have hc : 1 ≤ B / ‖x‖ := (le_div_iff₀ hpos).2 (by simpa using hx)
    simp [radialBand, min_eq_left hc]

lemma radialBand_of_norm_ge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : ℝ} {x : E} (hx : B ≤ ‖x‖) :
    radialBand B x = (B / ‖x‖) • x := by
  by_cases hzero : ‖x‖ = 0
  · simp [radialBand, hzero]
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hzero)
    have hc : B / ‖x‖ ≤ 1 := (div_le_one hpos).2 hx
    simp [radialBand, min_eq_right hc]

lemma norm_radialBand_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ} (hB : 0 ≤ B) (x : E) : ‖radialBand B x‖ ≤ B := by
  by_cases hx : ‖x‖ ≤ B
  · rw [radialBand_of_le hB hx]
    exact hx
  · have hBx : B ≤ ‖x‖ := le_of_not_ge hx
    rw [radialBand_of_norm_ge hBx, norm_smul, Real.norm_eq_abs]
    by_cases hzero : ‖x‖ = 0
    · simp [hzero, hB]
    · rw [abs_of_nonneg (div_nonneg hB (norm_nonneg x)), div_mul_cancel₀ B hzero]

/-- Measurability of the radial band of a measurable environment field. -/
lemma measurable_radialBand_comp
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u) (B : ℝ) :
    Measurable (fun ω => radialBand B (u ω)) := by
  exact (measurable_const.min (measurable_const.div hu.norm)).smul hu

/-- Any scale-dependent family of real fields, explicitly restricted to its
scale-dependent bands. -/
def radialBandFamily (B : ℕ → ℝ)
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) :
    ℕ → Environment → WithLp 2 (ℝ × ℝ) :=
  fun n ω => radialBand (B n) (U n ω)

lemma measurable_radialBandFamily (B : ℕ → ℝ)
    {U : ℕ → Environment → WithLp 2 (ℝ × ℝ)} (hu : ∀ n, Measurable (U n)) :
    ∀ n, Measurable (radialBandFamily B U n) := by
  intro n
  exact measurable_radialBand_comp (hu n) (B n)

lemma norm_radialBandFamily_le {B : ℕ → ℝ} (hB : ∀ n, 0 ≤ B n)
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) :
    ∀ n ω, ‖radialBandFamily B U n ω‖ ≤ B n := by
  intro n ω
  exact norm_radialBand_le (hB n) (U n ω)

/-- Pointwise norm bound for the corrector jumps of any field taking values in
the closed band of radius `B`. -/
lemma norm_correctorSkeletonJump_le_two_mul
    {u : Environment → WithLp 2 (ℝ × ℝ)} {B : ℝ}
    (hbound : ∀ ω, ‖u ω‖ ≤ B) (ω : Environment) (start : Lattice)
    (C : ℕ → Choice) (k : ℕ) :
    ‖correctorSkeletonJump u ω start C k‖ ≤ 2 * B := by
  unfold correctorSkeletonJump
  calc
    ‖u (environmentSeen ω start C (k + 1)) - u (environmentSeen ω start C k)‖ ≤
        ‖u (environmentSeen ω start C (k + 1))‖ +
          ‖u (environmentSeen ω start C k)‖ := norm_sub_le _ _
    _ ≤ B + B := add_le_add (hbound _) (hbound _)
    _ = 2 * B := by ring

/-- Pathwise fourth-jump energy bound for a bounded real corrector, on the
literal random skeleton and with the literal realized clock count. -/
lemma correctorFourthJumpEnergy_le_of_bounded
    {u : Environment → WithLp 2 (ℝ × ℝ)} {B : ℝ} (_hB : 0 ≤ B)
    (hbound : ∀ ω, ‖u ω‖ ≤ B) (ω : Environment) (start : Lattice)
    (q : ℕ × (ℕ → Choice)) :
    correctorFourthJumpEnergy u ω start q ≤ 16 * B ^ 4 * (q.1 : ℝ) := by
  unfold correctorFourthJumpEnergy
  calc
    (∑ k ∈ Finset.range q.1, ‖correctorSkeletonJump u ω start q.2 k‖ ^ 4) ≤
        ∑ _k ∈ Finset.range q.1, 16 * B ^ 4 := by
      apply Finset.sum_le_sum
      intro k _hk
      have hnorm := norm_correctorSkeletonJump_le_two_mul hbound ω start q.2 k
      calc
        ‖correctorSkeletonJump u ω start q.2 k‖ ^ 4 ≤ (2 * B) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 4
        _ = 16 * B ^ 4 := by ring
    _ = 16 * B ^ 4 * (q.1 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- Integrability of the bounded corrector's fourth-jump energy.  The only
probabilistic input is the already established first moment of the independent
Poisson clock. -/
lemma integrable_correctorFourthJumpEnergy_of_bounded
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (ω : Environment) (start : Lattice) (t : ℝ) :
    Integrable (fun q : ℕ × (ℕ → Choice) => correctorFourthJumpEnergy u ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
        (TorusWalk.timeCut_nonneg t)) := by
  let μ := jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
    (TorusWalk.timeCut_nonneg t)
  have hN : Integrable (fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ)) μ := by
    rw [show μ = jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
      (TorusWalk.timeCut_nonneg t) from rfl, jointClockSkeletonLaw]
    exact (integrable_nat_clock (TorusWalk.timeCut t)
      (TorusWalk.timeCut_nonneg t)).comp_fst (skeletonLaw ω start)
  have hdom : Integrable (fun q : ℕ × (ℕ → Choice) =>
      16 * B ^ 4 * (q.1 : ℝ)) μ := hN.const_mul (16 * B ^ 4)
  apply hdom.mono' (measurable_correctorFourthJumpEnergy hu ω start).aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_of_nonneg (correctorFourthJumpEnergy_nonneg u ω start q)]
  exact correctorFourthJumpEnergy_le_of_bounded hB hbound ω start q

/-- Exact quenched band estimate on the genuine full-plane law.  The constant
`32` is `16` for one corrector jump times the rate-two Poisson mean. -/
theorem fullPlaneQuenchedCorrectorFourthJumpMoment_le_of_bounded
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (ω : Environment) (start : Lattice) (t : ℝ) :
    fullPlaneQuenchedCorrectorFourthJumpMoment u ω start t ≤
      32 * B ^ 4 * TorusWalk.timeCut t := by
  let μ := jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
    (TorusWalk.timeCut_nonneg t)
  have hN : Integrable (fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ)) μ := by
    rw [show μ = jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
      (TorusWalk.timeCut_nonneg t) from rfl, jointClockSkeletonLaw]
    exact (integrable_nat_clock (TorusWalk.timeCut t)
      (TorusWalk.timeCut_nonneg t)).comp_fst (skeletonLaw ω start)
  have hdom : Integrable (fun q : ℕ × (ℕ → Choice) =>
      16 * B ^ 4 * (q.1 : ℝ)) μ := hN.const_mul (16 * B ^ 4)
  have hcorr := integrable_correctorFourthJumpEnergy_of_bounded
    hu hB hbound ω start t
  unfold fullPlaneQuenchedCorrectorFourthJumpMoment
  calc
    (∫ q, correctorFourthJumpEnergy u ω start q ∂μ) ≤
        ∫ q, 16 * B ^ 4 * (q.1 : ℝ) ∂μ :=
      integral_mono hcorr hdom (correctorFourthJumpEnergy_le_of_bounded hB hbound ω start)
    _ = 16 * B ^ 4 * ∫ q : ℕ × (ℕ → Choice), (q.1 : ℝ) ∂μ := by
      rw [integral_const_mul]
    _ = 32 * B ^ 4 * TorusWalk.timeCut t := by
      rw [show (∫ q : ℕ × (ℕ → Choice), (q.1 : ℝ) ∂μ) =
        2 * TorusWalk.timeCut t from
          integral_clockCount_jointClockSkeletonLaw_timeCut ω start t]
      ring

/-- Specialized to the explicit radial stop of a measurable field. -/
theorem fullPlaneQuenchedCorrectorFourthJumpMoment_radialBand_le
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (ω : Environment) (start : Lattice) (t : ℝ) :
    fullPlaneQuenchedCorrectorFourthJumpMoment
      (fun ω => radialBand B (u ω)) ω start t ≤
        32 * B ^ 4 * TorusWalk.timeCut t := by
  exact fullPlaneQuenchedCorrectorFourthJumpMoment_le_of_bounded
    (measurable_radialBand_comp hu B) hB (fun ξ => norm_radialBand_le hB (u ξ)) ω start t

/-- Uniformly quenched normalized decay for a whole scale-dependent family of
bounded correctors.  Besides the original clock scale `T n / a n ^ 4 → 0`, the
single new band condition is `B n ^ 4 * T n / a n ^ 4 → 0`. -/
theorem tendsto_normalized_fullPlaneQuenchedCorrectorFourthJumpMoment_of_bounded
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (ω : Environment) (start : Lattice) (T a : ℕ → ℝ) {s : ℝ}
    (hT : ∀ n, 0 ≤ T n) (hs : 0 ≤ s)
    (hband : Tendsto (fun n => B n ^ 4 * T n / a n ^ 4) atTop (𝓝 0)) :
    Tendsto (fun n =>
      fullPlaneQuenchedCorrectorFourthJumpMoment (U n) ω start (T n * s) /
        a n ^ 4) atTop (𝓝 0) := by
  have hmajor : Tendsto (fun n => 32 * s * (B n ^ 4 * T n / a n ^ 4))
      atTop (𝓝 0) := by
    simpa using hband.const_mul (32 * s)
  apply squeeze_zero (fun n => ?_) (fun n => ?_) hmajor
  · exact div_nonneg (integral_nonneg fun q =>
      correctorFourthJumpEnergy_nonneg (U n) ω start q) (by positivity)
  · calc
      fullPlaneQuenchedCorrectorFourthJumpMoment (U n) ω start (T n * s) /
          a n ^ 4 ≤ (32 * B n ^ 4 * TorusWalk.timeCut (T n * s)) / a n ^ 4 :=
        div_le_div_of_nonneg_right
          (fullPlaneQuenchedCorrectorFourthJumpMoment_le_of_bounded
            (hu n) (hB n) (hbound n) ω start (T n * s)) (by positivity)
      _ = 32 * s * (B n ^ 4 * T n / a n ^ 4) := by
        rw [TorusWalk.timeCut_of_nonneg (mul_nonneg (hT n) hs)]
        ring

/-- The existing corrected-fourth-jump reduction becomes unconditional in its
corrector-moment premises after imposing an explicit norm band. -/
theorem tendsto_normalized_fullPlaneQuenchedCorrectedFourthJumpMoment_of_bounded
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (ω : Environment) (start : Lattice) (T a : ℕ → ℝ) {s : ℝ}
    (hT : ∀ n, 0 ≤ T n) (hs : 0 ≤ s)
    (hscale : Tendsto (fun n => T n / a n ^ 4) atTop (𝓝 0))
    (hband : Tendsto (fun n => B n ^ 4 * T n / a n ^ 4) atTop (𝓝 0)) :
    Tendsto (fun n =>
      fullPlaneQuenchedCorrectedFourthJumpMoment (U n) ω start (T n * s) /
        a n ^ 4) atTop (𝓝 0) := by
  apply tendsto_normalized_fullPlaneQuenchedCorrectedFourthJumpMoment
    U hu ω start T a hT hs hscale
  · exact fun n => integrable_correctorFourthJumpEnergy_of_bounded
      (hu n) (hB n) (hbound n) ω start (T n * s)
  · exact tendsto_normalized_fullPlaneQuenchedCorrectorFourthJumpMoment_of_bounded
      U B hu hB hbound ω start T a hT hs hband

/-- Normalized corrected-jump decay for the explicit radial-band family;
this is a direct scale-dependent corollary, not a fixed-corrector assertion. -/
theorem tendsto_normalized_fullPlaneQuenchedCorrectedFourthJumpMoment_radialBandFamily
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (ω : Environment) (start : Lattice) (T a : ℕ → ℝ) {s : ℝ}
    (hT : ∀ n, 0 ≤ T n) (hs : 0 ≤ s)
    (hscale : Tendsto (fun n => T n / a n ^ 4) atTop (𝓝 0))
    (hband : Tendsto (fun n => B n ^ 4 * T n / a n ^ 4) atTop (𝓝 0)) :
    Tendsto (fun n =>
      fullPlaneQuenchedCorrectedFourthJumpMoment (radialBandFamily B U n)
        ω start (T n * s) / a n ^ 4) atTop (𝓝 0) := by
  exact tendsto_normalized_fullPlaneQuenchedCorrectedFourthJumpMoment_of_bounded
    (radialBandFamily B U) B (measurable_radialBandFamily B hu) hB
      (norm_radialBandFamily_le hB U) ω start T a hT hs hscale hband

/-- Uniformly quenched summability of the normalized corrected fourth-jump
moments.  This is the discrete-series criterion used in the `qip` jump step for
an explicitly banded family.  It does not itself perform the later annealing
or phase removal. -/
theorem summable_normalized_fullPlaneQuenchedCorrectedFourthJumpMoment_of_bounded
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (ω : Environment) (start : Lattice) (T a : ℕ → ℝ) {s : ℝ}
    (hT : ∀ n, 0 ≤ T n) (hs : 0 ≤ s)
    (hscale : Summable (fun n => T n / a n ^ 4))
    (hband : Summable (fun n => B n ^ 4 * T n / a n ^ 4)) :
    Summable (fun n =>
      fullPlaneQuenchedCorrectedFourthJumpMoment (U n) ω start (T n * s) /
        a n ^ 4) := by
  have hmajor : Summable (fun n =>
      16 * s * (T n / a n ^ 4) +
        256 * s * (B n ^ 4 * T n / a n ^ 4)) :=
    (hscale.mul_left (16 * s)).add (hband.mul_left (256 * s))
  apply hmajor.of_nonneg_of_le
  · intro n
    exact div_nonneg (integral_nonneg fun q =>
      correctedFourthJumpEnergy_nonneg (U n) ω start q) (by positivity)
  · intro n
    have hcorr := integrable_correctorFourthJumpEnergy_of_bounded
      (hu n) (hB n) (hbound n) ω start (T n * s)
    have hcorrected := fullPlaneQuenchedCorrectedFourthJumpMoment_le
      (hu n) ω start (T n * s) hcorr
    have hcorrband := fullPlaneQuenchedCorrectorFourthJumpMoment_le_of_bounded
      (hu n) (hB n) (hbound n) ω start (T n * s)
    calc
      fullPlaneQuenchedCorrectedFourthJumpMoment (U n) ω start (T n * s) /
          a n ^ 4 ≤
        (8 * (2 * TorusWalk.timeCut (T n * s) +
          32 * B n ^ 4 * TorusWalk.timeCut (T n * s))) / a n ^ 4 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact hcorrected.trans (by nlinarith)
      _ = 16 * s * (T n / a n ^ 4) +
          256 * s * (B n ^ 4 * T n / a n ^ 4) := by
        rw [TorusWalk.timeCut_of_nonneg (mul_nonneg (hT n) hs)]
        ring

end
end SquareIce.FullPlaneWalk
