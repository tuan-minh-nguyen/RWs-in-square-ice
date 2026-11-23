/-
Almost-sure normalized jump control on the canonical square-ice trajectory.

The fixed-time fourth-jump moments in `BoundedCorrectorFourthJump` are first
transported to the common canonical exponential-gap/skeleton product.  Tonelli
then converts summability of their means into almost-sure summability, hence an
almost-sure limit, on that one trajectory space.  This is a jump/Lindeberg
mechanism, not a continuous-time martingale, a tightness proof, or `qip`.

The common-space Borel--Cantelli/Tonelli assembly is independent.  Public
background reviewed for the later (and still absent) functional-CLT layer is
recorded in BACKGROUND.md; no foreign declaration is imported here.
-/
import SquareIce.Probability.BoundedCorrectorFourthJump
import SquareIce.Probability.ActualTiledCorrectorQjump
import SquareIce.Probability.CanonicalRealizedTrajectoryFidelity
import SquareIce.Probability.IndependentClockSkeleton
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open RealizedTrajectory
open RealizedTrajectory.Canonical
open SquareIce.FixedTimePoisson

/-- Nonnegative functions whose integrals are summable tend to zero almost
everywhere.  The proof uses Tonelli on the common measure, rather than trying
to compare almost-everywhere statements on a sequence of different laws. -/
theorem ae_tendsto_of_summable_integral_of_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hf0 : ∀ n x, 0 ≤ f n x)
    (hsum : Summable (fun n => ∫ x, f n x ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
  have hlin : (∑' n, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) < ∞ := by
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hf _)
      (ae_of_all _ fun x => hf0 _ x)]
    exact hsum.tsum_ofReal_lt_top
  rw [← lintegral_tsum (fun n => (hf n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)] at hlin
  have hfin : ∀ᵐ x ∂μ, ∑' n, ENNReal.ofReal (f n x) < ∞ := by
    exact ae_lt_top' (AEMeasurable.tsum fun n =>
      (hf n).aestronglyMeasurable.aemeasurable.ennreal_ofReal) hlin.ne
  filter_upwards [hfin] with x hx
  have hs : Summable (fun n => (ENNReal.ofReal (f n x)).toReal) :=
    ENNReal.summable_toReal hx.ne
  have hs' : Summable (fun n => f n x) := by
    simpa only [ENNReal.toReal_ofReal (hf0 _ x)] using hs
  exact hs'.tendsto_atTop_zero

/-- Evaluation of a realized counting path and the skeleton at one real time. -/
def countSkeletonAt {Ξ : Type*} (N : Ξ → ℝ → ℕ) (t : ℝ)
    (z : Ξ × (ℕ → Choice)) : ℕ × (ℕ → Choice) :=
  (N z.1 t, z.2)

lemma measurable_countSkeletonAt {Ξ : Type*} [MeasurableSpace Ξ]
    (N : Ξ → ℝ → ℕ) (t : ℝ) (hN : Measurable fun ξ => N ξ t) :
    Measurable (countSkeletonAt N t) :=
  (hN.comp measurable_fst).prodMk measurable_snd

/-- The fixed-time law of the realized count and skeleton is exactly the root
independent Poisson/skeleton product.  Unlike a marginal count statement, this
also supplies the common-space map needed to transport integrals. -/
theorem map_quenchedPathMeasure_countSkeletonAt
    {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) (N : Ξ → ℝ → ℕ) (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (hN : Measurable fun ξ => N ξ t)
    (hNlaw : HasLaw (fun ξ => N ξ t) (Po(clockRate t ht)) μ) :
    (quenchedPathMeasure μ ω start).map (countSkeletonAt N t) =
      jointClockSkeletonLaw ω start t ht := by
  let _ : IsProbabilityMeasure μ := hNlaw.isProbabilityMeasure
  let pm := countSkeletonAt N t
  have hmpm : Measurable pm := measurable_countSkeletonAt N t hN
  have hprod : (μ.map (fun ξ => N ξ t)).prod (skeletonLaw ω start) =
      (quenchedPathMeasure μ ω start).map pm := by
    have hpm : pm = Prod.map (fun ξ => N ξ t) id := by
      funext z
      rfl
    rw [hpm]
    simpa only [quenchedPathMeasure, Measure.map_id] using
      Measure.map_prod_map μ (skeletonLaw ω start) hN measurable_id
  rw [← hprod, hNlaw.map_eq]
  rfl

/-- Canonical rate-two specialization of the fixed-time common-space map. -/
theorem map_independentQuenchedLaw_realCountSkeletonAt
    (ω : Environment) (start : Lattice) (t : ℝ) (ht : 0 ≤ t) :
    (independentQuenchedLaw ω start).map (countSkeletonAt realCount t) =
      jointClockSkeletonLaw ω start t ht := by
  exact map_quenchedPathMeasure_countSkeletonAt canonicalGapMeasure realCount
    ω start t ht (measurable_realCount t) (hasLaw_realCount t ht)

/-- Integrability of the corrected fourth-jump energy under a uniform band.
The clock mean and the corrector band are the only bounds used. -/
lemma integrable_correctedFourthJumpEnergy_of_bounded_clock
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (ω : Environment) (start : Lattice) (t : ℝ) :
    Integrable (fun q : ℕ × (ℕ → Choice) => correctedFourthJumpEnergy u ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
        (TorusWalk.timeCut_nonneg t)) := by
  let μ := jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
    (TorusWalk.timeCut_nonneg t)
  have hN : Integrable (fun q : ℕ × (ℕ → Choice) => (q.1 : ℝ)) μ := by
    rw [show μ = jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
      (TorusWalk.timeCut_nonneg t) from rfl, jointClockSkeletonLaw]
    exact (integrable_nat_clock (TorusWalk.timeCut t)
      (TorusWalk.timeCut_nonneg t)).comp_fst (skeletonLaw ω start)
  have hcorr := integrable_correctorFourthJumpEnergy_of_bounded
    hu hB hbound ω start t
  have hdom : Integrable (fun q : ℕ × (ℕ → Choice) =>
      8 * ((q.1 : ℝ) + correctorFourthJumpEnergy u ω start q)) μ :=
    (hN.add hcorr).const_mul 8
  apply hdom.mono' (measurable_correctedFourthJumpEnergy hu ω start).aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_of_nonneg (correctedFourthJumpEnergy_nonneg u ω start q)]
  exact correctedFourthJumpEnergy_le u ω start q

/-- Corrected fourth-jump energy on one common canonical trajectory, with the
spatial normalization taken to the fourth power. -/
def canonicalNormalizedCorrectedFourthJumpEnergy
    (u : Environment → WithLp 2 (ℝ × ℝ)) (ω : Environment) (start : Lattice)
    (t a : ℝ) (z : RateTwoClockSpace × (ℕ → Choice)) : ℝ :=
  correctedFourthJumpEnergy u ω start (countSkeletonAt realCount t z) / a ^ 4

lemma measurable_canonicalNormalizedCorrectedFourthJumpEnergy
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (t a : ℝ) :
    Measurable (canonicalNormalizedCorrectedFourthJumpEnergy u ω start t a) := by
  exact ((measurable_correctedFourthJumpEnergy hu ω start).comp
    (measurable_countSkeletonAt realCount t (measurable_realCount t))).div_const _

/-- The canonical fixed-time integral is literally the previously defined
quenched corrected fourth-jump moment, not a second surrogate expectation. -/
theorem integral_canonicalNormalizedCorrectedFourthJumpEnergy
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (t a : ℝ) (ht : 0 ≤ t) :
    (∫ z, canonicalNormalizedCorrectedFourthJumpEnergy u ω start t a z
      ∂independentQuenchedLaw ω start) =
        fullPlaneQuenchedCorrectedFourthJumpMoment u ω start t / a ^ 4 := by
  let pm := countSkeletonAt realCount t
  have hpm : Measurable pm := measurable_countSkeletonAt realCount t (measurable_realCount t)
  have hraw := measurable_correctedFourthJumpEnergy hu ω start
  unfold canonicalNormalizedCorrectedFourthJumpEnergy
  rw [integral_div]
  change (∫ z, correctedFourthJumpEnergy u ω start (pm z)
    ∂independentQuenchedLaw ω start) / a ^ 4 = _
  rw [← integral_map hpm.aemeasurable hraw.aestronglyMeasurable,
    map_independentQuenchedLaw_realCountSkeletonAt ω start t ht]
  unfold fullPlaneQuenchedCorrectedFourthJumpMoment
  simp only [TorusWalk.timeCut_of_nonneg ht]

lemma integrable_canonicalNormalizedCorrectedFourthJumpEnergy_of_bounded
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (ω : Environment) (start : Lattice) (t a : ℝ) (ht : 0 ≤ t) :
    Integrable (canonicalNormalizedCorrectedFourthJumpEnergy u ω start t a)
      (independentQuenchedLaw ω start) := by
  let pm := countSkeletonAt realCount t
  have hpm : Measurable pm := measurable_countSkeletonAt realCount t (measurable_realCount t)
  have hraw : Integrable (fun z => correctedFourthJumpEnergy u ω start (pm z))
      (independentQuenchedLaw ω start) := by
    apply (integrable_map_measure
      (measurable_correctedFourthJumpEnergy hu ω start).aestronglyMeasurable
      hpm.aemeasurable).1
    rw [map_independentQuenchedLaw_realCountSkeletonAt ω start t ht]
    simpa only [TorusWalk.timeCut_of_nonneg ht] using
      integrable_correctedFourthJumpEnergy_of_bounded_clock hu hB hbound ω start t
  exact hraw.div_const _

/-- **Quenched almost-sure jump-energy condition.**  The scalar summability
criteria are the same as in `BoundedCorrectorFourthJump`, but the conclusion
now holds along the single canonical exponential-gap/skeleton trajectory. -/
theorem ae_tendsto_canonicalNormalizedCorrectedFourthJumpEnergy_of_bounded
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (ω : Environment) (start : Lattice) (T a : ℕ → ℝ) {s : ℝ}
    (hT : ∀ n, 0 ≤ T n) (hs : 0 ≤ s)
    (hscale : Summable (fun n => T n / a n ^ 4))
    (hband : Summable (fun n => B n ^ 4 * T n / a n ^ 4)) :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      Tendsto (fun n => canonicalNormalizedCorrectedFourthJumpEnergy
        (U n) ω start (T n * s) (a n) z) atTop (𝓝 0) := by
  apply ae_tendsto_of_summable_integral_of_nonneg
  · intro n
    exact integrable_canonicalNormalizedCorrectedFourthJumpEnergy_of_bounded
      (hu n) (hB n) (hbound n) ω start (T n * s) (a n) (mul_nonneg (hT n) hs)
  · intro n z
    exact div_nonneg (correctedFourthJumpEnergy_nonneg (U n) ω start _) (by positivity)
  · apply (summable_normalized_fullPlaneQuenchedCorrectedFourthJumpMoment_of_bounded
      U B hu hB hbound ω start T a hT hs hscale hband).congr
    intro n
    exact (integral_canonicalNormalizedCorrectedFourthJumpEnergy
      (hu n) ω start (T n * s) (a n) (mul_nonneg (hT n) hs)).symm

/-- **Uniform exclusion of a large corrected jump before the time horizon.**
For every fixed threshold, the quantifier over jump indices is inside the
eventual-in-scale statement and uses the exact random terminal count.  This is
the fourth-jump consequence needed at the `J₁` interface; it is not itself a
modulus-of-continuity or tightness theorem. -/
theorem ae_eventually_normalized_correctedSkeletonJump_lt_of_bounded
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (ω : Environment) (start : Lattice) (T a : ℕ → ℝ) {s : ℝ}
    (hT : ∀ n, 0 ≤ T n) (hs : 0 ≤ s) (ha : ∀ n, 0 < a n)
    (hscale : Summable (fun n => T n / a n ^ 4))
    (hband : Summable (fun n => B n ^ 4 * T n / a n ^ 4)) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ k ∈ Finset.range (realCount z.1 (T n * s)),
        ‖correctedSkeletonJump (U n) ω start z.2 k‖ / a n < ε := by
  filter_upwards [ae_tendsto_canonicalNormalizedCorrectedFourthJumpEnergy_of_bounded
    U B hu hB hbound ω start T a hT hs hscale hband] with z hz
  intro ε hε
  have hev : ∀ᶠ n in atTop, canonicalNormalizedCorrectedFourthJumpEnergy
      (U n) ω start (T n * s) (a n) z < ε ^ 4 :=
    (tendsto_order.1 hz).2 (ε ^ 4) (pow_pos hε 4)
  filter_upwards [hev] with n hn
  change correctedFourthJumpEnergy (U n) ω start
    (countSkeletonAt realCount (T n * s) z) / a n ^ 4 < ε ^ 4 at hn
  intro k hk
  have hsingle : ‖correctedSkeletonJump (U n) ω start z.2 k‖ ^ 4 ≤
      correctedFourthJumpEnergy (U n) ω start
        (countSkeletonAt realCount (T n * s) z) := by
    unfold correctedFourthJumpEnergy
    simp only [countSkeletonAt]
    exact Finset.single_le_sum
      (f := fun j => ‖correctedSkeletonJump (U n) ω start z.2 j‖ ^ 4)
      (fun j _ => pow_nonneg (norm_nonneg _) 4) hk
  have hfour : ‖correctedSkeletonJump (U n) ω start z.2 k‖ ^ 4 / a n ^ 4 < ε ^ 4 :=
    (div_le_div_of_nonneg_right hsingle (pow_nonneg (ha n).le 4)).trans_lt hn
  by_contra hnot
  have hge : ε ≤ ‖correctedSkeletonJump (U n) ω start z.2 k‖ / a n :=
    le_of_not_gt hnot
  have hpow : ε ^ 4 ≤
      (‖correctedSkeletonJump (U n) ω start z.2 k‖ / a n) ^ 4 :=
    pow_le_pow_left₀ hε.le hge 4
  rw [div_pow] at hpow
  exact (not_lt_of_ge hpow) hfour

/-- Dyadic large-jump exclusion at the paper normalization
`a_n = qpaperNormalization (2^n) (s n)`.  The two remaining series hypotheses
are written after simplifying this normalization, so they can be discharged by
the project’s separate scale and bounded-band estimates. -/
theorem ae_eventually_normalized_correctedSkeletonJump_qpaper_dyadic_of_bounded
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (ω : Environment) (start : Lattice) (s : ℕ → ℝ) {m : ℝ}
    (hm : 0 ≤ m) (hs : ∀ n, 0 < s n)
    (hscale : Summable (fun n => 1 / ((2 : ℝ) ^ n * s n ^ 2)))
    (hband : Summable (fun n => B n ^ 4 / ((2 : ℝ) ^ n * s n ^ 2))) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ k ∈ Finset.range (realCount z.1 ((2 : ℝ) ^ n * m)),
        ‖correctedSkeletonJump (U n) ω start z.2 k‖ /
          qpaperNormalization ((2 : ℝ) ^ n) (s n) < ε := by
  have hT : ∀ n, 0 ≤ (2 : ℝ) ^ n :=
    fun n => (pow_pos (by norm_num : (0 : ℝ) < 2) n).le
  have ha : ∀ n, 0 < qpaperNormalization ((2 : ℝ) ^ n) (s n) := by
    intro n
    exact Real.sqrt_pos.2 (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) n) (hs n))
  have hscale' : Summable (fun n =>
      (2 : ℝ) ^ n / qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4) := by
    apply hscale.congr
    intro n
    rw [qpaperNormalization_pow_four (hT n) (hs n).le]
    field_simp [ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) n), ne_of_gt (hs n)]
  have hband' : Summable (fun n =>
      B n ^ 4 * (2 : ℝ) ^ n / qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4) := by
    apply hband.congr
    intro n
    rw [qpaperNormalization_pow_four (hT n) (hs n).le]
    field_simp [ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) n), ne_of_gt (hs n)]
  exact ae_eventually_normalized_correctedSkeletonJump_lt_of_bounded
    U B hu hB hbound ω start (fun n => (2 : ℝ) ^ n)
    (fun n => qpaperNormalization ((2 : ℝ) ^ n) (s n)) hT hm ha hscale' hband'

end
end SquareIce.FullPlaneWalk
