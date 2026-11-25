import SquareIce.Probability.QuenchedJ1AnnealedEndpointMoments
import SquareIce.Probability.AEIncrementClockBridge

/-!
# Raw fourth-moment control for the annealed terminal walker

The exact rate-two Poisson fourth moment and the nearest-neighbour path bound
control the square of every literal annealed terminal coordinate product.
The calculation retains the realized clock, including its regular fallback,
and the zero-acceleration branch of `scaledSquareIcePath`.

This is a raw count estimate, not a proof that the paper's normalization is
uniformly bounded and not a uniform-integrability theorem.  The final client
makes the remaining uniform scale condition explicit.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk.ClockBridge

noncomputable section

private lemma summable_nat_cube_mul_rateTwoPoissonWeight (t : ℝ) :
    Summable fun n : ℕ => (n : ℝ) ^ 3 * rateTwoPoissonWeight t n := by
  refine (summable_nat_add_iff 1).1 ?_
  refine (((summable_nat_sq_mul_rateTwoPoissonWeight t).add
    (((summable_nat_mul_rateTwoPoissonWeight t).mul_left 2).add
      (summable_rateTwoPoissonWeight t))).mul_left (2 * t)).congr fun n => ?_
  have h := rateTwoPoissonWeight_succ_mul t n
  have heq : ((n + 1 : ℕ) : ℝ) ^ 3 * rateTwoPoissonWeight t (n + 1) =
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) * rateTwoPoissonWeight t (n + 1)) := by
    push_cast
    ring
  rw [heq, h]
  ring

private lemma tsum_nat_cube_mul_rateTwoPoissonWeight (t : ℝ) :
    ∑' n : ℕ, (n : ℝ) ^ 3 * rateTwoPoissonWeight t n =
      (2 * t) ^ 3 + 3 * (2 * t) ^ 2 + 2 * t := by
  rw [(summable_nat_cube_mul_rateTwoPoissonWeight t).tsum_eq_zero_add]
  have hzero : ((0 : ℕ) : ℝ) ^ 3 * rateTwoPoissonWeight t 0 = 0 := by simp
  rw [hzero, zero_add]
  have hterm : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 3 * rateTwoPoissonWeight t (n + 1) =
      2 * t * ((n : ℝ) ^ 2 * rateTwoPoissonWeight t n) +
        (2 * (2 * t) * ((n : ℝ) * rateTwoPoissonWeight t n) +
          2 * t * rateTwoPoissonWeight t n) := by
    intro n
    have h := rateTwoPoissonWeight_succ_mul t n
    have heq : ((n + 1 : ℕ) : ℝ) ^ 3 * rateTwoPoissonWeight t (n + 1) =
        ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) * rateTwoPoissonWeight t (n + 1)) := by
      push_cast
      ring
    rw [heq, h]
    ring
  rw [tsum_congr hterm, Summable.tsum_add
    ((summable_nat_sq_mul_rateTwoPoissonWeight t).mul_left (2 * t))
    (((summable_nat_mul_rateTwoPoissonWeight t).mul_left (2 * (2 * t))).add
      ((summable_rateTwoPoissonWeight t).mul_left (2 * t))),
    Summable.tsum_add
      ((summable_nat_mul_rateTwoPoissonWeight t).mul_left (2 * (2 * t)))
      ((summable_rateTwoPoissonWeight t).mul_left (2 * t)),
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_nat_sq_mul_rateTwoPoissonWeight, tsum_nat_mul_rateTwoPoissonWeight,
    tsum_rateTwoPoissonWeight]
  ring

private lemma summable_nat_fourth_mul_rateTwoPoissonWeight (t : ℝ) :
    Summable fun n : ℕ => (n : ℝ) ^ 4 * rateTwoPoissonWeight t n := by
  refine (summable_nat_add_iff 1).1 ?_
  refine (((summable_nat_cube_mul_rateTwoPoissonWeight t).add
    (((summable_nat_sq_mul_rateTwoPoissonWeight t).mul_left 3).add
      (((summable_nat_mul_rateTwoPoissonWeight t).mul_left 3).add
        (summable_rateTwoPoissonWeight t)))).mul_left (2 * t)).congr fun n => ?_
  have h := rateTwoPoissonWeight_succ_mul t n
  have heq : ((n + 1 : ℕ) : ℝ) ^ 4 * rateTwoPoissonWeight t (n + 1) =
      ((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) * rateTwoPoissonWeight t (n + 1)) := by
    push_cast
    ring
  rw [heq, h]
  ring

/-- Exact fourth moment of the rate-two Poisson clock. -/
theorem tsum_nat_fourth_mul_rateTwoPoissonWeight (t : ℝ) :
    ∑' n : ℕ, (n : ℝ) ^ 4 * rateTwoPoissonWeight t n =
      (2 * t) ^ 4 + 6 * (2 * t) ^ 3 + 7 * (2 * t) ^ 2 + 2 * t := by
  rw [(summable_nat_fourth_mul_rateTwoPoissonWeight t).tsum_eq_zero_add]
  have hzero : ((0 : ℕ) : ℝ) ^ 4 * rateTwoPoissonWeight t 0 = 0 := by simp
  rw [hzero, zero_add]
  have hterm : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 4 * rateTwoPoissonWeight t (n + 1) =
      2 * t * ((n : ℝ) ^ 3 * rateTwoPoissonWeight t n) +
        (3 * (2 * t) * ((n : ℝ) ^ 2 * rateTwoPoissonWeight t n) +
          (3 * (2 * t) * ((n : ℝ) * rateTwoPoissonWeight t n) +
            2 * t * rateTwoPoissonWeight t n)) := by
    intro n
    have h := rateTwoPoissonWeight_succ_mul t n
    have heq : ((n + 1 : ℕ) : ℝ) ^ 4 * rateTwoPoissonWeight t (n + 1) =
        ((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) * rateTwoPoissonWeight t (n + 1)) := by
      push_cast
      ring
    rw [heq, h]
    ring
  rw [tsum_congr hterm, Summable.tsum_add
    ((summable_nat_cube_mul_rateTwoPoissonWeight t).mul_left (2 * t))
    (((summable_nat_sq_mul_rateTwoPoissonWeight t).mul_left (3 * (2 * t))).add
      (((summable_nat_mul_rateTwoPoissonWeight t).mul_left (3 * (2 * t))).add
        ((summable_rateTwoPoissonWeight t).mul_left (2 * t)))),
    Summable.tsum_add
      ((summable_nat_sq_mul_rateTwoPoissonWeight t).mul_left (3 * (2 * t)))
      (((summable_nat_mul_rateTwoPoissonWeight t).mul_left (3 * (2 * t))).add
        ((summable_rateTwoPoissonWeight t).mul_left (2 * t))),
    Summable.tsum_add
      ((summable_nat_mul_rateTwoPoissonWeight t).mul_left (3 * (2 * t)))
      ((summable_rateTwoPoissonWeight t).mul_left (2 * t)),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_nat_cube_mul_rateTwoPoissonWeight, tsum_nat_sq_mul_rateTwoPoissonWeight,
    tsum_nat_mul_rateTwoPoissonWeight, tsum_rateTwoPoissonWeight]
  ring

/-- The fourth power is integrable under the root's real-time Poisson law. -/
theorem integrable_nat_fourth_clock (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun k : ℕ => (k : ℝ) ^ 4) Po(clockRate t ht) := by
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  apply (summable_nat_fourth_mul_rateTwoPoissonWeight t).congr
  intro k
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ) ^ 4)]
  simp only [rateTwoPoissonWeight, coe_clockRate]
  ring

/-- Integral form of the exact rate-two fourth moment. -/
theorem integral_nat_fourth_clock (t : ℝ) (ht : 0 ≤ t) :
    (∫ k : ℕ, (k : ℝ) ^ 4 ∂Po(clockRate t ht)) =
      (2 * t) ^ 4 + 6 * (2 * t) ^ 3 + 7 * (2 * t) ^ 2 + 2 * t := by
  rw [ProbabilityTheory.integral_poissonMeasure' (integrable_nat_fourth_clock t ht)]
  calc
    (∑' k : ℕ, (Real.exp (-(clockRate t ht : ℝ)) * (clockRate t ht : ℝ) ^ k /
        (k.factorial : ℝ)) • (k : ℝ) ^ 4) =
        ∑' k : ℕ, (k : ℝ) ^ 4 * rateTwoPoissonWeight t k := by
      apply tsum_congr
      intro k
      simp only [coe_clockRate, smul_eq_mul, rateTwoPoissonWeight]
      ring
    _ = _ := tsum_nat_fourth_mul_rateTwoPoissonWeight t

end
end SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk.ClockBridge

noncomputable section

private lemma realizedCount_law_clockRate (t : ℝ≥0) :
    rateTwoGapLaw.map (fun g => realizedCount g t) =
      Po(clockRate (t : ℝ) t.2) := by
  rw [(hasLaw_realizedCount t).map_eq]
  congr 1

/-- The realized counting trajectory has the same exact fourth moment, with
its regular fallback included in the definition. -/
theorem integrable_realizedCount_fourth (t : ℝ≥0) :
    Integrable (fun g => (realizedCount g t : ℝ) ^ 4) rateTwoGapLaw := by
  have hs : AEStronglyMeasurable (fun n : ℕ => (n : ℝ) ^ 4)
      (rateTwoGapLaw.map (fun g => realizedCount g t)) := by
    rw [realizedCount_law_clockRate]
    exact (measurable_of_countable _).aestronglyMeasurable
  apply (integrable_map_measure hs (hasLaw_realizedCount t).aemeasurable).1
  rw [realizedCount_law_clockRate]
  exact integrable_nat_fourth_clock (t : ℝ) t.2

/-- Exact fourth moment of the literal realized count on the exponential-gap
sample space. -/
theorem integral_realizedCount_fourth (t : ℝ≥0) :
    (∫ g, (realizedCount g t : ℝ) ^ 4 ∂rateTwoGapLaw) =
      (2 * (t : ℝ)) ^ 4 + 6 * (2 * (t : ℝ)) ^ 3 +
        7 * (2 * (t : ℝ)) ^ 2 + 2 * (t : ℝ) := by
  calc
    (∫ g, (realizedCount g t : ℝ) ^ 4 ∂rateTwoGapLaw) =
        ∫ n : ℕ, (n : ℝ) ^ 4 ∂rateTwoGapLaw.map (fun g => realizedCount g t) :=
      (integral_map (f := fun n : ℕ => (n : ℝ) ^ 4)
        (hasLaw_realizedCount t).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable).symm
    _ = ∫ n : ℕ, (n : ℝ) ^ 4 ∂Po(clockRate (t : ℝ) t.2) := by
      rw [realizedCount_law_clockRate]
    _ = _ := integral_nat_fourth_clock (t : ℝ) t.2

private lemma planarCoordinate_annealedTerminal_end
    (sbar : ℝ → ℝ) {U T : ℝ≥0} (hT : T ≠ 0) (i : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) :
    planarCoordinate i (scaledSquareIceEvaluation U T (startEndTime U)
      (paperSpatialScale sbar T) 0 (dropAnnealedEnvironment z) true) =
      (paperSpatialScale sbar T)⁻¹ *
        (Environment.Torus.displacementCoordinate i
          (displacement 0 z.2.2 (realizedCount z.1 (T * U))) : ℝ) := by
  have hs : 0 ≤ (T : ℝ) * (U : ℝ) := mul_nonneg T.2 U.2
  have hreal : Real.toNNReal ((T : ℝ) * (U : ℝ)) = T * U := by
    apply Subtype.ext
    exact Real.coe_toNNReal _ hs
  simp only [scaledSquareIceEvaluation_apply, startEndTime_true]
  rw [scaledSquareIcePath_end_of_ne_zero hT]
  change planarCoordinate i ((paperSpatialScale sbar T)⁻¹ •
    SquareIce.euclideanEmbed (quenchedContinuousPath 0
      (dropAnnealedEnvironment z) ((T : ℝ) * (U : ℝ)))) = _
  rw [quenchedContinuousPath_eq_walkState_realizedCount_of_nonneg 0
    (dropAnnealedEnvironment z) hs, hreal]
  fin_cases i <;>
    simp [planarCoordinate, SquareIce.euclideanEmbed, displacement,
      Environment.Torus.displacementCoordinate, dropAnnealedEnvironment]

/-- Pointwise raw-count domination of the squared terminal coordinate product.
No good-clock hypothesis is needed: the realized fallback and the explicit
zero-acceleration path are retained. -/
theorem annealedTerminalCross_norm_sq_le
    (sbar : ℝ → ℝ) (U T : ℝ≥0) (i j : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) :
    ‖annealedTerminalCross sbar U T i j z‖ ^ 2 ≤
      (paperSpatialScale sbar T)⁻¹ ^ 4 * (realizedCount z.1 (T * U) : ℝ) ^ 4 := by
  by_cases hT : T = 0
  · subst T
    have hi : planarCoordinate i (0 : WithLp 2 (ℝ × ℝ)) = 0 := by
      fin_cases i <;> rfl
    have hj : planarCoordinate j (0 : WithLp 2 (ℝ × ℝ)) = 0 := by
      fin_cases j <;> rfl
    simp [annealedTerminalCross, scaledSquareIcePath_apply_zero, hi, hj]
  · rw [annealedTerminalCross, planarCoordinate_annealedTerminal_end sbar hT i z,
      planarCoordinate_annealedTerminal_end sbar hT j z]
    let x := displacement 0 z.2.2 (realizedCount z.1 (T * U))
    let a := paperSpatialScale sbar T
    have ha : |a⁻¹| ^ 4 = (a⁻¹) ^ 4 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    have hentry := abs_displacementSecondMomentEntry_le_sqNorm i j x
    have hpath := sqNorm_path_le (isUnitStepPath_displacement 0 z.2.2)
      (realizedCount z.1 (T * U))
    have hentry_sq : |displacementSecondMomentEntry i j x| ^ 2 ≤
        (sqNorm x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hentry 2
    have hpath_sq : (sqNorm x) ^ 2 ≤
        ((realizedCount z.1 (T * U) : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sqNorm_nonneg _) hpath 2
    calc
      ‖a⁻¹ * (Environment.Torus.displacementCoordinate i x : ℝ) *
          (a⁻¹ * (Environment.Torus.displacementCoordinate j x : ℝ))‖ ^ 2 =
          |a⁻¹| ^ 4 * |displacementSecondMomentEntry i j x| ^ 2 := by
        unfold displacementSecondMomentEntry
        simp only [Real.norm_eq_abs, abs_mul]
        ring
      _ = (a⁻¹) ^ 4 * |displacementSecondMomentEntry i j x| ^ 2 := by
        rw [ha]
      _ ≤ (a⁻¹) ^ 4 * (sqNorm x) ^ 2 :=
        mul_le_mul_of_nonneg_left hentry_sq (by positivity)
      _ ≤ (a⁻¹) ^ 4 * ((realizedCount z.1 (T * U) : ℝ) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hpath_sq (by positivity)
      _ = (a⁻¹) ^ 4 * (realizedCount z.1 (T * U) : ℝ) ^ 4 := by ring

end
end SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk.ClockBridge

noncomputable section

private lemma continuous_planarCoordinate_fourth (i : Axis) :
    Continuous (planarCoordinate i) := by
  change Continuous (fun x : WithLp 2 (ℝ × ℝ) => if i = 0 then x.fst else x.snd)
  by_cases hi : i = 0
  · simp only [hi, if_true]
    exact WithLp.continuous_fst _ _ _
  · simp only [hi, if_false]
    exact WithLp.continuous_snd _ _ _

private lemma stronglyMeasurable_annealedTerminalCross_fourth
    (sbar : ℝ → ℝ) (U T : ℝ≥0) (i j : Axis) :
    StronglyMeasurable (annealedTerminalCross sbar U T i j) := by
  have hv : Measurable (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
      scaledSquareIceEvaluation U T (startEndTime U) (paperSpatialScale sbar T) 0
        (dropAnnealedEnvironment z)) :=
    (measurable_scaledSquareIceEvaluation U T (startEndTime U)
      (paperSpatialScale sbar T) 0).comp measurable_dropAnnealedEnvironment
  exact (((continuous_planarCoordinate_fourth i).stronglyMeasurable.comp_measurable
    ((measurable_pi_apply true).comp hv)).mul
    ((continuous_planarCoordinate_fourth j).stronglyMeasurable.comp_measurable
      ((measurable_pi_apply true).comp hv)))

private lemma integrable_annealedRealizedCount_fourth
    (D : StationaryModel) (t : ℝ≥0) :
    Integrable (fun z : RateTwoClockSpace × (Environment × (ℕ → Choice)) =>
      (realizedCount z.1 t : ℝ) ^ 4) (independentAnnealedLaw D 0) := by
  exact (integrable_realizedCount_fourth t).comp_fst (annealedSkeletonLaw D 0)

/-- Every literal annealed terminal cross product has an integrable square,
with the explicit raw-count dominator. -/
theorem integrable_annealedTerminalCross_norm_sq
    (D : StationaryModel) (sbar : ℝ → ℝ) (U T : ℝ≥0) (i j : Axis) :
    Integrable (fun z => ‖annealedTerminalCross sbar U T i j z‖ ^ 2)
      (independentAnnealedLaw D 0) := by
  have hdom := (integrable_annealedRealizedCount_fourth D (T * U)).const_mul
    ((paperSpatialScale sbar T)⁻¹ ^ 4)
  apply hdom.mono'
    ((stronglyMeasurable_annealedTerminalCross_fourth sbar U T i j).norm.measurable.pow_const 2
      |>.aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact annealedTerminalCross_norm_sq_le sbar U T i j z

/-- The annealed terminal product-square moment is bounded by the exact
rate-two fourth-moment polynomial and the fourth inverse spatial scale. -/
theorem integral_annealedTerminalCross_norm_sq_le
    (D : StationaryModel) (sbar : ℝ → ℝ) (U T : ℝ≥0) (i j : Axis) :
    (∫ z, ‖annealedTerminalCross sbar U T i j z‖ ^ 2
      ∂independentAnnealedLaw D 0) ≤
      (paperSpatialScale sbar T)⁻¹ ^ 4 *
        ((2 * ((T * U : ℝ≥0) : ℝ)) ^ 4 + 6 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 3 +
          7 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 2 + 2 * ((T * U : ℝ≥0) : ℝ)) := by
  have hclock := integrable_annealedRealizedCount_fourth D (T * U)
  have hdom := hclock.const_mul ((paperSpatialScale sbar T)⁻¹ ^ 4)
  calc
    (∫ z, ‖annealedTerminalCross sbar U T i j z‖ ^ 2
        ∂independentAnnealedLaw D 0) ≤
        ∫ z, (paperSpatialScale sbar T)⁻¹ ^ 4 * (realizedCount z.1 (T * U) : ℝ) ^ 4
          ∂independentAnnealedLaw D 0 :=
      integral_mono (integrable_annealedTerminalCross_norm_sq D sbar U T i j) hdom
        (fun z => annealedTerminalCross_norm_sq_le sbar U T i j z)
    _ = (paperSpatialScale sbar T)⁻¹ ^ 4 *
        ∫ z, (realizedCount z.1 (T * U) : ℝ) ^ 4 ∂independentAnnealedLaw D 0 := by
      rw [integral_const_mul]
    _ = (paperSpatialScale sbar T)⁻¹ ^ 4 *
        ∫ g, (realizedCount g (T * U) : ℝ) ^ 4 ∂rateTwoGapLaw := by
      rw [independentAnnealedLaw, integral_prod _ hclock]
      simp
    _ = _ := by rw [integral_realizedCount_fourth]

/-- At a positive acceleration parameter and nonnegative cutoff quantity, the
same bound is displayed with the denominator `(T * sbar (sqrt T))²`, which is
exactly `paperSpatialScale sbar T ^ 4`. -/
theorem integral_annealedTerminalCross_norm_sq_paper_le
    (D : StationaryModel) (sbar : ℝ → ℝ) {U T : ℝ≥0}
    (hT : 0 < T) (hs : 0 ≤ sbar (Real.sqrt (T : ℝ))) (i j : Axis) :
    (∫ z, ‖annealedTerminalCross sbar U T i j z‖ ^ 2
      ∂independentAnnealedLaw D 0) ≤
      ((2 * ((T * U : ℝ≥0) : ℝ)) ^ 4 + 6 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 3 +
        7 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 2 + 2 * ((T * U : ℝ≥0) : ℝ)) /
        (((T : ℝ) * sbar (Real.sqrt (T : ℝ))) ^ 2) := by
  have hnorm : (paperSpatialScale sbar T) ^ 4 =
      (((T : ℝ) * sbar (Real.sqrt (T : ℝ))) ^ 2) := by
    exact qpaperNormalization_pow_four hT.le hs
  rw [← hnorm]
  calc
    (∫ z, ‖annealedTerminalCross sbar U T i j z‖ ^ 2
        ∂independentAnnealedLaw D 0) ≤
        (paperSpatialScale sbar T)⁻¹ ^ 4 *
          ((2 * ((T * U : ℝ≥0) : ℝ)) ^ 4 + 6 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 3 +
            7 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 2 + 2 * ((T * U : ℝ≥0) : ℝ)) :=
      integral_annealedTerminalCross_norm_sq_le D sbar U T i j
    _ = _ := by
      simp only [div_eq_mul_inv, ← inv_pow]
      ring

/-- If the explicitly computed raw-count/paper-scale bound is uniform, then it
supplies exactly the product-square hypothesis of the Wave 78 covariance
client.  No assertion is made that arbitrary `sbar` satisfies this bound. -/
theorem tendsto_integral_annealedTerminalCross_of_uniform_count_bound
    (D : StationaryModel) (sbar : ℝ → ℝ) (M : StandardPlanarBrownianModel)
    (hquenched : ∀ᵐ ω ∂D.π, QuenchedLocalJ1Convergence D sbar M ω 0)
    (U : ℝ≥0) (i j : Axis) {S : ℝ} (hS : 0 ≤ S)
    (hbound : ∀ T : ℝ≥0, (paperSpatialScale sbar T)⁻¹ ^ 4 *
      ((2 * ((T * U : ℝ≥0) : ℝ)) ^ 4 + 6 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 3 +
        7 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 2 + 2 * ((T * U : ℝ≥0) : ℝ)) ≤ S) :
    Tendsto (fun T => ∫ z, annealedTerminalCross sbar U T i j z
      ∂independentAnnealedLaw D 0) atTop
      (𝓝 (if i = j then (U : ℝ) else 0)) := by
  apply tendsto_integral_annealedTerminalCross_of_integral_norm_sq_le
    D sbar M hquenched U i j hS
  · exact fun T => integrable_annealedTerminalCross_norm_sq D sbar U T i j
  · exact fun T => (integral_annealedTerminalCross_norm_sq_le D sbar U T i j).trans
      (hbound T)

end
end SquareIce.FullPlaneWalk.QuenchedJ1
