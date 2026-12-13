import SquareIce.Probability.Corrector.NormalizedMaximalSquaredJump
import SquareIce.Probability.JumpMoments.ChangingFieldStatistics
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Quenched transfer of changing-field fourth-jump statistics

The annealed fourth-jump errors in the changing-field `qjump` package are
integrals over the stationary environment.  Tonelli therefore upgrades their
summability to summability of the literal quenched errors on one
full-probability environment event.  On that event, the canonical
Cauchy--Schwarz maximal-jump estimate controls the *expected* normalized
largest squared corrected jump.

The changing corrector, rectangle, mass, cell data and physical scale all vary
with the dyadic index.  No fixed-field conclusion is substituted for this
family.  The result is a fourth-jump/maximal-jump mechanism, not tightness,
corrector removal, a bracket theorem, or a proof of `qip`/`thm:main`.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.QuenchedChangingField

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open RealizedTrajectory
open RealizedTrajectory.Canonical
open SquareIce.FixedTimePoisson
open CorrectedMaximalSquaredJump

/-- Nonnegativity of the actual quenched corrected fourth-jump moment. -/
lemma fullPlaneQuenchedCorrectedFourthJumpMoment_nonneg
    (u : Environment → WithLp 2 (ℝ × ℝ)) (ω : Environment)
    (start : Lattice) (t : ℝ) :
    0 ≤ fullPlaneQuenchedCorrectedFourthJumpMoment u ω start t := by
  exact integral_nonneg fun q => correctedFourthJumpEnergy_nonneg u ω start q

/-- A uniform corrector band gives a pointwise quenched fourth-moment bound
with the exact rate-two clock constants. -/
theorem fullPlaneQuenchedCorrectedFourthJumpMoment_le_of_bounded
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (ω : Environment) (start : Lattice) (t : ℝ) :
    fullPlaneQuenchedCorrectedFourthJumpMoment u ω start t ≤
      16 * TorusWalk.timeCut t + 256 * B ^ 4 * TorusWalk.timeCut t := by
  have hInt := integrable_correctorFourthJumpEnergy_of_bounded
    hu hB hbound ω start t
  have hcorrected := fullPlaneQuenchedCorrectedFourthJumpMoment_le
    hu ω start t hInt
  have hcorrector := fullPlaneQuenchedCorrectorFourthJumpMoment_le_of_bounded
    hu hB hbound ω start t
  calc
    fullPlaneQuenchedCorrectedFourthJumpMoment u ω start t ≤
        8 * (2 * TorusWalk.timeCut t +
          fullPlaneQuenchedCorrectorFourthJumpMoment u ω start t) := hcorrected
    _ ≤ 16 * TorusWalk.timeCut t + 256 * B ^ 4 * TorusWalk.timeCut t := by
      nlinarith

/-- Environment measurability of the genuine quenched corrected fourth
moment.  The fixed-clock representation is the one proved for the original
clock/skeleton law, not a surrogate observable. -/
lemma measurable_fullPlaneQuenchedCorrectedFourthJumpMoment
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    (start : Lattice) (t : ℝ) :
    Measurable (fun ω => fullPlaneQuenchedCorrectedFourthJumpMoment u ω start t) := by
  let μ := Po(clockRate (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t))
  have hE := measurable_clockIntegrand_correctedFourthJump hu start
  rw [show (fun ω => fullPlaneQuenchedCorrectedFourthJumpMoment u ω start t) =
      (fun ω => ∫ N, quenchedSkeletonCorrectedFourthJumpMoment u ω start N ∂μ) from by
    funext ω
    exact fullPlaneQuenchedCorrectedFourthJumpMoment_eq_fixedClockIntegral
      hu hB hbound ω start t]
  exact hE.stronglyMeasurable.integral_prod_right'.measurable

/-- A uniform corrector band also supplies the environment integrability
needed for annealing and Tonelli. -/
lemma integrable_fullPlaneQuenchedCorrectedFourthJumpMoment
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ ω, ‖u ω‖ ≤ B) (start : Lattice) (t : ℝ) :
    Integrable (fun ω => fullPlaneQuenchedCorrectedFourthJumpMoment u ω start t) D.π := by
  apply Integrable.of_bound
    (measurable_fullPlaneQuenchedCorrectedFourthJumpMoment hu hB hbound start t).aestronglyMeasurable
    (16 * TorusWalk.timeCut t + 256 * B ^ 4 * TorusWalk.timeCut t)
  filter_upwards with ω
  rw [Real.norm_of_nonneg (fullPlaneQuenchedCorrectedFourthJumpMoment_nonneg u ω start t)]
  exact fullPlaneQuenchedCorrectedFourthJumpMoment_le_of_bounded hu hB hbound ω start t

/-- Tonelli's stronger conclusion behind the standard
summable-integral/tends-to-zero argument: the functions themselves are
summable on one common almost-everywhere event. -/
theorem ae_summable_of_summable_integral_of_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hf0 : ∀ n x, 0 ≤ f n x)
    (hsum : Summable (fun n => ∫ x, f n x ∂μ)) :
    ∀ᵐ x ∂μ, Summable (fun n => f n x) := by
  have hlin : (∑' n, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) < ∞ := by
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hf _)
      (ae_of_all _ fun x => hf0 _ x)]
    exact hsum.tsum_ofReal_lt_top
  rw [← lintegral_tsum (fun n =>
    (hf n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)] at hlin
  have hfin : ∀ᵐ x ∂μ, ∑' n, ENNReal.ofReal (f n x) < ∞ := by
    exact ae_lt_top' (AEMeasurable.tsum fun n =>
      (hf n).aestronglyMeasurable.aemeasurable.ennreal_ofReal) hlin.ne
  filter_upwards [hfin] with x hx
  have hs : Summable (fun n => (ENNReal.ofReal (f n x)).toReal) :=
    ENNReal.summable_toReal hx.ne
  simpa only [ENNReal.toReal_ofReal (hf0 _ x)] using hs

/-- **Annealed-to-quenched fourth-jump transfer.**  Summability of the
literal annealed normalized moments yields summability of the literal
quenched normalized moments for almost every environment.  A separate band
is allowed at every index. -/
theorem ae_summable_normalized_fullPlaneQuenchedCorrectedFourthJumpMoment
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ))
    (B : ℕ → ℝ) (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n) (start : Lattice) (t a : ℕ → ℝ)
    (hsum : Summable (fun n =>
      fullPlaneAnnealedCorrectedFourthJumpMoment D (U n) start (t n) / a n ^ 4)) :
    ∀ᵐ ω ∂D.π, Summable (fun n =>
      fullPlaneQuenchedCorrectedFourthJumpMoment (U n) ω start (t n) / a n ^ 4) := by
  apply ae_summable_of_summable_integral_of_nonneg
  · intro n
    exact (integrable_fullPlaneQuenchedCorrectedFourthJumpMoment
      D (hu n) (hB n) (hbound n) start (t n)).div_const _
  · intro n ω
    exact div_nonneg (fullPlaneQuenchedCorrectedFourthJumpMoment_nonneg
      (U n) ω start (t n)) (by positivity)
  · apply hsum.congr
    intro n
    unfold fullPlaneAnnealedCorrectedFourthJumpMoment
    rw [integral_div]

/-- On the common Tonelli event, the expected normalized maximal squared
corrected jump tends to zero.  This is an expectation on each fixed
environment's own canonical quenched law, not an annealed path expectation. -/
theorem ae_tendsto_integral_canonicalNormalizedMaxSquaredJump_of_annealed
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ))
    (B : ℕ → ℝ) (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n) (start : Lattice) (t a : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ t n)
    (hsum : Summable (fun n =>
      fullPlaneAnnealedCorrectedFourthJumpMoment D (U n) start (t n) / a n ^ 4)) :
    ∀ᵐ ω ∂D.π, Tendsto (fun n => ∫ z, canonicalNormalizedMaxSquaredJump
      (U n) ω start (t n) (a n) z ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
  filter_upwards [ae_summable_normalized_fullPlaneQuenchedCorrectedFourthJumpMoment
    D U B hu hB hbound start t a hsum] with ω hω
  apply CorrectedMaximalSquaredJump.tendsto_integral_canonicalNormalizedMaxSquaredJump
    U hu ω start t a hT
  · exact fun n => integrable_correctorFourthJumpEnergy_of_bounded
      (hu n) (hB n) (hbound n) ω start (t n)
  · exact hω.tendsto_atTop_zero

/-- The literal quenched companion of
`dyadicChangingFieldCoordinateCorrectedFourthJumpError`, with the same field,
cell, coefficient, data, time and physical normalization at every index. -/
noncomputable def dyadicChangingFieldQuenchedCorrectedFourthJumpError
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (ω : Environment) (start : Lattice) (s : ℕ → ℝ) (m : ℝ) (n : ℕ) : ℝ :=
  fullPlaneQuenchedCorrectedFourthJumpMoment
    (tiledTrialVector D (G n) (U n) (ν n) (hν n)
      (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n)))
    ω start ((2 : ℝ) ^ n * m) / qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4

lemma dyadicChangingFieldQuenchedCorrectedFourthJumpError_nonneg
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (ω : Environment) (start : Lattice) (s : ℕ → ℝ) (m : ℝ) (n : ℕ) :
    0 ≤ dyadicChangingFieldQuenchedCorrectedFourthJumpError
      D G U ν hν qP qQ ω start s m n := by
  unfold dyadicChangingFieldQuenchedCorrectedFourthJumpError
  exact div_nonneg (fullPlaneQuenchedCorrectedFourthJumpMoment_nonneg _ _ _ _)
    (by positivity)

/-- Environment integration exactly identifies the quenched definition with
its existing annealed companion; this is not merely a comparison of bounds. -/
theorem integral_dyadicChangingFieldQuenchedCorrectedFourthJumpError
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) (m : ℝ) (n : ℕ) :
    (∫ ω, dyadicChangingFieldQuenchedCorrectedFourthJumpError
      D G U ν hν qP qQ ω start s m n ∂D.π) =
    dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m n := by
  unfold dyadicChangingFieldQuenchedCorrectedFourthJumpError
    dyadicChangingFieldCoordinateCorrectedFourthJumpError
    fullPlaneAnnealedCorrectedFourthJumpMoment
  rw [integral_div]

/-- **Changing-field quenched jump package.**  If the genuine annealed
changing-field errors are summable, then on one full-probability environment
event both of the following hold: the corresponding quenched errors are
summable, and the quenched expected normalized maximal squared corrected jump
tends to zero.  Only the natural dyadic time sign `0 ≤ m` is added for the
maximal-jump transport. -/
theorem ae_dyadicChangingFieldQuenchedFourthJump_and_maximalJump
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hsum : Summable (dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m)) :
    ∀ᵐ ω ∂D.π,
      Summable (dyadicChangingFieldQuenchedCorrectedFourthJumpError
        D G U ν hν qP qQ ω start s m) ∧
      Tendsto (fun n => ∫ z, canonicalNormalizedMaxSquaredJump
        (tiledTrialVector D (G n) (U n) (ν n) (hν n)
          (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n)))
        ω start ((2 : ℝ) ^ n * m)
        (qpaperNormalization ((2 : ℝ) ^ n) (s n)) z
        ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
  let _ : Nonempty Environment := nonempty_of_isProbabilityMeasure D.π
  let V : ℕ → Environment → WithLp 2 (ℝ × ℝ) := fun n =>
    tiledTrialVector D (G n) (U n) (ν n) (hν n)
      (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n))
  let B : ℕ → ℝ := fun n => tiledTrialVectorBand (G n) (U n) (ν n) (hν n)
    (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n))
  have hV : ∀ n, Measurable (V n) := fun n =>
    measurable_tiledTrialVector D (G n) (U n) (ν n) (hν n) _ _
  have hB : ∀ n, 0 ≤ B n := fun n =>
    tiledTrialVectorBand_nonneg D (G n) (U n) (ν n) (hν n) _ _
      (Classical.choice inferInstance)
  have hbound : ∀ n ω, ‖V n ω‖ ≤ B n := fun n =>
    norm_tiledTrialVector_le_tiledTrialVectorBand
      D (G n) (U n) (ν n) (hν n) _ _
  have hsum' : Summable (fun n =>
      fullPlaneAnnealedCorrectedFourthJumpMoment D (V n) start ((2 : ℝ) ^ n * m) /
        qpaperNormalization ((2 : ℝ) ^ n) (s n) ^ 4) := by
    unfold dyadicChangingFieldCoordinateCorrectedFourthJumpError at hsum
    simpa only [V] using hsum
  have hquenched := ae_summable_normalized_fullPlaneQuenchedCorrectedFourthJumpMoment
    D V B hV hB hbound start (fun n => (2 : ℝ) ^ n * m)
    (fun n => qpaperNormalization ((2 : ℝ) ^ n) (s n)) hsum'
  have hmax := ae_tendsto_integral_canonicalNormalizedMaxSquaredJump_of_annealed
    D V B hV hB hbound start (fun n => (2 : ℝ) ^ n * m)
    (fun n => qpaperNormalization ((2 : ℝ) ^ n) (s n))
    (fun n => mul_nonneg (pow_nonneg (by norm_num) n) hm) hsum'
  filter_upwards [hquenched, hmax] with ω hω hωmax
  refine ⟨?_, by simpa only [V] using hωmax⟩
  unfold dyadicChangingFieldQuenchedCorrectedFourthJumpError
  simpa only [V] using hω

/-- The two scalar changing-cell fourth-moment series are sufficient for the
whole quenched package.  These are the same unresolved sharp-statistics inputs
as in the annealed theorem; they are not discharged here. -/
theorem ae_dyadicChangingFieldQuenchedFourthJump_and_maximalJump_of_cellMoments
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (s : ℕ → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hs : ∀ n, 0 < s n)
    (hP : Summable fun n => coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) / dyadicCellDenominator s n)
    (hQ : Summable fun n => coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) / dyadicCellDenominator s n) :
    ∀ᵐ ω ∂D.π,
      Summable (dyadicChangingFieldQuenchedCorrectedFourthJumpError
        D G U ν hν qP qQ ω start s m) ∧
      Tendsto (fun n => ∫ z, canonicalNormalizedMaxSquaredJump
        (tiledTrialVector D (G n) (U n) (ν n) (hν n)
          (coordinateDatum 0 (qP n)) (coordinateDatum 1 (qQ n)))
        ω start ((2 : ℝ) ^ n * m)
        (qpaperNormalization ((2 : ℝ) ^ n) (s n)) z
        ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
  apply ae_dyadicChangingFieldQuenchedFourthJump_and_maximalJump
    D G U ν hν qP qQ start s hm
  exact (summable_and_tsum_dyadicChangingFieldCoordinateCorrectedFourthJumpError_le
    D G U ν hν qP qQ start s hm hs hP hQ).1

end

end SquareIce.FullPlaneWalk.QuenchedChangingField
