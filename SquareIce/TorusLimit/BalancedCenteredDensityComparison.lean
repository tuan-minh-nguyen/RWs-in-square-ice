import SquareIce.TorusLimit.WindingSectorCardinalities
import SquareIce.TorusLimit.DCHLRRCenteredComparison

/-!
# Balanced centred moments from a charged zero-winding sector

The both-zero-winding law is the balanced law conditioned on the additional
horizontal period-zero event.  This file integrates that exact measure identity
against a height-difference square.  If `p` is the event probability, the
balanced second moment splits as `p` times the zero-winding second moment plus
the full second-moment integral on the complementary winding event.

Consequently a positive eventual lower bound `δ` on the event probabilities
transports the lower regularized-logarithm DCHLRR estimate to every balanced
weak cluster, without a fixed-cylinder mixing hypothesis.  Reversal identifies
the result with the genuinely centred moment.  The complementary integral is
kept in the exact decomposition and in the upper comparison: no upper
logarithmic bound follows from the charged sector alone.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Conditioning integrates with a real normalizer: on a charged event, the
real event mass times the conditional integral is the unrestricted integral
over that event. -/
lemma integral_cond_mul_real {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) (hp : μ.real s ≠ 0) (f : α → ℝ) :
    μ.real s * ∫ x, f x ∂μ[|s] = ∫ x in s, f x ∂μ := by
  simp only [ProbabilityTheory.cond, integral_smul_measure, Measure.real_def,
    ENNReal.toReal_inv, smul_eq_mul]
  have hp' : (μ s).toReal ≠ 0 := hp
  rw [← mul_assoc, mul_inv_cancel₀ hp', one_mul]

/-- The balanced second-moment contribution carried by the additional
horizontal-zero-winding event, before dividing by its probability. -/
noncomputable def balancedHorizontalPeriodChargedSecondMoment
    (k : ℕ) (x y : Lattice) : ℝ :=
  ∫ ω in horizontalPeriodZero (2 * (k + 1)), heightSecondFunction x y ω
    ∂(balancedProbability k : Measure Environment)

/-- The entire complementary-winding second-moment contribution.  This term is
not identified with a centred conditional moment when its event is null. -/
noncomputable def balancedHorizontalPeriodComplementSecondMoment
    (k : ℕ) (x y : Lattice) : ℝ :=
  ∫ ω in (horizontalPeriodZero (2 * (k + 1)))ᶜ, heightSecondFunction x y ω
    ∂(balancedProbability k : Measure Environment)

/-- The finite positive-even conditioning event is charged. -/
lemma balancedHorizontalPeriodProbability_ne_zero (k : ℕ) :
    balancedHorizontalPeriodProbability k ≠ 0 :=
  (balancedHorizontalPeriodProbability_pos k).ne'

/-- Exact charged-sector formula for the actual both-zero-winding second
moment.  The normalizer is the real probability of the changing event. -/
theorem balancedHorizontalPeriodChargedSecondMoment_eq
    (k : ℕ) (x y : Lattice) :
    balancedHorizontalPeriodProbability k * zeroWindingHeightSecondMoment k x y =
      balancedHorizontalPeriodChargedSecondMoment k x y := by
  unfold balancedHorizontalPeriodChargedSecondMoment zeroWindingHeightSecondMoment
    heightSecondMoment
  rw [zeroWindingProbability_eq_cond_balancedProbability]
  exact integral_cond_mul_real _ _ (balancedHorizontalPeriodProbability_ne_zero k) _

/-- The balanced second moment is exactly the charged zero-winding part plus
the whole complementary-winding part. -/
theorem balancedHeightSecondMoment_eq_charged_add_complement
    (k : ℕ) (x y : Lattice) :
    balancedHeightSecondMoment k x y =
      balancedHorizontalPeriodProbability k * zeroWindingHeightSecondMoment k x y +
        balancedHorizontalPeriodComplementSecondMoment k x y := by
  rw [balancedHorizontalPeriodChargedSecondMoment_eq]
  unfold balancedHeightSecondMoment balancedHorizontalPeriodChargedSecondMoment
    balancedHorizontalPeriodComplementSecondMoment heightSecondMoment
  exact (integral_add_compl (measurableSet_horizontalPeriodZero (2 * (k + 1)))
    ((heightSecondObservable x y).integrable
      (balancedProbability k : Measure Environment))).symm

/-- Complementary winding has nonnegative exact second-moment contribution. -/
theorem balancedHorizontalPeriodComplementSecondMoment_nonneg
    (k : ℕ) (x y : Lattice) :
    0 ≤ balancedHorizontalPeriodComplementSecondMoment k x y := by
  unfold balancedHorizontalPeriodComplementSecondMoment
  apply setIntegral_nonneg (measurableSet_horizontalPeriodZero (2 * (k + 1))).compl
  intro ω _hω
  exact sq_nonneg _

/-- The charged contribution is dominated by the full balanced second moment;
the difference is precisely the complementary contribution. -/
theorem balancedHorizontalPeriodChargedSecondMoment_le
    (k : ℕ) (x y : Lattice) :
    balancedHorizontalPeriodChargedSecondMoment k x y ≤
      balancedHeightSecondMoment k x y := by
  rw [balancedHeightSecondMoment_eq_charged_add_complement,
    ← balancedHorizontalPeriodChargedSecondMoment_eq]
  linarith [balancedHorizontalPeriodComplementSecondMoment_nonneg k x y]

/-- The same comparison with the actual conditional zero-winding moment on the
left, including its probability weight. -/
theorem balancedHorizontalPeriodProbability_mul_zeroWindingHeightSecondMoment_le
    (k : ℕ) (x y : Lattice) :
    balancedHorizontalPeriodProbability k * zeroWindingHeightSecondMoment k x y ≤
      balancedHeightSecondMoment k x y := by
  rw [balancedHorizontalPeriodChargedSecondMoment_eq]
  exact balancedHorizontalPeriodChargedSecondMoment_le k x y

/-- Any lower bound for the zero-winding second moment gives the corresponding
probability-weighted lower bound for the balanced second moment. -/
theorem balancedHeightSecondMoment_lower_mul
    (k : ℕ) (x y : Lattice) (A : ℝ)
    (hA : A ≤ zeroWindingHeightSecondMoment k x y) :
    balancedHorizontalPeriodProbability k * A ≤ balancedHeightSecondMoment k x y := by
  calc
    balancedHorizontalPeriodProbability k * A ≤
        balancedHorizontalPeriodProbability k * zeroWindingHeightSecondMoment k x y :=
      mul_le_mul_of_nonneg_left hA measureReal_nonneg
    _ ≤ balancedHeightSecondMoment k x y :=
      balancedHorizontalPeriodProbability_mul_zeroWindingHeightSecondMoment_le k x y

/-- Reversal makes the finite zero-winding full-plane moment genuinely
centred. -/
theorem zeroWinding_centeredHeightSecondMoment_eq_raw
    (k : ℕ) (x y : Lattice) :
    centeredHeightSecondMoment (zeroWindingProbability k : Measure Environment) x y =
      zeroWindingHeightSecondMoment k x y := by
  change centeredHeightSecondMoment (zeroWindingFiniteVolumeMeasure (2 * (k + 1))) x y =
    heightSecondMoment (zeroWindingFiniteVolumeMeasure (2 * (k + 1))) x y
  exact centeredHeightSecondMoment_eq_raw
    ⟨InfiniteVolume.measurable_reverse,
      zeroWindingFiniteVolumeMeasure_reverse (2 * (k + 1))⟩ x y

/-- Reversal likewise makes every finite balanced full-plane moment genuinely
centred. -/
theorem balanced_centeredHeightSecondMoment_eq_raw
    (k : ℕ) (x y : Lattice) :
    centeredHeightSecondMoment (balancedProbability k : Measure Environment) x y =
      balancedHeightSecondMoment k x y := by
  change centeredHeightSecondMoment (balancedFiniteVolumeMeasure (2 * (k + 1))) x y =
    heightSecondMoment (balancedFiniteVolumeMeasure (2 * (k + 1))) x y
  exact centeredHeightSecondMoment_eq_raw
    ⟨InfiniteVolume.measurable_reverse,
      balancedFiniteVolumeMeasure_reverse (2 * (k + 1))⟩ x y

/-- Centred finite-volume form of the exact charged/complement decomposition. -/
theorem balanced_centeredHeightSecondMoment_eq_charged_add_complement
    (k : ℕ) (x y : Lattice) :
    centeredHeightSecondMoment (balancedProbability k : Measure Environment) x y =
      balancedHorizontalPeriodProbability k *
          centeredHeightSecondMoment (zeroWindingProbability k : Measure Environment) x y +
        balancedHorizontalPeriodComplementSecondMoment k x y := by
  rw [balanced_centeredHeightSecondMoment_eq_raw,
    zeroWinding_centeredHeightSecondMoment_eq_raw,
    balancedHeightSecondMoment_eq_charged_add_complement]

/-- An exact upper comparison: the zero-winding upper input controls only its
probability-weighted part, while the complementary input `R` remains necessary. -/
theorem balancedHeightSecondMoment_upper_of_complement
    (k : ℕ) (x y : Lattice) (A R : ℝ)
    (hzero : zeroWindingHeightSecondMoment k x y ≤ A)
    (hcomplement : balancedHorizontalPeriodComplementSecondMoment k x y ≤ R) :
    balancedHeightSecondMoment k x y ≤
      balancedHorizontalPeriodProbability k * A + R := by
  rw [balancedHeightSecondMoment_eq_charged_add_complement]
  exact add_le_add (mul_le_mul_of_nonneg_left hzero measureReal_nonneg) hcomplement

/-- An eventual density floor transports the regularized lower
DCHLRR estimate to the genuinely centred moment of any balanced weak cluster.
No mixing assertion and no upper bound are hidden in this statement. -/
theorem balanced_log_centeredHeightSecondMoment_lower_of_dchlrr_of_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π))
    (hinput : PositiveLogTorusDCHLRRInput) {δ : ℝ}
    (hdensity : ∀ᶠ k in atTop, δ ≤ balancedHorizontalPeriodProbability (φ k)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : Lattice,
      δ * (K⁻¹ * logL1Distance x y) ≤
        centeredHeightSecondMoment (π : Measure Environment) x y := by
  obtain ⟨K, hK, hzero⟩ :=
    zeroWindingHeightSecondMoment_eventually_regularized_of_dchlrr hinput
  refine ⟨K, hK, fun x y => ?_⟩
  rw [centeredHeightSecondMoment_eq_raw
    (measurePreserving_reverse_of_balanced_cluster hlim) x y]
  apply ge_of_tendsto (tendsto_balancedHeightSecondMoment hlim x y)
  have hlog : 0 ≤ logL1Distance x y := by
    apply Real.log_nonneg
    simp
  have hscale : 0 ≤ K⁻¹ * logL1Distance x y :=
    mul_nonneg (inv_nonneg.mpr hK.le) hlog
  filter_upwards [hdensity, hφ.tendsto_atTop.eventually (hzero x y)] with k hkδ hkzero
  calc
    δ * (K⁻¹ * logL1Distance x y) ≤
        balancedHorizontalPeriodProbability (φ k) * (K⁻¹ * logL1Distance x y) :=
      mul_le_mul_of_nonneg_right hkδ hscale
    _ ≤ balancedHeightSecondMoment (φ k) x y :=
      balancedHeightSecondMoment_lower_mul (φ k) x y _ hkzero.1

/-- If the actual conditioning density converges to `p > 0` along the balanced
cluster subsequence, the explicit eventual floor `p/2` gives the centred lower
regularized-logarithm comparison with coefficient `p/(2K)`. -/
theorem balanced_log_centeredHeightSecondMoment_lower_of_tendsto_density
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ} {p : ℝ}
    (hφ : StrictMono φ) (hlim : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π))
    (hp : Tendsto (balancedHorizontalPeriodProbability ∘ φ) atTop (𝓝 p))
    (hp0 : 0 < p) (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : Lattice,
      (p / 2) * (K⁻¹ * logL1Distance x y) ≤
        centeredHeightSecondMoment (π : Measure Environment) x y := by
  apply balanced_log_centeredHeightSecondMoment_lower_of_dchlrr_of_cluster
    hφ hlim hinput
  filter_upwards [hp.eventually_const_lt (half_lt_self hp0)] with k hk
  exact hk.le

end
end SquareIce.TorusLimit
