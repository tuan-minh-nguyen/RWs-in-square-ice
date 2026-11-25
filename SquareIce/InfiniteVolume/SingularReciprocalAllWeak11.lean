import SquareIce.InfiniteVolume.SingularReciprocalWeak11

/-!
# All-input weak endpoint for the literal reciprocal convolution

The native CZ estimate on bounded finite-support inputs is extended to every
counting-measure `L¹` input.  The integer reciprocal is bounded by one.  Thus
multiplying an `L¹` input by any translated reciprocal gives an absolutely
summable series, although the kernel itself is not summable.  Finite-support
truncations therefore converge pointwise under dominated convergence, and a
finite-level-set Fatou argument preserves the original weak-`(1,1)` constant.

The same absolute summability identifies the totalized radius-`1/2` CZ
integral with the unconditional raw reciprocal series.  This is a one-
dimensional raw/counting-measure endpoint, not augmented-action transference.
-/

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Set Metric

namespace DiscreteMikhlin

noncomputable section

local instance allInputIntCountMeasureSpace : MeasureSpace ℤ := ⟨intCountMeasure⟩

/-- The unconditional raw reciprocal convolution.  With an `L¹` input its
series is absolutely convergent; no principal-value ordering is imposed. -/
def rawReciprocalConvolution (f : ℤ → ℂ) (x : ℤ) : ℂ :=
  ∑' y, (reciprocalKernel (x - y) : ℂ) * f y

private def intFinsetTruncate (s : Finset ℤ) (f : ℤ → ℂ) (n : ℤ) : ℂ :=
  if n ∈ s then f n else 0

private lemma norm_intFinsetTruncate_le (s : Finset ℤ) (f : ℤ → ℂ) (n : ℤ) :
    ‖intFinsetTruncate s f n‖ ≤ ‖f n‖ := by
  simp only [intFinsetTruncate]
  split_ifs <;> simp

private lemma eLpNorm_intFinsetTruncate_le (s : Finset ℤ) (f : ℤ → ℂ) :
    eLpNorm (intFinsetTruncate s f) 1 Measure.count ≤ eLpNorm f 1 Measure.count :=
  eLpNorm_mono (norm_intFinsetTruncate_le s f)

private lemma boundedFiniteSupport_intFinsetTruncate (s : Finset ℤ)
    (f : ℤ → ℂ) {B : ℝ} (hB : ∀ n, ‖f n‖ ≤ B) :
    BoundedFiniteSupport (intFinsetTruncate s f) Measure.count := by
  constructor
  · apply memLp_top_of_bound (measurable_of_countable _).aestronglyMeasurable B
    filter_upwards [] with n
    exact (norm_intFinsetTruncate_le s f n).trans (hB n)
  · rw [Measure.count_apply_lt_top]
    apply s.finite_toSet.subset
    intro n hn
    simp only [Function.mem_support] at hn
    simp only [Finset.mem_coe]
    by_contra hns
    apply hn
    simp only [intFinsetTruncate, if_neg hns]

private lemma tendsto_intFinsetTruncate (f : ℤ → ℂ) (n : ℤ) :
    Tendsto (fun s : Finset ℤ => intFinsetTruncate s f n) atTop (𝓝 (f n)) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_finset_mem_atTop n] with s hs
  simp [intFinsetTruncate, hs]

private lemma norm_reciprocalCZKernel_le_one (x y : ℤ) :
    ‖reciprocalCZKernel x y‖ ≤ 1 := by
  rw [norm_reciprocalCZKernel]
  split_ifs with hxy
  · norm_num
  · apply inv_le_one_of_one_le₀
    rw [dist_int_eq_natAbs]
    have hn : 0 < (x - y).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hxy)
    exact_mod_cast hn

private lemma norm_reciprocalCZKernel_mul_le (x : ℤ) (f : ℤ → ℂ) (y : ℤ) :
    ‖reciprocalCZKernel x y * f y‖ ≤ ‖f y‖ := by
  rw [norm_mul]
  calc
    ‖reciprocalCZKernel x y‖ * ‖f y‖ ≤ 1 * ‖f y‖ :=
      mul_le_mul_of_nonneg_right (norm_reciprocalCZKernel_le_one x y) (norm_nonneg _)
    _ = ‖f y‖ := one_mul _

private lemma integrable_reciprocalCZKernel_mul {f : ℤ → ℂ}
    (hf : MemLp f 1 Measure.count) (x : ℤ) :
    Integrable (fun y => reciprocalCZKernel x y * f y) Measure.count := by
  apply (memLp_one_iff_integrable.mp hf).norm.mono'
    (measurable_of_countable _).aestronglyMeasurable
  filter_upwards [] with y
  exact norm_reciprocalCZKernel_mul_le x f y

private lemma summable_reciprocalCZKernel_mul {f : ℤ → ℂ}
    (hf : MemLp f 1 Measure.count) (x : ℤ) :
    Summable (fun y => reciprocalCZKernel x y * f y) :=
  (integrable_count_iff.mp (integrable_reciprocalCZKernel_mul hf x)).of_norm

/-- Every row of the raw reciprocal series is absolutely summable on `L¹`.
This uses boundedness of integer reciprocals, not summability of `1/n`. -/
theorem summable_rawReciprocalConvolution_terms {f : ℤ → ℂ}
    (hf : MemLp f 1 Measure.count) (x : ℤ) :
    Summable (fun y => (reciprocalKernel (x - y) : ℂ) * f y) := by
  simpa only [reciprocalCZKernel] using summable_reciprocalCZKernel_mul hf x

/-- **Exact totalized CZ/raw-series identification on every `L¹` input.**
The radius `1/2` removes exactly the diagonal, whose reciprocal value is zero. -/
theorem czOperator_half_eq_rawReciprocalConvolution {f : ℤ → ℂ}
    (hf : MemLp f 1 Measure.count) (x : ℤ) :
    czOperator reciprocalCZKernel 2⁻¹ f x = rawReciprocalConvolution f x := by
  let g : ℤ → ℂ := fun y => reciprocalCZKernel x y * f y
  have hg : Integrable g Measure.count := integrable_reciprocalCZKernel_mul hf x
  have hset : (Metric.ball x (2⁻¹ : ℝ))ᶜ = ({x} : Set ℤ)ᶜ := by
    ext y
    simp only [mem_compl_iff, mem_singleton_iff]
    exact mem_compl_int_ball_half
  calc
    czOperator reciprocalCZKernel 2⁻¹ f x = ∫ y in ({x} : Set ℤ)ᶜ, g y ∂Measure.count := by
      rw [czOperator, hset, show (volume : Measure ℤ) = Measure.count from rfl]
    _ = ∫ y, g y ∂Measure.count := by
      symm
      have h := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (f := g) (μ := Measure.count) (s := ({x} : Set ℤ)ᶜ) (t := Set.univ)
        MeasurableSet.univ (subset_univ _) (by
          intro y hy
          simp only [Set.mem_sdiff, mem_univ, mem_compl_iff, mem_singleton_iff, not_not] at hy
          rcases hy with ⟨_, rfl⟩
          simp [g, reciprocalCZKernel, reciprocalKernel])
      simpa only [Measure.restrict_univ] using h
    _ = ∑' y, g y := by
      rw [integral_countable hg]
      apply tsum_congr
      intro y
      simp [Measure.real]
    _ = rawReciprocalConvolution f x := by
      rfl

private lemma tendsto_czOperator_intFinsetTruncate {f : ℤ → ℂ}
    (hf : MemLp f 1 Measure.count) (x : ℤ) :
    Tendsto (fun s : Finset ℤ =>
      czOperator reciprocalCZKernel 2⁻¹ (intFinsetTruncate s f) x) atTop
      (𝓝 (czOperator reciprocalCZKernel 2⁻¹ f x)) := by
  unfold czOperator
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖)
  · filter_upwards [] with s
    exact (measurable_of_countable _).aestronglyMeasurable
  · filter_upwards [] with s
    filter_upwards [] with y
    calc
      ‖reciprocalCZKernel x y * intFinsetTruncate s f y‖ ≤
          ‖intFinsetTruncate s f y‖ := norm_reciprocalCZKernel_mul_le x _ y
      _ ≤ ‖f y‖ := norm_intFinsetTruncate_le s f y
  · exact (memLp_one_iff_integrable.mp hf).norm.restrict
  · filter_upwards [] with y
    exact (tendsto_intFinsetTruncate f y).const_mul (reciprocalCZKernel x y)

/-- **All-input weak-`(1,1)` bound for the literal totalized CZ operator.**
Finite-support bounds pass to `L¹` with exactly the original CZ constant. -/
theorem czOperator_half_hasWeakType :
    HasWeakType (czOperator reciprocalCZKernel 2⁻¹) 1 1
      Measure.count Measure.count (C10_0_3 4) := by
  intro f hf
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hB : ∀ n, ‖f n‖ ≤ (eLpNorm f 1 Measure.count).toReal := by
    intro n
    have h := ENNReal.toReal_mono hf.2.ne
      (enorm_le_eLpNorm_count f n (by norm_num : (1 : ℝ≥0∞) ≠ 0))
    simpa using h
  have weak_term (s : Finset ℤ) (q : ℝ≥0) :
      (q : ℝ≥0∞) * distribution
        (czOperator reciprocalCZKernel 2⁻¹ (intFinsetTruncate s f)) q
        Measure.count ≤ (C10_0_3 4 : ℝ≥0∞) * eLpNorm f 1 Measure.count := by
    have hs := czOperator_half_weak_1_1 _ (boundedFiniteSupport_intFinsetTruncate s f hB)
    have hq := le_iSup (fun q : ℝ≥0 =>
      (q : ℝ≥0∞) * distribution
        (czOperator reciprocalCZKernel 2⁻¹ (intFinsetTruncate s f)) q
        Measure.count) q
    calc
      (q : ℝ≥0∞) * distribution
          (czOperator reciprocalCZKernel 2⁻¹ (intFinsetTruncate s f)) q
          Measure.count ≤ wnorm
            (czOperator reciprocalCZKernel 2⁻¹ (intFinsetTruncate s f)) 1
            Measure.count := by
        apply hq.trans
        simp [wnorm, wnorm']
      _ ≤ (C10_0_3 4 : ℝ≥0∞) * eLpNorm (intFinsetTruncate s f) 1 Measure.count := hs.2
      _ ≤ (C10_0_3 4 : ℝ≥0∞) * eLpNorm f 1 Measure.count := by
        exact mul_le_mul_of_nonneg_left (eLpNorm_intFinsetTruncate_le s f) (by positivity)
  rw [wnorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)]
  simp only [ENNReal.toReal_one]
  apply iSup_le
  intro q
  let U : Set ℤ := {n | (q : ℝ≥0∞) < ‖czOperator reciprocalCZKernel 2⁻¹ f n‖ₑ}
  have hfinite_part (t : Finset U) :
      (q : ℝ≥0∞) * ∑ _n ∈ t, (1 : ℝ≥0∞) ≤
        (C10_0_3 4 : ℝ≥0∞) * eLpNorm f 1 Measure.count := by
    have hev : ∀ᶠ s : Finset ℤ in atTop, ∀ n ∈ t,
        (q : ℝ≥0∞) < ‖czOperator reciprocalCZKernel 2⁻¹
          (intFinsetTruncate s f) n‖ₑ := by
      apply (t.eventually_all).2
      intro n hn
      have ht := (continuous_enorm.tendsto (czOperator reciprocalCZKernel 2⁻¹ f n)).comp
        (tendsto_czOperator_intFinsetTruncate hf n)
      exact (tendsto_order.1 ht).1 (q : ℝ≥0∞) n.property
    obtain ⟨s, hs⟩ := hev.exists
    let u : Finset ℤ := t.image (fun n : U => (n : ℤ))
    have hu : (↑u : Set ℤ) ⊆
        {n | (q : ℝ≥0∞) < ‖czOperator reciprocalCZKernel 2⁻¹
          (intFinsetTruncate s f) n‖ₑ} := by
      intro n hn
      change n ∈ u at hn
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
      exact hs z hz
    have hterm := weak_term s q
    calc
      (q : ℝ≥0∞) * ∑ _n ∈ t, (1 : ℝ≥0∞) = (q : ℝ≥0∞) * (u.card : ℝ≥0∞) := by
        simp [u, Finset.card_image_of_injective _ Subtype.coe_injective]
      _ = (q : ℝ≥0∞) * Measure.count (↑u : Set ℤ) := by
        rw [Measure.count_apply_finset]
      _ ≤ (q : ℝ≥0∞) * distribution
          (czOperator reciprocalCZKernel 2⁻¹ (intFinsetTruncate s f)) q
          Measure.count := mul_le_mul_of_nonneg_left (measure_mono hu) (by positivity)
      _ ≤ (C10_0_3 4 : ℝ≥0∞) * eLpNorm f 1 Measure.count := hterm
  simp only [inv_one, ENNReal.rpow_one]
  change (q : ℝ≥0∞) * Measure.count U ≤
    (C10_0_3 4 : ℝ≥0∞) * eLpNorm f 1 Measure.count
  rw [Measure.count_apply MeasurableSet.of_discrete, ← ENNReal.tsum_set_one,
    ENNReal.tsum_eq_iSup_sum, ENNReal.mul_iSup]
  exact iSup_le hfinite_part

/-- **All-input raw reciprocal weak endpoint.**  No `Summable` hypothesis on
`reciprocalKernel`, input truncation, or principal-value convention occurs. -/
theorem rawReciprocalConvolution_hasWeakType :
    HasWeakType rawReciprocalConvolution 1 1
      Measure.count Measure.count (C10_0_3 4) := by
  intro f hf
  have heq : rawReciprocalConvolution f = czOperator reciprocalCZKernel 2⁻¹ f := by
    funext x
    exact (czOperator_half_eq_rawReciprocalConvolution hf x).symm
  rw [heq]
  exact czOperator_half_hasWeakType f hf

#print axioms rawReciprocalConvolution
#print axioms summable_rawReciprocalConvolution_terms
#print axioms czOperator_half_eq_rawReciprocalConvolution
#print axioms czOperator_half_hasWeakType
#print axioms rawReciprocalConvolution_hasWeakType

end
end DiscreteMikhlin
