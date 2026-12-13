import SquareIce.Analysis.Multipliers.ActionTransference
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Raw convolution tails and cutoff bounds

A summable kernel is represented by an absolutely convergent series of
counting-measure isometries. This gives the sharp raw `ℓ¹ → Lᵖ` Young bound.
A finite cutoff is then bounded by the full raw strong constant plus the
complementary `ℓ¹` tail. The tail is an approximation error only; no final
mass-dependent estimate is made here.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.Transference.Untruncated

open SquareIce.MassiveMultiplier

noncomputable section

/-- Counting measure is invariant under every bijection of countable spaces. -/
lemma measurePreserving_count_of_bijective'
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [Countable α] {f : α → β} (hf : Function.Bijective f) :
    MeasurePreserving f Measure.count Measure.count := by
  refine ⟨measurable_of_countable _, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_of_countable _) hs]
  calc
    Measure.count (f ⁻¹' s) = Measure.count (f '' (f ⁻¹' s)) :=
      (Measure.count_injective_image hf.injective _).symm
    _ = Measure.count s := by rw [Set.image_preimage_eq s hf.surjective]

lemma measurePreserving_twoIndex_sub (z : TwoIndex) :
    MeasurePreserving (fun n : TwoIndex => n - z) Measure.count Measure.count := by
  exact measurePreserving_count_of_bijective' (Equiv.subRight z).bijective

/-- The counting-measure raw `Lᵖ` type. -/
abbrev RawLp (p : ℝ≥0∞) := Lp ℂ p (Measure.count : Measure TwoIndex)

/-- Raw translation `f(n) ↦ f(n-z)` as an `Lᵖ` isometry. -/
noncomputable def rawTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (z : TwoIndex) :
    RawLp p →ₗᵢ[ℂ] RawLp p :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun n : TwoIndex => n - z)
    (measurePreserving_twoIndex_sub z)

lemma coeFn_rawTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z : TwoIndex) (v : RawLp p) :
    rawTranslateLp p z v =ᵐ[Measure.count] fun n => v (n - z) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_twoIndex_sub z)

@[simp] lemma norm_rawTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z : TwoIndex) (v : RawLp p) :
    ‖rawTranslateLp p z v‖ = ‖v‖ :=
  Lp.norm_compMeasurePreserving v (measurePreserving_twoIndex_sub z)

/-- The raw convolution operator represented by translated `Lᵖ` vectors. -/
noncomputable def rawConvolutionOperator (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (K : TwoIndex → ℂ) : RawLp p →L[ℂ] RawLp p :=
  ∑' z, K z • (rawTranslateLp p z).toContinuousLinearMap

lemma summable_rawConvolutionOperator_terms (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K : TwoIndex → ℂ} (hK : Summable K) :
    Summable (fun z => K z • (rawTranslateLp p z).toContinuousLinearMap) := by
  apply Summable.of_norm_bounded hK.norm
  intro z
  calc
    ‖K z • (rawTranslateLp p z).toContinuousLinearMap‖ =
        ‖K z‖ * ‖(rawTranslateLp p z).toContinuousLinearMap‖ := norm_smul _ _
    _ ≤ ‖K z‖ * 1 := mul_le_mul_of_nonneg_left
      (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _)
    _ = ‖K z‖ := mul_one _

lemma rawConvolutionOperator_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K : TwoIndex → ℂ} (hK : Summable K) (v : RawLp p) :
    rawConvolutionOperator p K v = ∑' z, K z • rawTranslateLp p z v := by
  exact (ContinuousLinearMap.apply ℂ (RawLp p) v).map_tsum
    (summable_rawConvolutionOperator_terms p hK)

theorem norm_rawConvolutionOperator_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K : TwoIndex → ℂ} (hK : Summable K) :
    ‖rawConvolutionOperator p K‖ ≤ ∑' z, ‖K z‖ := by
  apply tsum_of_norm_bounded hK.norm.hasSum
  intro z
  calc
    ‖K z • (rawTranslateLp p z).toContinuousLinearMap‖ =
        ‖K z‖ * ‖(rawTranslateLp p z).toContinuousLinearMap‖ := norm_smul _ _
    _ ≤ ‖K z‖ * 1 := mul_le_mul_of_nonneg_left
      (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _)
    _ = ‖K z‖ := mul_one _

theorem norm_rawConvolutionOperator_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K : TwoIndex → ℂ} (hK : Summable K) (v : RawLp p) :
    ‖rawConvolutionOperator p K v‖ ≤ (∑' z, ‖K z‖) * ‖v‖ := by
  exact (rawConvolutionOperator p K).le_of_opNorm_le
    (norm_rawConvolutionOperator_le p hK) v

/-- The translated-vector series has exactly the literal raw kernel
convolution as its pointwise representative. -/
theorem coeFn_rawConvolutionOperator (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K : TwoIndex → ℂ} (hK : Summable K) (v : RawLp p) :
    (rawConvolutionOperator p K v : TwoIndex → ℂ) =ᵐ[Measure.count]
      kernelConvolution K v := by
  rw [rawConvolutionOperator_apply p hK v]
  have hnorm : Summable (fun z => ‖K z • rawTranslateLp p z v‖) := by
    apply Summable.of_norm_bounded (hK.norm.mul_right ‖v‖)
    intro z
    simp [norm_smul]
  have he : (∑' z, ‖K z • rawTranslateLp p z v‖ₑ) ≠ ∞ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr hnorm
  have htranslate : ∀ z : TwoIndex,
      ∀ᵐ n ∂(Measure.count : Measure TwoIndex),
        (rawTranslateLp p z v) n = v (n - z) := fun z => coeFn_rawTranslateLp p z v
  have hsmul : ∀ z : TwoIndex,
      ∀ᵐ n ∂(Measure.count : Measure TwoIndex),
        (K z • rawTranslateLp p z v) n = K z * (rawTranslateLp p z v) n := fun z => by
    filter_upwards [Lp.coeFn_smul (K z) (rawTranslateLp p z v)] with n hn
    simpa only [Pi.smul_apply, smul_eq_mul] using hn
  filter_upwards [Lp.coeFn_tsum he, ae_all_iff.mpr htranslate,
    ae_all_iff.mpr hsmul] with n hsum htrans hmul
  rw [hsum]
  unfold kernelConvolution
  rw [← (Equiv.subLeft n).tsum_eq (fun m => K (n - m) * v m)]
  apply tsum_congr
  intro z
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [hmul z, htrans z]

/-- **Raw Young bound at the exact `ℓ¹` constant**, for every `1 ≤ p`.
This is an auxiliary approximation estimate, not a mass-uniform statement. -/
theorem hasStrongType_kernelConvolution_of_summable
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {K : TwoIndex → ℂ} (hK : Summable K) :
    HasStrongType (kernelConvolution K) p p Measure.count Measure.count
      (ENNReal.ofReal (∑' z, ‖K z‖)) := by
  intro f hf
  let v : RawLp p := hf.toLp f
  have hrep := coeFn_rawConvolutionOperator p hK v
  have hfn : (v : TwoIndex → ℂ) =ᵐ[Measure.count] f := MemLp.coeFn_toLp hf
  have hfn' : ∀ n, v n = f n := Measure.ae_count_iff.mp hfn
  have hconv : kernelConvolution K (v : TwoIndex → ℂ) = kernelConvolution K f := by
    funext n
    unfold kernelConvolution
    apply tsum_congr
    intro m
    rw [hfn' m]
  have hout : (rawConvolutionOperator p K v : TwoIndex → ℂ) =ᵐ[Measure.count]
      kernelConvolution K f := by
    rw [← hconv]
    exact hrep
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hnorm : ‖rawConvolutionOperator p K v‖ ≤ (∑' z, ‖K z‖) * ‖v‖ :=
    norm_rawConvolutionOperator_apply_le p hK v
  have hM : 0 ≤ ∑' z, ‖K z‖ := tsum_nonneg fun _ => norm_nonneg _
  have henorm : ‖rawConvolutionOperator p K v‖ₑ ≤
      ENNReal.ofReal (∑' z, ‖K z‖) * ‖v‖ₑ := by
    calc
      ‖rawConvolutionOperator p K v‖ₑ =
          ENNReal.ofReal ‖rawConvolutionOperator p K v‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal ((∑' z, ‖K z‖) * ‖v‖) := ENNReal.ofReal_le_ofReal hnorm
      _ = ENNReal.ofReal (∑' z, ‖K z‖) * ‖v‖ₑ := by
        rw [ENNReal.ofReal_mul hM, ofReal_norm]
  calc
    eLpNorm (kernelConvolution K f) p Measure.count =
        ‖rawConvolutionOperator p K v‖ₑ := by
      rw [Lp.enorm_def]
      exact eLpNorm_congr_ae hout.symm
    _ ≤ ENNReal.ofReal (∑' z, ‖K z‖) * ‖v‖ₑ := henorm
    _ = ENNReal.ofReal (∑' z, ‖K z‖) * eLpNorm f p Measure.count := by
      rw [Lp.enorm_def, eLpNorm_congr_ae hfn]

/-- Finite-support kernel cutoff. -/
def cutoffCoefficient (s : Finset TwoIndex) (K : TwoIndex → ℂ) : TwoIndex → ℂ :=
  fun z => if z ∈ s then K z else 0

/-- The complementary kernel supported off a finite cutoff. -/
def complementCoefficient (s : Finset TwoIndex) (K : TwoIndex → ℂ) : TwoIndex → ℂ :=
  fun z => if z ∈ s then 0 else K z

lemma cutoffCoefficient_add_complementCoefficient (s : Finset TwoIndex)
    (K : TwoIndex → ℂ) (z : TwoIndex) :
    cutoffCoefficient s K z + complementCoefficient s K z = K z := by
  by_cases hz : z ∈ s <;> simp [cutoffCoefficient, complementCoefficient, hz]

lemma summable_cutoffCoefficient {K : TwoIndex → ℂ} (hK : Summable K)
    (s : Finset TwoIndex) : Summable (cutoffCoefficient s K) := by
  have heq : cutoffCoefficient s K = (s : Set TwoIndex).indicator K := by
    funext z
    simp [cutoffCoefficient, Set.indicator]
  rw [heq]
  exact hK.indicator _

lemma summable_complementCoefficient {K : TwoIndex → ℂ} (hK : Summable K)
    (s : Finset TwoIndex) : Summable (complementCoefficient s K) := by
  have heq : complementCoefficient s K = (s : Set TwoIndex)ᶜ.indicator K := by
    funext z
    simp [complementCoefficient, Set.indicator]
  rw [heq]
  exact hK.indicator _

lemma tsum_norm_complementCoefficient (s : Finset TwoIndex) (K : TwoIndex → ℂ) :
    (∑' z, ‖complementCoefficient s K z‖) = ∑' z : {z // z ∉ s}, ‖K z‖ := by
  symm
  calc
    (∑' z : {z // z ∉ s}, ‖K z‖) =
        ∑' z, (s : Set TwoIndex)ᶜ.indicator (fun w => ‖K w‖) z :=
      tsum_subtype (s : Set TwoIndex)ᶜ (fun w => ‖K w‖)
    _ = ∑' z, ‖complementCoefficient s K z‖ := by
      apply tsum_congr
      intro z
      by_cases hz : z ∈ s <;> simp [complementCoefficient, Set.indicator, hz]

/-- Add two raw convolutions whose kernels and input are summable along every
row. -/
lemma kernelConvolution_add_coefficient {K L : TwoIndex → ℂ}
    (hK : Summable K) (hL : Summable L) {p : ℝ≥0∞} (hp : p ≠ 0)
    {f : TwoIndex → ℂ} (hf : MemLp f p Measure.count) (n : TwoIndex) :
    kernelConvolution (fun z => K z + L z) f n =
      kernelConvolution K f n + kernelConvolution L f n := by
  have hKf : Summable (fun m => K (n - m) * f m) :=
    summable_kernelConvolution_terms_of_memLp_or (p₀ := p) (p₁ := p)
      hp hp hK (Or.inl hf) n
  have hLf : Summable (fun m => L (n - m) * f m) :=
    summable_kernelConvolution_terms_of_memLp_or (p₀ := p) (p₁ := p)
      hp hp hL (Or.inl hf) n
  unfold kernelConvolution
  simp_rw [add_mul]
  exact hKf.tsum_add hLf

/-- A full raw strong estimate controls every finite cutoff at the explicit
constant `C + complementary ℓ¹ tail`. No uniform bound over all cutoffs is
asserted; the tail will be sent to zero in the untruncated closure. -/
theorem hasStrongType_cutoffCoefficient_add_tail
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] {K : TwoIndex → ℂ} (hK : Summable K)
    {C : ℝ≥0∞}
    (hraw : HasStrongType (kernelConvolution K) p p Measure.count Measure.count C)
    (s : Finset TwoIndex) :
    HasStrongType (kernelConvolution (cutoffCoefficient s K)) p p
      Measure.count Measure.count
      (C + ENNReal.ofReal (∑' z : {z // z ∉ s}, ‖K z‖)) := by
  have hcut := summable_cutoffCoefficient hK s
  have hcomp := summable_complementCoefficient hK s
  intro f hf
  have hfull := hraw f hf
  have htail := hasStrongType_kernelConvolution_of_summable p hcomp f hf
  rw [tsum_norm_complementCoefficient] at htail
  have hsplit : kernelConvolution K f =
      kernelConvolution (cutoffCoefficient s K) f +
        kernelConvolution (complementCoefficient s K) f := by
    funext n
    calc
      kernelConvolution K f n =
          kernelConvolution (fun z => cutoffCoefficient s K z +
            complementCoefficient s K z) f n := by
        apply tsum_congr
        intro m
        change K (n - m) * f m =
          (cutoffCoefficient s K (n - m) + complementCoefficient s K (n - m)) * f m
        rw [cutoffCoefficient_add_complementCoefficient]
      _ = _ := kernelConvolution_add_coefficient hcut hcomp
        (zero_lt_one.trans_le hp.out).ne' hf n
  have hcutEq : kernelConvolution (cutoffCoefficient s K) f =
      kernelConvolution K f - kernelConvolution (complementCoefficient s K) f := by
    funext n
    have hn := congrFun hsplit n
    change kernelConvolution (cutoffCoefficient s K) f n =
      kernelConvolution K f n - kernelConvolution (complementCoefficient s K) f n
    rw [hn]
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hcutEq]
  calc
    eLpNorm (kernelConvolution K f - kernelConvolution (complementCoefficient s K) f)
        p Measure.count ≤
      eLpNorm (kernelConvolution K f) p Measure.count +
        eLpNorm (kernelConvolution (complementCoefficient s K) f) p Measure.count :=
      eLpNorm_sub_le (measurable_of_countable _).aestronglyMeasurable
        (measurable_of_countable _).aestronglyMeasurable hp.out
    _ ≤ C * eLpNorm f p Measure.count +
        ENNReal.ofReal (∑' z : {z // z ∉ s}, ‖K z‖) * eLpNorm f p Measure.count :=
      add_le_add hfull.2 htail.2
    _ = (C + ENNReal.ofReal (∑' z : {z // z ∉ s}, ‖K z‖)) *
        eLpNorm f p Measure.count := by ring

end

end SquareIce.Transference.Untruncated
