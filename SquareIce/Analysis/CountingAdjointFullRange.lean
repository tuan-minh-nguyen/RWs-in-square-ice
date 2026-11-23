import SquareIce.Analysis.B2A2MassUniformLp

/-!
# Conjugate-reflection duality on countable lattice convolution

For a countable additive commutative group `G`, counting measure is invariant
under negation.  The anti-linear involution `reflectConj f n = conj (f (-n))`
therefore preserves every `MemLp` class and every weak/strong `Lᵖ` seminorm.
If `adjointKernel K k = conj (K (-k))`, direct reindexing gives

`convolution (adjointKernel K) = reflectConj ∘ convolution K ∘ reflectConj`.

Consequently a strong `(p,p)` or weak `(p,p)` counting-measure estimate for
`K` transports to its literal adjoint at the *same* exponent with exactly the
same constant.  This uses no interpolation, finite-support test, summability
hypothesis, or conjugate-exponent substitution.  The equality also holds for
non-summable series because `tsum` and conjugation/reindexing are used with
their standard totalized conventions on both sides.

As a new application, the full untruncated raw B2A2 adjoint inherits the same
mass-uniform strong bound as the primal kernel at every finite `1 < p < ∞`,
not merely the previously packaged `1 < p < 2` adjoint estimate.  The result
is still a raw scalar lattice theorem, not a general Mikhlin theorem or an
action-transference theorem.
-/

open scoped BigOperators ENNReal NNReal ComplexConjugate
open MeasureTheory Set

namespace SquareIce.CountingMeasureAdjoint

noncomputable section

variable {G : Type*} [AddCommGroup G]

/-- Signed spatial reflection on a countable additive commutative group. -/
def reflectConj (f : G → ℂ) (n : G) : ℂ := conj (f (-n))

@[simp] lemma reflectConj_apply (f : G → ℂ) (n : G) :
    reflectConj f n = conj (f (-n)) := rfl

/-- The literal reversed-conjugate convolution kernel. -/
def adjointKernel (K : G → ℂ) (k : G) : ℂ := conj (K (-k))

@[simp] lemma adjointKernel_apply (K : G → ℂ) (k : G) :
    adjointKernel K k = conj (K (-k)) := rfl

/-- Raw convolution with the displacement `n - m`, on counting measure. -/
def convolution (K f : G → ℂ) (n : G) : ℂ :=
  ∑' m, K (n - m) * f m

@[simp] lemma reflectConj_reflectConj (f : G → ℂ) :
    reflectConj (reflectConj f) = f := by
  funext n
  simp [reflectConj]

@[simp] lemma adjointKernel_adjointKernel (K : G → ℂ) :
    adjointKernel (adjointKernel K) = K := by
  funext k
  simp [adjointKernel]

section CountingMeasure

variable [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- Negation preserves counting measure on any countable measurable group. -/
lemma measurePreserving_neg_count :
    MeasurePreserving (fun n : G => -n) Measure.count Measure.count := by
  refine ⟨measurable_of_countable _, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_of_countable _) hs]
  calc
    Measure.count ((fun n : G => -n) ⁻¹' s) =
        Measure.count ((fun n : G => -n) ''
          ((fun n : G => -n) ⁻¹' s)) :=
      (Measure.count_injective_image neg_injective _).symm
    _ = Measure.count s := by rw [Set.image_preimage_eq s neg_surjective]

/-- Conjugate-reflection preserves every counting-measure `eLpNorm`. -/
lemma eLpNorm_reflectConj (f : G → ℂ) (p : ℝ≥0∞) :
    eLpNorm (reflectConj f) p Measure.count = eLpNorm f p Measure.count := by
  change eLpNorm (conj (f ∘ (fun n : G => -n))) p Measure.count = _
  rw [eLpNorm_conj]
  exact eLpNorm_comp_measurePreserving
    (measurable_of_countable f).aestronglyMeasurable
    measurePreserving_neg_count

/-- Conjugate-reflection preserves every counting-measure `MemLp` class. -/
lemma memLp_reflectConj {f : G → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p Measure.count) : MemLp (reflectConj f) p Measure.count := by
  have hcomp := hf.comp_measurePreserving measurePreserving_neg_count
  change MemLp (conj (f ∘ (fun n : G => -n))) p Measure.count
  exact hcomp.star

omit [Countable G] in
/-- Conjugate-reflection preserves the exact distribution function. -/
lemma distribution_reflectConj (f : G → ℂ) (t : ℝ≥0∞) :
    distribution (reflectConj f) t Measure.count = distribution f t Measure.count := by
  unfold distribution reflectConj
  have hset : {n : G | t < ‖conj (f (-n))‖ₑ} =
      (fun n : G => -n) '' {n : G | t < ‖f n‖ₑ} := by
    ext n
    constructor
    · intro hn
      refine ⟨-n, ?_, neg_neg n⟩
      simpa using hn
    · rintro ⟨m, hm, rfl⟩
      simpa using hm
  rw [hset, Measure.count_injective_image neg_injective]

/-- Exact weak-`Lᵖ` norm invariance at every exponent, including endpoints. -/
lemma wnorm_reflectConj (f : G → ℂ) (p : ℝ≥0∞) :
    wnorm (reflectConj f) p Measure.count = wnorm f p Measure.count := by
  by_cases hp : p = ∞
  · subst p
    simpa [wnorm, wnorm'] using eLpNorm_reflectConj f ∞
  · simp [wnorm, wnorm', hp, distribution_reflectConj]

omit [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G] in
/-- The reversed-conjugate adjoint is conjugate-reflection of the original
convolution applied to the conjugate-reflected input.  The negation is inside
`K (-(n-m))` before reindexing; no translation or sign is silently dropped. -/
theorem convolution_adjointKernel_eq_reflectConj
    (K f : G → ℂ) (n : G) :
    convolution (adjointKernel K) f n =
      reflectConj (convolution K (reflectConj f)) n := by
  unfold convolution reflectConj adjointKernel
  rw [Complex.conj_tsum]
  simp_rw [map_mul, Complex.conj_conj]
  simpa only [Equiv.neg_apply, neg_neg, neg_add, sub_eq_add_neg] using
    ((Equiv.neg G).tsum_eq
      (fun m => conj (K (-(n - m))) * f m)).symm

/-- Strong type transports to the literal adjoint at the same exponent and
with exactly the same constant, on arbitrary countable lattice inputs. -/
theorem hasStrongType_adjointKernel_of_primal
    {K : G → ℂ} {p C : ℝ≥0∞}
    (hstrong : HasStrongType (convolution K) p p
      Measure.count Measure.count C) :
    HasStrongType (convolution (adjointKernel K)) p p
      Measure.count Measure.count C := by
  intro f hf
  have h := hstrong (reflectConj f) (memLp_reflectConj hf)
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  calc
    eLpNorm (convolution (adjointKernel K) f) p Measure.count =
        eLpNorm (reflectConj (convolution K (reflectConj f))) p Measure.count := by
      congr 1
      exact funext (convolution_adjointKernel_eq_reflectConj K f)
    _ = eLpNorm (convolution K (reflectConj f)) p Measure.count :=
      eLpNorm_reflectConj _ _
    _ ≤ C * eLpNorm (reflectConj f) p Measure.count := h.2
    _ = C * eLpNorm f p Measure.count := by rw [eLpNorm_reflectConj]

/-- Weak type also transports at the same exponent, without the previous
specialization to weak `(1,1)`. -/
theorem hasWeakType_adjointKernel_of_primal
    {K : G → ℂ} {p C : ℝ≥0∞}
    (hweak : HasWeakType (convolution K) p p
      Measure.count Measure.count C) :
    HasWeakType (convolution (adjointKernel K)) p p
      Measure.count Measure.count C := by
  intro f hf
  have h := hweak (reflectConj f) (memLp_reflectConj hf)
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  calc
    wnorm (convolution (adjointKernel K) f) p Measure.count =
        wnorm (reflectConj (convolution K (reflectConj f))) p Measure.count := by
      congr 1
      exact funext (convolution_adjointKernel_eq_reflectConj K f)
    _ = wnorm (convolution K (reflectConj f)) p Measure.count :=
      wnorm_reflectConj _ _
    _ ≤ C * eLpNorm (reflectConj f) p Measure.count := h.2
    _ = C * eLpNorm f p Measure.count := by rw [eLpNorm_reflectConj]

end CountingMeasure

end
end SquareIce.CountingMeasureAdjoint

namespace SquareIce.MassiveMultiplier

noncomputable section

open CountingMeasureAdjoint

/-- The generic conjugate-reflection theorem specializes to the exact root
`TwoIndex` convolution and `rawAdjointKernel`, with no change of definitions. -/
theorem hasStrongType_rawAdjointKernel_of_primal_same_p
    {K : TwoIndex → ℂ} {p C : ℝ≥0∞}
    (hstrong : HasStrongType (kernelConvolution K) p p
      Measure.count Measure.count C) :
    HasStrongType (kernelConvolution (rawAdjointKernel K)) p p
      Measure.count Measure.count C := by
  exact hasStrongType_adjointKernel_of_primal hstrong

/-- Weak transport on the exact root definitions, now at arbitrary `p`. -/
theorem hasWeakType_rawAdjointKernel_of_primal_same_p
    {K : TwoIndex → ℂ} {p C : ℝ≥0∞}
    (hweak : HasWeakType (kernelConvolution K) p p
      Measure.count Measure.count C) :
    HasWeakType (kernelConvolution (rawAdjointKernel K)) p p
      Measure.count Measure.count C := by
  exact hasWeakType_adjointKernel_of_primal hweak

/-- **Full finite-exponent mass-uniform estimate for the raw B2A2 adjoint.**
This is the same exponent-dependent constant as for the primal kernel.  In
particular it supplies the previously unpackaged range `2 < p < ∞` directly,
without another interpolation or dual-exponent calculation. -/
theorem hasStrongType_rawAdjointKernel_periodicB2A2_mass_uniform_all_finite
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    HasStrongType (kernelConvolution (rawAdjointKernel (periodicB2A2Kernel μ)))
      p p Measure.count Measure.count
      (periodicB2A2MassUniformStrongConstant p : ℝ≥0∞) := by
  exact hasStrongType_rawAdjointKernel_of_primal_same_p
    (hasStrongType_kernelConvolution_periodicB2A2_mass_uniform_all_finite hμ hp hpTop)

/-- A concrete high-exponent instance: strong `(4,4)` with the same explicit
mass-independent constant, not a fixed-cutoff or finite-support assertion. -/
theorem hasStrongType_rawAdjointKernel_periodicB2A2_mass_uniform_four
    {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (rawAdjointKernel (periodicB2A2Kernel μ)))
      4 4 Measure.count Measure.count
      (periodicB2A2MassUniformStrongConstant 4 : ℝ≥0∞) := by
  exact hasStrongType_rawAdjointKernel_periodicB2A2_mass_uniform_all_finite
    hμ (by norm_num) (by norm_num)

end
end SquareIce.MassiveMultiplier
