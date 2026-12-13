import SquareIce.Analysis.Multipliers.LowFrequency.LowModelScaledEndpoint
import SquareIce.Analysis.Multipliers.FirstFamilyDualKernel

/-!
# Actual weak `(1,1)` endpoint of the reversed-conjugate kernel

The involution `signedReflection f n = conj (f (-n))` preserves every
counting-measure `Lᵖ` seminorm and the weak `L¹` distribution formula.  For a
raw convolution with adjoint kernel `K*(k) = conj(K(-k))`, reindexing the sum
by `m ↦ -m` proves `T K* f = R (T K (R f))`.  Consequently the actual weak
`(1,1)` endpoint of the literal massive `b₁A₂` convolution transports to its
adjoint with exactly the same ENNReal constant.

No interpolation, duality estimate, cap, or new weak-endpoint hypothesis is
used.  This is a result for raw convolution on `TwoIndex` with
`Measure.count`, not a proof of `lem:mult`, `eq:mul1`, or a main `Lᵖ` theorem.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal
open Filter MeasureTheory Set Complex

namespace SquareIce.MassiveMultiplier

noncomputable section

set_option maxHeartbeats 800000

/-- Signed spatial reflection, including the complex conjugation needed for
an adjoint kernel. -/
def signedReflection (f : TwoIndex → ℂ) (n : TwoIndex) : ℂ :=
  conj (f (-n))

@[simp] lemma signedReflection_apply (f : TwoIndex → ℂ) (n : TwoIndex) :
    signedReflection f n = conj (f (-n)) := rfl

@[simp] lemma signedReflection_signedReflection (f : TwoIndex → ℂ) :
    signedReflection (signedReflection f) = f := by
  funext n
  simp [signedReflection]

/-- Negation preserves counting measure on the two-dimensional integer
lattice.  The image argument is deliberately stated for arbitrary sets; no
measurability of the input function is needed. -/
lemma measurePreserving_neg_twoIndex_count :
    MeasurePreserving (fun n : TwoIndex => -n) Measure.count Measure.count := by
  refine ⟨measurable_of_countable _, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_of_countable _) hs]
  calc
    Measure.count ((fun n : TwoIndex => -n) ⁻¹' s) =
        Measure.count ((fun n : TwoIndex => -n) ''
          ((fun n : TwoIndex => -n) ⁻¹' s)) :=
      (Measure.count_injective_image neg_injective _).symm
    _ = Measure.count s := by rw [Set.image_preimage_eq s neg_surjective]

/-- Every counting-measure `eLpNorm`, including `∞`, is exactly preserved by
signed reflection. -/
lemma eLpNorm_signedReflection (f : TwoIndex → ℂ) (p : ℝ≥0∞) :
    eLpNorm (signedReflection f) p Measure.count = eLpNorm f p Measure.count := by
  change eLpNorm (conj (f ∘ (fun n : TwoIndex => -n))) p Measure.count = _
  rw [eLpNorm_conj]
  exact eLpNorm_comp_measurePreserving
    (measurable_of_countable f).aestronglyMeasurable
    measurePreserving_neg_twoIndex_count

/-- The reflected input belongs to precisely the same counting-measure `Lᵖ`
class, not merely to a finite-support subclass. -/
lemma memLp_signedReflection {f : TwoIndex → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p Measure.count) : MemLp (signedReflection f) p Measure.count := by
  have hcomp := hf.comp_measurePreserving measurePreserving_neg_twoIndex_count
  change MemLp (conj (f ∘ (fun n : TwoIndex => -n))) p Measure.count
  exact hcomp.star

/-- Signed reflection preserves every distribution level on counting measure.
The identity is the actual superlevel-set measure, not a bound after taking
`toReal`. -/
lemma distribution_signedReflection (f : TwoIndex → ℂ) (t : ℝ≥0∞) :
    distribution (signedReflection f) t Measure.count = distribution f t Measure.count := by
  unfold distribution signedReflection
  have hset : {n : TwoIndex | t < ‖conj (f (-n))‖ₑ} =
      (fun n : TwoIndex => -n) '' {n : TwoIndex | t < ‖f n‖ₑ} := by
    ext n
    constructor
    · intro hn
      refine ⟨-n, ?_, neg_neg n⟩
      simpa using hn
    · rintro ⟨m, hm, rfl⟩
      simpa using hm
  rw [hset, Measure.count_injective_image neg_injective]

/-- Exact weak `L¹` norm invariance, through the distribution supremum. -/
lemma wnorm_one_signedReflection (f : TwoIndex → ℂ) :
    wnorm (signedReflection f) 1 Measure.count = wnorm f 1 Measure.count := by
  simp [wnorm, wnorm', distribution_signedReflection]

/-- The literal reversed-conjugate adjoint convolution is obtained by signed
reflection of both the input and output.  In particular, the kernel argument
on the left is `-(n-m)`, not `k` substituted in the wrong index. -/
lemma kernelConvolution_massiveAdjoint_eq_signedReflection (μ : ℝ)
    (f : TwoIndex → ℂ) (n : TwoIndex) :
    kernelConvolution (massiveAdjointB1A2Kernel μ) f n =
      signedReflection (kernelConvolution (massiveB1A2Kernel μ) (signedReflection f)) n := by
  unfold kernelConvolution signedReflection massiveAdjointB1A2Kernel
  rw [Complex.conj_tsum]
  simp_rw [map_mul, Complex.conj_conj]
  simpa only [Equiv.neg_apply, neg_neg, neg_add, sub_eq_add_neg] using
    ((Equiv.neg TwoIndex).tsum_eq
      (fun m => conj (massiveB1A2Kernel μ (-(n - m))) * f m)).symm

/-- Transport a primal weak `(1,1)` estimate to the literal adjoint kernel,
with no change of constant. -/
theorem hasWeakType_one_one_kernelConvolution_massiveAdjointB1A2_of_primal
    {μ : ℝ} {C : ℝ≥0∞}
    (hweak : HasWeakType (kernelConvolution (massiveB1A2Kernel μ)) 1 1
      Measure.count Measure.count C) :
    HasWeakType (kernelConvolution (massiveAdjointB1A2Kernel μ)) 1 1
      Measure.count Measure.count C := by
  intro f hf
  have h := hweak (signedReflection f) (memLp_signedReflection hf)
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  calc
    wnorm (kernelConvolution (massiveAdjointB1A2Kernel μ) f) 1 Measure.count =
        wnorm (signedReflection
          (kernelConvolution (massiveB1A2Kernel μ) (signedReflection f)))
          1 Measure.count := by
      congr 1
      exact funext (kernelConvolution_massiveAdjoint_eq_signedReflection μ f)
    _ = wnorm (kernelConvolution (massiveB1A2Kernel μ) (signedReflection f))
          1 Measure.count := wnorm_one_signedReflection _
    _ ≤ C * eLpNorm (signedReflection f) 1 Measure.count := h.2
    _ = C * eLpNorm f 1 Measure.count := by rw [eLpNorm_signedReflection]

/-- Weak `(1,1)` estimate for the adjoint of the massive `b₁A₂` operator
with an explicit constant independent of the mass. -/
theorem hasWeakType_one_one_massiveAdjointB1A2_actual {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (massiveAdjointB1A2Kernel μ)) 1 1
      Measure.count Measure.count
      (b1A2LowEndpointConstant (ENNReal.ofReal b1A2TightHighL1Bound)
        b1A2LowModelZeroWeakConstant (2 * b1A2LowModelZeroWeakConstant)
        b1A2LowModelZeroWeakConstant (ENNReal.ofReal b1A2LowPhaseL1Bound)
        (ENNReal.ofReal (b1A2LowDenominatorL1Bound
          b1A2LowDenominatorSecondDerivativeBound
          b1A2LowDenominatorSecondDerivativeBound
          b1A2LowDenominatorSecondDerivativeBound))) :=
  hasWeakType_one_one_kernelConvolution_massiveAdjointB1A2_of_primal
    (hasWeakType_one_one_massiveB1A2_actual hμ)

/-- Finiteness of the nested five-splitting expression whenever all six inputs
are finite. -/
lemma b1A2LowEndpointConstant_ne_top {cH c0 cX cY cP cD : ℝ≥0∞}
    (hH : cH ≠ ∞) (h0 : c0 ≠ ∞) (hX : cX ≠ ∞) (hY : cY ≠ ∞)
    (hP : cP ≠ ∞) (hD : cD ≠ ∞) :
    b1A2LowEndpointConstant cH c0 cX cY cP cD ≠ ∞ := by
  unfold b1A2LowEndpointConstant
  finiteness

/-- The common primal/adjoint endpoint constant is genuinely finite; no use
of `ENNReal.toReal` can conceal an infinite constant. -/
theorem b1A2MassiveAdjointWeakConstant_ne_top :
    b1A2LowEndpointConstant (ENNReal.ofReal b1A2TightHighL1Bound)
      b1A2LowModelZeroWeakConstant (2 * b1A2LowModelZeroWeakConstant)
      b1A2LowModelZeroWeakConstant (ENNReal.ofReal b1A2LowPhaseL1Bound)
      (ENNReal.ofReal (b1A2LowDenominatorL1Bound
        b1A2LowDenominatorSecondDerivativeBound
        b1A2LowDenominatorSecondDerivativeBound
        b1A2LowDenominatorSecondDerivativeBound)) ≠ ∞ := by
  apply b1A2LowEndpointConstant_ne_top
  · finiteness
  · exact b1A2LowModelZeroWeakConstant_ne_top
  · exact ENNReal.mul_ne_top (by norm_num) b1A2LowModelZeroWeakConstant_ne_top
  · exact b1A2LowModelZeroWeakConstant_ne_top
  · finiteness
  · finiteness

end

end SquareIce.MassiveMultiplier
