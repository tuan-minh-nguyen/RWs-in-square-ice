import SquareIce.Analysis.Multipliers.LowFrequency.B2A2LowEndpoint
import SquareIce.Analysis.Multipliers.B1A1RawL2
import SquareIce.Analysis.Multipliers.B2A1FullRangeLp

/-!
# Mass-uniform raw weak `(1,1)` endpoint for the literal `b₁A₁` channel

The full period-one B1A1 symbol is the negative coordinate swap of the full
B2A2 symbol. This identity is used before any high/low decomposition. It
induces an exact negative swap of the literal Fourier kernels and of raw
convolution on `TwoIndex`. Coordinate exchange preserves counting measure,
including every weak-`L¹` distribution level, so the verified raw B2A2
weak-(1,1) estimate transports to B1A1 with exactly the same constant.

This is an estimate for the untruncated raw counting-measure convolution. It
does not assert a phase/action-space bound, an `Lᵖ` estimate away from the weak
`(1,1)` endpoint, or any invariance of a stationary probability law.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin

set_option maxHeartbeats 800000

/-- The full B1A1 coefficient is the negative swap of the full B2A2
coefficient. No high-frequency cutoff occurs in this identity. -/
theorem periodicB1A1Coefficient_eq_neg_swap_b2A2 (μ x y : ℝ) :
    periodicB1A1Coefficient μ x y = -periodicB2A2Coefficient μ y x := by
  rw [periodicB2A2Coefficient_eq_neg_swap]
  simp

/-- The literal untruncated raw B1A1 Fourier kernel is the negative coordinate
swap of the literal untruncated raw B2A2 Fourier kernel. -/
theorem massiveB1A1Kernel_eq_neg_swap_periodicB2A2 {μ : ℝ} (hμ : 0 < μ)
    (k : TwoIndex) :
    massiveB1A1Kernel μ k = -periodicB2A2Kernel μ (twoIndexSwap k) := by
  rw [massiveB1A1Kernel_eq_periodicKernel2 hμ,
    periodicB2A2Kernel_eq_periodicKernel2 hμ]
  rw [show periodicB1A1Coefficient μ =
      (fun x y => -periodicB2A2Coefficient μ y x) from
    funext fun x => funext fun y => periodicB1A1Coefficient_eq_neg_swap_b2A2 μ x y]
  rw [periodicKernel2_neg]
  exact congrArg Neg.neg
    (periodicKernel2_swapped_eq (contDiff_periodicB2A2Coefficient hμ).continuous k)

/-- Exact raw convolution transport for all functions, with no summability,
finite-support, or stationary-law hypothesis. -/
theorem kernelConvolution_massiveB1A1_eq_neg_swap_periodicB2A2 {μ : ℝ}
    (hμ : 0 < μ) (f : TwoIndex → ℂ) (n : TwoIndex) :
    kernelConvolution (massiveB1A1Kernel μ) f n =
      -kernelConvolution (periodicB2A2Kernel μ)
        (f ∘ twoIndexSwap) (twoIndexSwap n) := by
  unfold kernelConvolution
  rw [← tsum_neg]
  simp_rw [massiveB1A1Kernel_eq_neg_swap_periodicB2A2 hμ, neg_mul]
  simpa only [twoIndexSwapEquiv_apply, Function.comp_apply, twoIndexSwap_sub,
    twoIndexSwap_twoIndexSwap] using
    twoIndexSwapEquiv.tsum_eq (fun m =>
      -(periodicB2A2Kernel μ (twoIndexSwap n - m) * f (twoIndexSwap m)))

/-- Negative coordinate exchange preserves every literal counting-measure
superlevel-set measure. -/
lemma distribution_neg_comp_twoIndexSwap (f : TwoIndex → ℂ) (t : ℝ≥0∞) :
    distribution (fun n => -f (twoIndexSwap n)) t Measure.count =
      distribution f t Measure.count := by
  unfold distribution
  have hset : {n : TwoIndex | t < ‖-f (twoIndexSwap n)‖ₑ} =
      twoIndexSwap '' {n : TwoIndex | t < ‖f n‖ₑ} := by
    ext n
    constructor
    · intro hn
      refine ⟨twoIndexSwap n, ?_, twoIndexSwap_twoIndexSwap n⟩
      simpa using hn
    · rintro ⟨m, hm, rfl⟩
      simpa using hm
  rw [hset]
  exact Measure.count_injective_image (f := twoIndexSwap)
    twoIndexSwapEquiv.injective _

/-- Exact weak-`L¹` norm invariance under negative coordinate exchange. -/
lemma wnorm_one_neg_comp_twoIndexSwap (f : TwoIndex → ℂ) :
    wnorm (fun n => -f (twoIndexSwap n)) 1 Measure.count =
      wnorm f 1 Measure.count := by
  simp [wnorm, wnorm', distribution_neg_comp_twoIndexSwap]

/-- Transport an arbitrary raw weak-(1,1) estimate from full B2A2 to full
B1A1, with no change of constant. -/
theorem hasWeakType_one_one_massiveB1A1Kernel_of_periodicB2A2 {μ : ℝ}
    (hμ : 0 < μ) {C : ℝ≥0∞}
    (hweak : HasWeakType (kernelConvolution (periodicB2A2Kernel μ)) 1 1
      Measure.count Measure.count C) :
    HasWeakType (kernelConvolution (massiveB1A1Kernel μ)) 1 1
      Measure.count Measure.count C := by
  intro f hf
  have h := hweak (f ∘ twoIndexSwap) (memLp_comp_twoIndexSwap hf)
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hconv : kernelConvolution (massiveB1A1Kernel μ) f =
      fun n => -kernelConvolution (periodicB2A2Kernel μ)
        (f ∘ twoIndexSwap) (twoIndexSwap n) := by
    funext n
    exact kernelConvolution_massiveB1A1_eq_neg_swap_periodicB2A2 hμ f n
  rw [hconv, wnorm_one_neg_comp_twoIndexSwap]
  calc
    wnorm (kernelConvolution (periodicB2A2Kernel μ) (f ∘ twoIndexSwap))
        1 Measure.count ≤ C * eLpNorm (f ∘ twoIndexSwap) 1 Measure.count := h.2
    _ = C * eLpNorm f 1 Measure.count := by rw [eLpNorm_comp_twoIndexSwap]

/-- **Mass-uniform raw weak-(1,1) endpoint for full untruncated B1A1.**
The finite explicit constant is exactly the verified B2A2 full-kernel
constant. -/
theorem hasWeakType_one_one_massiveB1A1Kernel_mass_uniform {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (massiveB1A1Kernel μ)) 1 1
      Measure.count Measure.count
      (2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant)) :=
  hasWeakType_one_one_massiveB1A1Kernel_of_periodicB2A2 hμ
    (hasWeakType_one_one_periodicB2A2Kernel_mass_uniform hμ)

/-- The mass-independent B1A1 weak constant is finite. -/
lemma massiveB1A1WeakConstant_ne_top :
    2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant) ≠
      (∞ : ℝ≥0∞) :=
  periodicB2A2WeakConstant_ne_top

end
end SquareIce.MassiveMultiplier
