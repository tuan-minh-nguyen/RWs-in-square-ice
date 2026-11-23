import SquareIce.Analysis.B2A2TightHighStrong
import SquareIce.Analysis.B2A1FullRangeLp
import SquareIce.Analysis.B1A1RawL2

/-!
# Mass-uniform high companion for the literal B1A1 multiplier

The tight high symbol is the fixed smooth cutoff multiplied by the literal
period-one `b₁A₁/(μ+Λ)` coefficient.  It is the negative coordinate swap of
the B2A2 high symbol.  Exchange of frequency variables is implemented by
`twoIndexSwap`, with no invariance assumption on a stationary law.  Fourier
coefficients and raw counting-measure convolutions transport exactly, with
the same strong `(1,1)` constant.

The complementary low symbol is displayed explicitly as
`(1-cutoff) * periodicB1A1Coefficient`.  This file proves no weak endpoint
for that low piece, no full untruncated B1A1 weak endpoint, no phase
transference theorem, and no `eq:mul1`, `thm:main`, or `qip` statement.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier
namespace B1A1Transport

noncomputable section

open Transverse DiscreteMikhlin

set_option maxHeartbeats 800000

/-- The fixed tight-high cutoff is symmetric under coordinate exchange. -/
theorem b1A2TightHighCutoff_comm (x y : ℝ) :
    b1A2TightHighCutoff x y = b1A2TightHighCutoff y x := by
  apply congrArg (fun r : ℝ => (r : ℂ))
  unfold b1A2LowHighCutoffReal b1A2LowCutoffRho
  congr 1
  ring

/-- Literal B1A1 tight-high symbol in period-one coordinates. -/
def b1A1TightHighSymbol (μ : ℝ) (x y : ℝ) : ℂ :=
  b1A2TightHighCutoff x y * periodicB1A1Coefficient μ x y

/-- The exact complementary low symbol, with no Taylor or directional model. -/
def b1A1TightLowSymbol (μ : ℝ) (x y : ℝ) : ℂ :=
  (1 - b1A2TightHighCutoff x y) * periodicB1A1Coefficient μ x y

/-- High plus low is exactly the literal untruncated B1A1 coefficient. -/
theorem b1A1TightHighSymbol_add_low (μ x y : ℝ) :
    b1A1TightHighSymbol μ x y + b1A1TightLowSymbol μ x y =
      periodicB1A1Coefficient μ x y := by
  unfold b1A1TightHighSymbol b1A1TightLowSymbol
  ring

/-- Literal B1A1 high is the negative coordinate swap of literal B2A2 high. -/
theorem b1A1TightHighSymbol_eq_neg_swap_b2A2 (μ x y : ℝ) :
    b1A1TightHighSymbol μ x y = -b2A2TightHighSymbol μ y x := by
  unfold b1A1TightHighSymbol b2A2TightHighSymbol
  rw [b1A2TightHighCutoff_comm y x, periodicB2A2Coefficient_eq_neg_swap]
  ring

lemma contDiff_b1A1TightHighSymbol {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A1TightHighSymbol μ)) :=
  contDiff_b1A2TightHighCutoff.mul (contDiff_periodicB1A1Coefficient hμ)

/-- The actual B1A1 high symbol is mass-uniformly bounded by one. -/
theorem norm_b1A1TightHighSymbol_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A1TightHighSymbol μ x y‖ ≤ 1 := by
  rw [b1A1TightHighSymbol, norm_mul]
  calc
    ‖b1A2TightHighCutoff x y‖ * ‖periodicB1A1Coefficient μ x y‖ ≤ 1 * 1 :=
      mul_le_mul (norm_b1A2TightHighCutoff_le_one x y)
        (norm_firstMassiveSymbol_le_one hμ _ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma norm_one_sub_b1A2TightHighCutoff_le_one (x y : ℝ) :
    ‖1 - b1A2TightHighCutoff x y‖ ≤ 1 := by
  have hr0 : 0 ≤ b1A2LowHighCutoffReal x y := Real.smoothTransition.nonneg _
  have hr1 : b1A2LowHighCutoffReal x y ≤ 1 := Real.smoothTransition.le_one _
  change ‖(1 : ℂ) - (b1A2LowHighCutoffReal x y : ℂ)‖ ≤ 1
  rw [show (1 : ℂ) - (b1A2LowHighCutoffReal x y : ℂ) =
    ((1 - b1A2LowHighCutoffReal x y : ℝ) : ℂ) by simp]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr1)]
  exact sub_le_self _ hr0

/-- The exact low remainder also has a mass-uniform pointwise bound; this
is not an assertion of its missing weak `(1,1)` endpoint. -/
theorem norm_b1A1TightLowSymbol_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A1TightLowSymbol μ x y‖ ≤ 1 := by
  rw [b1A1TightLowSymbol, norm_mul]
  calc
    ‖1 - b1A2TightHighCutoff x y‖ * ‖periodicB1A1Coefficient μ x y‖ ≤ 1 * 1 :=
      mul_le_mul (norm_one_sub_b1A2TightHighCutoff_le_one x y)
        (norm_firstMassiveSymbol_le_one hμ _ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Exact negative-swap law for the actual B1A1 high Fourier coefficients. -/
theorem periodicKernel2_b1A1TightHighSymbol_eq_neg_swap {μ : ℝ} (hμ : 0 < μ)
    (k : TwoIndex) :
    periodicKernel2 (b1A1TightHighSymbol μ) k =
      -periodicKernel2 (b2A2TightHighSymbol μ) (twoIndexSwap k) := by
  rw [show b1A1TightHighSymbol μ = (fun x y => -b2A2TightHighSymbol μ y x) from
    funext fun x => funext fun y => b1A1TightHighSymbol_eq_neg_swap_b2A2 μ x y]
  rw [periodicKernel2_neg]
  exact congrArg Neg.neg
    (periodicKernel2_swapped_eq (contDiff_b2A2TightHighSymbol hμ).continuous k)

/-- Quantitative absolute summability for the literal B1A1 high kernel. -/
theorem summable_periodicKernel2_b1A1TightHighSymbol_and_tsum_le {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (b1A1TightHighSymbol μ)) ∧
      (∑' n : TwoIndex, ‖periodicKernel2 (b1A1TightHighSymbol μ) n‖) ≤
        b2A2TightHighL1Bound := by
  obtain ⟨hsum, hbound⟩ := summable_periodicKernel2_b2A2TightHighSymbol_and_tsum_le hμ
  constructor
  · rw [show periodicKernel2 (b1A1TightHighSymbol μ) =
        (fun k => -periodicKernel2 (b2A2TightHighSymbol μ) (twoIndexSwap k)) from
      funext fun k => periodicKernel2_b1A1TightHighSymbol_eq_neg_swap hμ k]
    exact hsum.neg.comp_injective twoIndexSwapEquiv.injective
  · calc
      (∑' n : TwoIndex, ‖periodicKernel2 (b1A1TightHighSymbol μ) n‖) =
          ∑' n : TwoIndex, ‖periodicKernel2 (b2A2TightHighSymbol μ) (twoIndexSwap n)‖ := by
        apply tsum_congr
        intro n
        rw [periodicKernel2_b1A1TightHighSymbol_eq_neg_swap hμ, norm_neg]
      _ = ∑' n : TwoIndex, ‖periodicKernel2 (b2A2TightHighSymbol μ) n‖ := by
        simpa only [twoIndexSwapEquiv_apply] using
          twoIndexSwapEquiv.tsum_eq (fun n => ‖periodicKernel2 (b2A2TightHighSymbol μ) n‖)
      _ ≤ b2A2TightHighL1Bound := hbound

/-- Raw B1A1 high convolution is the negative swap of raw B2A2 high
convolution.  No summability or finite-support premise is imposed on `f`. -/
theorem kernelConvolution_b1A1TightHighSymbol_eq_neg_swap {μ : ℝ} (hμ : 0 < μ)
    (f : TwoIndex → ℂ) (n : TwoIndex) :
    kernelConvolution (periodicKernel2 (b1A1TightHighSymbol μ)) f n =
      -kernelConvolution (periodicKernel2 (b2A2TightHighSymbol μ))
        (f ∘ twoIndexSwap) (twoIndexSwap n) := by
  unfold kernelConvolution
  rw [← tsum_neg]
  simp_rw [periodicKernel2_b1A1TightHighSymbol_eq_neg_swap hμ, neg_mul]
  simpa only [twoIndexSwapEquiv_apply, Function.comp_apply, twoIndexSwap_sub,
    twoIndexSwap_twoIndexSwap] using
    twoIndexSwapEquiv.tsum_eq (fun m =>
      -(periodicKernel2 (b2A2TightHighSymbol μ) (twoIndexSwap n - m) *
        f (twoIndexSwap m)))

/-- Every raw strong `(p,p)` estimate transports from B2A2 high to B1A1 high
with exactly the same constant. -/
theorem hasStrongType_kernelConvolution_b1A1TightHighSymbol_of_b2A2
    {μ : ℝ} (hμ : 0 < μ) {p C : ℝ≥0∞}
    (hstrong : HasStrongType
      (kernelConvolution (periodicKernel2 (b2A2TightHighSymbol μ))) p p
      Measure.count Measure.count C) :
    HasStrongType (kernelConvolution (periodicKernel2 (b1A1TightHighSymbol μ))) p p
      Measure.count Measure.count C := by
  intro f hf
  have hfSwap : MemLp (f ∘ twoIndexSwap) p Measure.count := memLp_comp_twoIndexSwap hf
  have h := hstrong (f ∘ twoIndexSwap) hfSwap
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hconv : kernelConvolution (periodicKernel2 (b1A1TightHighSymbol μ)) f =
      -(kernelConvolution (periodicKernel2 (b2A2TightHighSymbol μ))
        (f ∘ twoIndexSwap) ∘ twoIndexSwap) := by
    funext n
    exact kernelConvolution_b1A1TightHighSymbol_eq_neg_swap hμ f n
  rw [hconv, eLpNorm_neg]
  calc
    eLpNorm (kernelConvolution (periodicKernel2 (b2A2TightHighSymbol μ))
        (f ∘ twoIndexSwap) ∘ twoIndexSwap) p Measure.count =
        eLpNorm (kernelConvolution (periodicKernel2 (b2A2TightHighSymbol μ))
          (f ∘ twoIndexSwap)) p Measure.count :=
      eLpNorm_comp_measurePreserving h.1 measurePreserving_twoIndexSwap_count
    _ ≤ C * eLpNorm (f ∘ twoIndexSwap) p Measure.count := h.2
    _ = C * eLpNorm f p Measure.count := by rw [eLpNorm_comp_twoIndexSwap]

/-- Mass-uniform strong `(1,1)` estimate for the actual B1A1 high kernel. -/
theorem hasStrongType_one_one_b1A1TightHighSymbol {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (periodicKernel2 (b1A1TightHighSymbol μ)))
      1 1 Measure.count Measure.count (ENNReal.ofReal b2A2TightHighL1Bound) :=
  hasStrongType_kernelConvolution_b1A1TightHighSymbol_of_b2A2 hμ
    (hasStrongType_one_one_b2A2TightHighSymbol hμ)

end
end B1A1Transport
end SquareIce.MassiveMultiplier
