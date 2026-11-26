import SquareIce.Analysis.SingularSheetRawWienerObstruction
import SquareIce.Analysis.SingularSheetRawConvolution

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Non-summable singular-sheet approximants

Adding a summable kernel to the untruncated reciprocal sheet never makes it
summable. The corresponding raw operator is the singular sheet operator plus
the summable convolution. It has a literal pointwise convolution formula on
all raw `L²` inputs, and its defect from the singular sheet is exactly the
summable perturbation.

No such operator belongs to the image of the summable raw-convolution
construction: otherwise subtraction would represent the singular sheet by a
summable kernel, contradicting the sharp `π` obstruction. Nevertheless the
coset contains explicit sequences converging in operator norm to the singular
sheet. This separates non-summability from the Wiener jump obstruction; it
does not identify any augmented phase-action limit.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetNonSummableApproximation

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawStrongApproximation
open DiscreteMikhlin.SingularSheetRawBridge
open DiscreteMikhlin.SingularSheetRawWienerObstruction
open DiscreteMikhlin.SingularSheetRawConvolution
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated

noncomputable section

set_option maxHeartbeats 800000

/-- The non-summable singular sheet with a summable perturbation. -/
def singularWienerKernel (K : TwoIndex → ℂ) : TwoIndex → ℂ :=
  reciprocalSheetKernel + K

/-- The associated raw operator, with the same summable perturbation. -/
def singularWienerOperator (K : TwoIndex → ℂ) : RawLp 2 →L[ℂ] RawLp 2 :=
  rawSingularGlobalSheetOperator + rawConvolutionOperator 2 K

private lemma rawConvolutionOperator_sub' {K L : TwoIndex → ℂ}
    (hK : Summable K) (hL : Summable L) :
    rawConvolutionOperator 2 (K - L) =
      rawConvolutionOperator 2 K - rawConvolutionOperator 2 L := by
  unfold rawConvolutionOperator
  rw [← (summable_rawConvolutionOperator_terms 2 hK).tsum_sub
    (summable_rawConvolutionOperator_terms 2 hL)]
  apply tsum_congr
  intro z
  exact sub_smul (K z) (L z) _

private lemma rawConvolutionOperator_smul' (c : ℂ) (K : TwoIndex → ℂ) :
    rawConvolutionOperator 2 (c • K) = c • rawConvolutionOperator 2 K := by
  change (∑' z, (c * K z) • (rawTranslateLp 2 z).toContinuousLinearMap) =
    c • ∑' z, K z • (rawTranslateLp 2 z).toContinuousLinearMap
  rw [← tsum_const_smul'']
  apply tsum_congr
  intro z
  rw [mul_smul]

/-- Adding a summable kernel cannot cancel the harmonic sheet tail. -/
theorem not_summable_singularWienerKernel {K : TwoIndex → ℂ} (hK : Summable K) :
    ¬ Summable (singularWienerKernel K) := by
  intro h
  apply not_summable_reciprocalSheetKernel
  simpa [singularWienerKernel] using h.sub hK

/-- The products coming from a summable perturbation are summable against every
raw `L²` input at every output site. -/
theorem summable_singularWiener_perturbation {K : TwoIndex → ℂ} (hK : Summable K)
    (v : RawLp 2) (n : TwoIndex) :
    Summable (fun m : TwoIndex => K (n - m) * v m) := by
  apply summable_kernelConvolution_terms_of_bound hK (B := ‖rawToSheet v‖)
  intro m
  exact lp.norm_apply_le_norm (by norm_num) (rawToSheet v) m

/-- All singular-perturbed convolution products are absolutely summable. -/
theorem summable_norm_singularWienerKernel_convolution {K : TwoIndex → ℂ}
    (hK : Summable K) (v : RawLp 2) (n : TwoIndex) :
    Summable (fun m : TwoIndex => ‖singularWienerKernel K (n - m) * v m‖) := by
  apply Summable.of_norm_bounded
    ((summable_norm_rawReciprocalSheetConvolution v n).add
      (summable_singularWiener_perturbation hK v n).norm)
  intro m
  simp only [singularWienerKernel, Pi.add_apply, add_mul, norm_add_le, norm_norm]

/-- `singularWienerOperator` is the literal non-summable kernel convolution on
every raw `L²` input, not merely on finite-support vectors. -/
theorem singularWienerOperator_eq_kernelConvolution {K : TwoIndex → ℂ}
    (hK : Summable K) (v : RawLp 2) (n : TwoIndex) :
    singularWienerOperator K v n =
      kernelConvolution (singularWienerKernel K) (fun m => v m) n := by
  have hadd := Measure.ae_count_iff.mp
    (Lp.coeFn_add (rawSingularGlobalSheetOperator v)
      (rawConvolutionOperator 2 K v)) n
  have hrep := Measure.ae_count_iff.mp
    (coeFn_rawConvolutionOperator 2 hK v) n
  rw [singularWienerOperator, add_apply, hadd, Pi.add_apply,
    rawSingularGlobalSheetOperator_eq_kernelConvolution, hrep]
  unfold kernelConvolution singularWienerKernel
  simp only [Pi.add_apply, add_mul]
  exact ((summable_rawReciprocalSheetConvolution v n).tsum_add
    (summable_singularWiener_perturbation hK v n)).symm

/-- The operator defect is exactly the summable perturbation. -/
theorem singularWienerOperator_sub_rawSingular (K : TwoIndex → ℂ) :
    singularWienerOperator K - rawSingularGlobalSheetOperator =
      rawConvolutionOperator 2 K := by
  unfold singularWienerOperator
  abel

/-- The norm defect is exactly the norm of the summable perturbation. -/
theorem norm_singularWienerOperator_sub_rawSingular (K : TwoIndex → ℂ) :
    ‖singularWienerOperator K - rawSingularGlobalSheetOperator‖ =
      ‖rawConvolutionOperator 2 K‖ := by
  rw [singularWienerOperator_sub_rawSingular]

/-- **Coset exclusion.** No singular-sheet/Wiener perturbation whatsoever is in
the image of the absolutely summable raw-convolution construction. -/
theorem not_exists_summable_rawConvolution_eq_singularWienerOperator
    {K : TwoIndex → ℂ} (hK : Summable K) :
    ¬ ∃ (L : TwoIndex → ℂ) (_hL : Summable L),
      singularWienerOperator K = rawConvolutionOperator 2 L := by
  rintro ⟨L, hL, heq⟩
  have hzero : rawConvolutionOperator 2 (L - K) -
      rawSingularGlobalSheetOperator = 0 := by
    rw [rawConvolutionOperator_sub' hL hK]
    rw [← heq]
    unfold singularWienerOperator
    abel
  have hp : Real.pi ≤ ‖rawConvolutionOperator 2 (L - K) -
      rawSingularGlobalSheetOperator‖ :=
    pi_le_norm_rawConvolution_sub_rawSingular (hL.sub hK)
  rw [hzero, norm_zero] at hp
  linarith [Real.pi_pos]

/-- Convergence of the summable perturbations to zero gives genuine operator-
norm convergence of their non-summable singular-sheet companions. -/
theorem tendsto_singularWienerOperator (K : ℕ → TwoIndex → ℂ)
    (hzero : Tendsto (fun n => rawConvolutionOperator 2 (K n)) atTop (𝓝 0)) :
    Tendsto (fun n => singularWienerOperator (K n)) atTop
      (𝓝 rawSingularGlobalSheetOperator) := by
  have h := (tendsto_const_nhds (x := rawSingularGlobalSheetOperator)).add hzero
  simpa [singularWienerOperator] using h

/-- The real inverse scale `1/(N+1)`, viewed as a complex coefficient. -/
def cutoffScale (N : ℕ) : ℂ := (((1 / ((N : ℝ) + 1) : ℝ)) : ℂ)

/-- A nonzero finite cutoff diluted by `1/(N+1)`. -/
def scaledCutoffOneKernel (N : ℕ) : TwoIndex → ℂ :=
  cutoffScale N • truncatedSheetKernel 1

/-- Every diluted cutoff itself is absolutely summable. -/
theorem summable_scaledCutoffOneKernel (N : ℕ) :
    Summable (scaledCutoffOneKernel N) :=
  (summable_truncatedSheetKernel 1).const_smul (cutoffScale N)

/-- Its raw operator is the same scalar multiple of the cutoff operator. -/
theorem rawConvolutionOperator_scaledCutoffOneKernel (N : ℕ) :
    rawConvolutionOperator 2 (scaledCutoffOneKernel N) =
      cutoffScale N • rawConvolutionOperator 2 (truncatedSheetKernel 1) :=
  rawConvolutionOperator_smul' _ _

/-- The scalar cutoff scales tend to zero in `ℂ`. -/
theorem tendsto_cutoffScale : Tendsto cutoffScale atTop (𝓝 0) := by
  have hr := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  change Tendsto (fun N : ℕ => (((1 / ((N : ℝ) + 1) : ℝ)) : ℂ)) atTop
    (𝓝 ((0 : ℝ) : ℂ))
  apply hc.congr'
  filter_upwards with N
  rfl

/-- The diluted finite-cutoff operators tend to zero in genuine raw `L²`
operator norm. -/
theorem tendsto_rawConvolutionOperator_scaledCutoffOneKernel :
    Tendsto (fun N => rawConvolutionOperator 2 (scaledCutoffOneKernel N)) atTop
      (𝓝 0) := by
  have h := tendsto_cutoffScale.smul_const
    (rawConvolutionOperator 2 (truncatedSheetKernel 1))
  simp only [zero_smul] at h
  apply h.congr'
  filter_upwards with N
  exact (rawConvolutionOperator_scaledCutoffOneKernel N).symm

/-- The Young error bound with the exact norm of the diluted cutoff's raw
`ℓ¹` mass retained on the right. -/
theorem norm_rawConvolutionOperator_scaledCutoffOneKernel_le (N : ℕ) :
    ‖rawConvolutionOperator 2 (scaledCutoffOneKernel N)‖ ≤
      ‖cutoffScale N‖ * ∑' z : TwoIndex, ‖truncatedSheetKernel 1 z‖ := by
  rw [rawConvolutionOperator_scaledCutoffOneKernel, norm_smul]
  exact mul_le_mul_of_nonneg_left
    (norm_rawConvolutionOperator_le 2 (summable_truncatedSheetKernel 1))
    (norm_nonneg _)

/-- **A norm-convergent sequence outside the summable Wiener image.** Every
kernel is non-summable, while the operators converge to the actual raw singular
sheet in operator norm. -/
theorem tendsto_singularWienerOperator_scaledCutoffOneKernel :
    Tendsto (fun N => singularWienerOperator (scaledCutoffOneKernel N)) atTop
      (𝓝 rawSingularGlobalSheetOperator) :=
  tendsto_singularWienerOperator _ tendsto_rawConvolutionOperator_scaledCutoffOneKernel

/-- Each member of the explicit approximating sequence is excluded from the
summable raw-convolution image. -/
theorem not_exists_summable_rawConvolution_eq_scaledCutoffOneKernel (N : ℕ) :
    ¬ ∃ (L : TwoIndex → ℂ) (_hL : Summable L),
      singularWienerOperator (scaledCutoffOneKernel N) =
        rawConvolutionOperator 2 L :=
  not_exists_summable_rawConvolution_eq_singularWienerOperator
    (summable_scaledCutoffOneKernel N)

end

end DiscreteMikhlin.SingularSheetNonSummableApproximation
