import SquareIce.Analysis.SingularSheetNonSummableApproximation
import SquareIce.Analysis.SingularSheetRawPhaseDictionary
import SquareIce.InfiniteVolume.PhaseNormClosureTransference

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The non-summable singular coset and the phase-norm closure interface

Every operator `S + T_K` with summable `K` is at distance exactly `π` from
operators arising from summable raw convolution kernels.  Thus no individual
member of the non-summable affine approximation family can itself be supplied
as the limiting raw operator to the summable-kernel phase-norm closure theorem.

The scaled finite cutoff nevertheless has an exact representation on the
literal augmented action and converges to zero in phase operator norm.  This
controls precisely the summable perturbation.  It does not construct a phase
operator for the remaining singular sheet or for any full coset member.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetPhaseClosureObstruction

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawStrongApproximation
open DiscreteMikhlin.SingularSheetRawWienerObstruction
open DiscreteMikhlin.SingularSheetRawPhaseDictionary
open DiscreteMikhlin.SingularSheetNonSummableApproximation
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedL2
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference
open SquareIce.InfiniteVolume.PhaseAugmented.NormClosureTransference

noncomputable section

local instance fact_one_le_coe_two : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 800000

private lemma rawConvolutionOperator_sub {K L : TwoIndex → ℂ}
    (hK : Summable K) (hL : Summable L) :
    rawConvolutionOperator 2 (K - L) =
      rawConvolutionOperator 2 K - rawConvolutionOperator 2 L := by
  unfold rawConvolutionOperator
  rw [← (summable_rawConvolutionOperator_terms 2 hK).tsum_sub
    (summable_rawConvolutionOperator_terms 2 hL)]
  apply tsum_congr
  intro z
  exact sub_smul (K z) (L z) _

/-- Subtracting the summable defect leaves the original Wiener obstruction.
This gives a uniform lower bound at every point of the non-summable coset. -/
theorem pi_le_norm_rawConvolution_sub_singularWienerOperator
    {K L : TwoIndex → ℂ} (hK : Summable K) (hL : Summable L) :
    Real.pi ≤ ‖rawConvolutionOperator 2 L - singularWienerOperator K‖ := by
  have heq : rawConvolutionOperator 2 L - singularWienerOperator K =
      rawConvolutionOperator 2 (L - K) - rawSingularGlobalSheetOperator := by
    rw [rawConvolutionOperator_sub hL hK]
    unfold singularWienerOperator
    abel
  rw [heq]
  exact pi_le_norm_rawConvolution_sub_rawSingular (hL.sub hK)

/-- The summable convolution with the perturbation itself realizes distance
exactly `π` from its non-summable singular companion. -/
theorem norm_rawConvolution_self_sub_singularWienerOperator (K : TwoIndex → ℂ) :
    ‖rawConvolutionOperator 2 K - singularWienerOperator K‖ = Real.pi := by
  have heq : rawConvolutionOperator 2 K - singularWienerOperator K =
      -rawSingularGlobalSheetOperator := by
    unfold singularWienerOperator
    abel
  rw [heq, norm_neg, norm_rawSingularGlobalSheetOperator]

/-- **Exact distance to the summable raw-convolution image.**  The smallest
norm distance from `singularWienerOperator K` to an operator represented by a
summable kernel is `π`, independently of `K`. -/
theorem isLeast_norm_rawConvolution_sub_singularWienerOperator
    {K : TwoIndex → ℂ} (hK : Summable K) :
    IsLeast {r : ℝ | ∃ (L : TwoIndex → ℂ), ∃ _hL : Summable L,
      r = ‖rawConvolutionOperator 2 L - singularWienerOperator K‖} Real.pi := by
  constructor
  · exact ⟨K, hK, (norm_rawConvolution_self_sub_singularWienerOperator K).symm⟩
  · rintro r ⟨L, hL, rfl⟩
    exact pi_le_norm_rawConvolution_sub_singularWienerOperator hK hL

/-- No individual non-summable coset member satisfies the raw-limit premise of
`exists_phaseSeriesLpOperator_limit_of_tendsto_raw`. -/
theorem not_tendsto_rawConvolutionOperator_singularWienerOperator
    {K : TwoIndex → ℂ} (hK : Summable K) (L : ℕ → TwoIndex → ℂ)
    (hL : ∀ n, Summable (L n)) :
    ¬ Tendsto (fun n => rawConvolutionOperator 2 (L n)) atTop
      (𝓝 (singularWienerOperator K)) := by
  intro ht
  have hdiff : Tendsto (fun n =>
      rawConvolutionOperator 2 (L n) - singularWienerOperator K) atTop (𝓝 0) := by
    simpa using ht.sub_const (singularWienerOperator K)
  have hnorm : Tendsto (fun n =>
      ‖rawConvolutionOperator 2 (L n) - singularWienerOperator K‖) atTop (𝓝 0) := by
    simpa using hdiff.norm
  have hle : Real.pi ≤ 0 := by
    apply ge_of_tendsto hnorm
    exact Eventually.of_forall
      (fun n => pi_le_norm_rawConvolution_sub_singularWienerOperator hK (hL n))
  linarith [Real.pi_pos]

private lemma phaseSeriesLpOperator_smul (D : StationaryModel) (c : ℂ)
    (K : TwoIndex → ℂ) :
    phaseSeriesLpOperator D (2 : ℝ≥0) (c • K) =
      c • phaseSeriesLpOperator D (2 : ℝ≥0) K := by
  unfold phaseSeriesLpOperator
  rw [← tsum_const_smul'']
  apply tsum_congr
  intro z
  change (c * rawReflect K z) • phaseTranslateLp D (2 : ℝ≥0) z =
    c • (rawReflect K z • phaseTranslateLp D (2 : ℝ≥0) z)
  exact mul_smul _ _ _

/-- The scaled cutoff is represented by the same scalar multiple of its actual
augmented phase-action operator. -/
theorem phaseSeriesLpOperator_scaledCutoffOneKernel (D : StationaryModel) (N : ℕ) :
    phaseSeriesLpOperator D (2 : ℝ≥0) (scaledCutoffOneKernel N) =
      cutoffScale N • phaseSeriesLpOperator D (2 : ℝ≥0) (truncatedSheetKernel 1) :=
  phaseSeriesLpOperator_smul D _ _

/-- The specialized `L²` form exposes the finite translation dictionary used
by the raw/phase cutoff formulas. -/
theorem rowPhaseSeries_scaledCutoffOneKernel (D : StationaryModel) (N : ℕ) :
    RowTransferenceL2.phaseSeries D (scaledCutoffOneKernel N) =
      cutoffScale N • RowTransferenceL2.phaseSeries D (truncatedSheetKernel 1) := by
  change phaseSeriesLpOperator D (2 : ℝ≥0) (scaledCutoffOneKernel N) =
    cutoffScale N • phaseSeriesLpOperator D (2 : ℝ≥0) (truncatedSheetKernel 1)
  exact phaseSeriesLpOperator_scaledCutoffOneKernel D N

/-- Transference compares the actual scaled phase-action norm with the raw
convolution norm at exactly the same exponent and without an `ℓ¹` replacement. -/
theorem norm_phaseSeriesLpOperator_scaledCutoffOneKernel_le
    (D : StationaryModel) (N : ℕ) :
    ‖phaseSeriesLpOperator D (2 : ℝ≥0) (scaledCutoffOneKernel N)‖ ≤
      ‖rawConvolutionOperator ((2 : ℝ≥0) : ℝ≥0∞) (scaledCutoffOneKernel N)‖ :=
  norm_phaseSeriesLpOperator_le_rawConvolutionOperator D (2 : ℝ≥0) (by norm_num)
    (summable_scaledCutoffOneKernel N)

/-- The actual scaled phase-cutoff defect converges in continuous operator
norm.  The proof uses its literal phase representation, not merely a raw-side
limit or a finite-dimensional sector calculation. -/
theorem tendsto_phaseSeriesLpOperator_scaledCutoffOneKernel (D : StationaryModel) :
    Tendsto (fun N => phaseSeriesLpOperator D (2 : ℝ≥0) (scaledCutoffOneKernel N))
      atTop (𝓝 0) := by
  have h := tendsto_cutoffScale.smul_const
    (phaseSeriesLpOperator D (2 : ℝ≥0) (truncatedSheetKernel 1))
  simp only [zero_smul] at h
  apply h.congr'
  filter_upwards with N
  exact (phaseSeriesLpOperator_scaledCutoffOneKernel D N).symm

end

end DiscreteMikhlin.SingularSheetPhaseClosureObstruction
