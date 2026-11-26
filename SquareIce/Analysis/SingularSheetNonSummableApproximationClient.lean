import SquareIce.Analysis.SingularSheetNonSummableApproximation
import SquareIce.Analysis.SingularSheetRawPhaseDictionary

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Explicit non-summable singular approximation client

The scaled sharp cutoff has exact raw `ℓ¹` mass two.  Consequently the defect
of the associated non-summable singular approximant is between
`√2/(N+1)` and `2/(N+1)`.  The nonzero cutoff action on the raw delta vector is
retained at every scale, and the first two kernels are proved distinct.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetNonSummableApproximation.Client

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawStrongApproximation
open DiscreteMikhlin.SingularSheetNonSummableApproximation
open DiscreteMikhlin.SingularSheetRawPhaseDictionary
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated

noncomputable section

private lemma frequencyWindow_one_client :
    frequencyWindow 1 = ({-1, 0, 1} : Finset ℤ) := by decide

/-- The exact raw `ℓ¹` mass of the undiluted cutoff is two. -/
theorem tsum_norm_truncatedSheetKernel_one :
    (∑' z : TwoIndex, ‖truncatedSheetKernel 1 z‖) = 2 := by
  rw [tsum_norm_truncatedSheetKernel, frequencyWindow_one_client]
  norm_num [truncatedReciprocalKernel, reciprocalKernel]

/-- The complex norm of the inverse scale is exactly `1/(N+1)`. -/
theorem norm_cutoffScale (N : ℕ) : ‖cutoffScale N‖ = 1 / ((N : ℝ) + 1) := by
  rw [cutoffScale, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1))]

/-- The scaled cutoff sends the actual unit raw delta vector to the scaled
nonzero two-site output, with no finite-support premise added at use. -/
theorem rawConvolutionOperator_scaledCutoffOneKernel_delta (N : ℕ) :
    rawConvolutionOperator 2 (scaledCutoffOneKernel N) rawCutoffOneDeltaInput =
      cutoffScale N • rawCutoffOneDeltaOutput := by
  rw [rawConvolutionOperator_scaledCutoffOneKernel,
    smul_apply, rawConvolutionOperator_truncatedSheetKernel_one_delta]

/-- The full non-summable approximant retains the singular-sheet value plus a
genuine scaled two-site correction on the unit delta input. -/
theorem singularWienerOperator_scaledCutoffOneKernel_delta (N : ℕ) :
    singularWienerOperator (scaledCutoffOneKernel N) rawCutoffOneDeltaInput =
      rawSingularGlobalSheetOperator rawCutoffOneDeltaInput +
        cutoffScale N • rawCutoffOneDeltaOutput := by
  rw [singularWienerOperator, add_apply,
    rawConvolutionOperator_scaledCutoffOneKernel_delta]

/-- Every explicit approximating kernel is non-summable. -/
theorem not_summable_singularWienerKernel_scaledCutoffOneKernel (N : ℕ) :
    ¬ Summable (singularWienerKernel (scaledCutoffOneKernel N)) :=
  not_summable_singularWienerKernel (summable_scaledCutoffOneKernel N)

/-- An upper defect bound of order `1/(N+1)`, using the actual cutoff mass. -/
theorem norm_singularWienerOperator_scaledCutoffOneKernel_sub_le (N : ℕ) :
    ‖singularWienerOperator (scaledCutoffOneKernel N) -
      rawSingularGlobalSheetOperator‖ ≤ 2 / ((N : ℝ) + 1) := by
  rw [norm_singularWienerOperator_sub_rawSingular]
  calc
    ‖rawConvolutionOperator 2 (scaledCutoffOneKernel N)‖ ≤
        ‖cutoffScale N‖ * ∑' z : TwoIndex, ‖truncatedSheetKernel 1 z‖ :=
      norm_rawConvolutionOperator_scaledCutoffOneKernel_le N
    _ = 2 / ((N : ℝ) + 1) := by
      rw [norm_cutoffScale, tsum_norm_truncatedSheetKernel_one]
      ring

/-- A matching-order positive lower bound, inherited from the nonzero two-site
raw cutoff computation. -/
theorem sqrt_two_div_le_norm_singularWienerOperator_scaledCutoffOneKernel_sub (N : ℕ) :
    Real.sqrt 2 / ((N : ℝ) + 1) ≤
      ‖singularWienerOperator (scaledCutoffOneKernel N) -
        rawSingularGlobalSheetOperator‖ := by
  rw [norm_singularWienerOperator_sub_rawSingular,
    rawConvolutionOperator_scaledCutoffOneKernel, norm_smul, norm_cutoffScale]
  calc
    Real.sqrt 2 / ((N : ℝ) + 1) =
        (1 / ((N : ℝ) + 1)) * Real.sqrt 2 := by ring
    _ ≤ (1 / ((N : ℝ) + 1)) *
        ‖rawConvolutionOperator 2 (truncatedSheetKernel 1)‖ :=
      mul_le_mul_of_nonneg_left sqrt_two_le_norm_rawConvolutionOperator_truncatedSheetKernel_one
        (by positivity)

/-- The defect has exact order `1/(N+1)` up to the displayed absolute constants. -/
theorem singularWienerOperator_scaledCutoffOneKernel_defect_bounds (N : ℕ) :
    Real.sqrt 2 / ((N : ℝ) + 1) ≤
      ‖singularWienerOperator (scaledCutoffOneKernel N) -
        rawSingularGlobalSheetOperator‖ ∧
    ‖singularWienerOperator (scaledCutoffOneKernel N) -
      rawSingularGlobalSheetOperator‖ ≤ 2 / ((N : ℝ) + 1) :=
  ⟨sqrt_two_div_le_norm_singularWienerOperator_scaledCutoffOneKernel_sub N,
    norm_singularWienerOperator_scaledCutoffOneKernel_sub_le N⟩

/-- In particular the approximant never collapses to the limiting operator. -/
theorem singularWienerOperator_scaledCutoffOneKernel_ne_rawSingular (N : ℕ) :
    singularWienerOperator (scaledCutoffOneKernel N) ≠
      rawSingularGlobalSheetOperator := by
  intro heq
  have h := sqrt_two_div_le_norm_singularWienerOperator_scaledCutoffOneKernel_sub N
  rw [heq, sub_self, norm_zero] at h
  have hp : 0 < Real.sqrt 2 / ((N : ℝ) + 1) := by positivity
  linarith

/-- At coefficient one, the zero-stage perturbation is exactly one. -/
theorem scaledCutoffOneKernel_zero_at_one :
    scaledCutoffOneKernel 0 (sheetPoint 1 0) = 1 := by
  norm_num [scaledCutoffOneKernel, cutoffScale, truncatedSheetKernel,
    truncatedReciprocalKernel, frequencyWindow_one_client, reciprocalKernel, sheetPoint]

/-- At coefficient one, the first-stage perturbation is exactly one half. -/
theorem scaledCutoffOneKernel_one_at_one :
    scaledCutoffOneKernel 1 (sheetPoint 1 0) = (1 / 2 : ℂ) := by
  norm_num [scaledCutoffOneKernel, cutoffScale, truncatedSheetKernel,
    truncatedReciprocalKernel, frequencyWindow_one_client, reciprocalKernel, sheetPoint]

/-- The approximating kernel sequence is genuinely nonconstant. -/
theorem scaledCutoffOneKernel_zero_ne_one :
    scaledCutoffOneKernel 0 ≠ scaledCutoffOneKernel 1 := by
  intro heq
  have h := congrFun heq (sheetPoint 1 0)
  rw [scaledCutoffOneKernel_zero_at_one, scaledCutoffOneKernel_one_at_one] at h
  norm_num at h

end

end DiscreteMikhlin.SingularSheetNonSummableApproximation.Client
