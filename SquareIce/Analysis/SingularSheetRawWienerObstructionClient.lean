import SquareIce.Analysis.SingularSheetRawWienerObstruction

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Literal sharp-cutoff client for the two-index Wiener obstruction

The actual unscaled sharp reciprocal-sheet cutoffs are a nonconstant summable
family. They satisfy the uniform `π` distance bound and do not converge in raw
operator norm to the raw singular-sheet operator. A nonzero unit-row client
also checks that zero-row embedding and projection are not vacuous.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawWienerObstruction.Client

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawBridge
open DiscreteMikhlin.SingularSheetRawStrongApproximation
open DiscreteMikhlin.SingularSheetRawWienerObstruction
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated

noncomputable section

/-- Zero-row restriction recovers precisely the one-dimensional sharp cutoff,
with no coefficient or support normalization inserted. -/
theorem zeroRowKernel_truncatedSheetKernel (N : ℕ) :
    zeroRowKernel (truncatedSheetKernel N) = truncatedReciprocalKernel N := by
  funext x
  rfl

/-- The cutoff-one restricted kernel is nonzero at frequency one. -/
theorem zeroRowKernel_cutoffOne_at_one :
    zeroRowKernel (truncatedSheetKernel 1) 1 = 1 := by
  norm_num [zeroRowKernel, truncatedSheetKernel, truncatedReciprocalKernel,
    frequencyWindow, reciprocalKernel]

/-- In particular, the actual cutoff-one sheet kernel is not the zero kernel. -/
theorem truncatedSheetKernel_one_ne_zero : truncatedSheetKernel 1 ≠ 0 := by
  intro h
  have hone := zeroRowKernel_cutoffOne_at_one
  rw [h] at hone
  norm_num [zeroRowKernel] at hone

/-- The literal cutoff-one sheet remains at distance at least `π` from the
actual raw singular sheet. -/
theorem pi_le_norm_cutoffOne_sub_rawSingular :
    Real.pi ≤ ‖rawConvolutionOperator 2 (truncatedSheetKernel 1) -
      rawSingularGlobalSheetOperator‖ :=
  pi_le_norm_rawConvolution_sub_rawSingular (summable_truncatedSheetKernel 1)

/-- The entire unscaled sharp-cutoff sequence cannot converge to the raw
singular-sheet operator in raw `L²` operator norm. -/
theorem not_tendsto_truncatedSheetKernel_rawSingular :
    ¬ Tendsto (fun N => rawConvolutionOperator 2 (truncatedSheetKernel N)) atTop
      (𝓝 rawSingularGlobalSheetOperator) :=
  not_tendsto_rawConvolutionOperator_rawSingular truncatedSheetKernel
    summable_truncatedSheetKernel

/-- A nonzero one-frequency unit vector in `ℓ²`. -/
def unitRow : RowLp := lp.single 2 (0 : ℤ) (1 : ℂ)

/-- The unit row and its zero-row image both have norm one. -/
theorem norm_zeroRowEmbedding_unitRow : ‖zeroRowEmbedding unitRow‖ = 1 := by
  rw [zeroRowEmbedding.norm_map, unitRow, lp.norm_single (by norm_num)]
  norm_num

/-- Projection recovers the nonzero unit row exactly. -/
theorem zeroRowProjection_unitRow :
    zeroRowProjection (zeroRowEmbedding unitRow) = unitRow :=
  zeroRowProjection_zeroRowEmbedding unitRow

/-- The uniform lower bound is attained by the zero summable approximant:
its distance to the raw singular sheet is exactly `π`. -/
theorem dist_zero_rawSingular :
    dist (rawConvolutionOperator 2 (0 : TwoIndex → ℂ))
      rawSingularGlobalSheetOperator = Real.pi := by
  have hzero : rawConvolutionOperator 2 (0 : TwoIndex → ℂ) = 0 := by
    unfold rawConvolutionOperator
    simp
  rw [dist_eq_norm, hzero, zero_sub, norm_neg, norm_rawSingularGlobalSheetOperator]

end

end DiscreteMikhlin.SingularSheetRawWienerObstruction.Client
