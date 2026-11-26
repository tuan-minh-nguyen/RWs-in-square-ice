import SquareIce.Analysis.SingularSheetPhaseClosureObstruction
import SquareIce.Analysis.SingularSheetNonSummableApproximationClient
import SquareIce.Analysis.SingularSheetRawPhaseDictionaryClient

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Nonzero augmented-action client of the phase-closure obstruction

On the existing four-torus defect-orbit square-ice model, every diluted
cutoff-one phase image of the vertical origin arrow is nonzero and its norm is
the exact inverse-scale multiple of the undiluted norm.  At the same time, the
corresponding full non-summable approximant cannot be the raw limit required by
the summable-kernel phase-norm closure wrapper.

The finite orbit is only a nontrivial client of the actual augmented action,
not the full-plane square-ice Gibbs law or a physical response model.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetPhaseClosureObstruction.Client

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawStrongApproximation
open DiscreteMikhlin.SingularSheetRawPhaseDictionary
open DiscreteMikhlin.SingularSheetNonSummableApproximation
open DiscreteMikhlin.SingularSheetPhaseClosureObstruction
open SquareIce SquareIce.MassiveMultiplier SquareIce.FiniteOrbitExample
open SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section

/-- The real inverse scale is nonzero at every natural-number stage. -/
theorem cutoffScale_ne_zero (N : ℕ) : cutoffScale N ≠ 0 := by
  intro h
  have hn : ‖cutoffScale N‖ = 0 := by rw [h, norm_zero]
  rw [SingularSheetNonSummableApproximation.Client.norm_cutoffScale] at hn
  have hp : 0 < 1 / ((N : ℝ) + 1) := by positivity
  linarith

/-- The full explicit non-summable approximant at stage `N` is not an
admissible raw target for the old summable-kernel phase closure. -/
theorem not_tendsto_rawConvolutionOperator_explicitApproximant
    (N : ℕ) (L : ℕ → TwoIndex → ℂ) (hL : ∀ n, Summable (L n)) :
    ¬ Tendsto (fun n => rawConvolutionOperator 2 (L n)) atTop
      (𝓝 (singularWienerOperator (scaledCutoffOneKernel N))) :=
  not_tendsto_rawConvolutionOperator_singularWienerOperator
    (summable_scaledCutoffOneKernel N) L hL

/-- Exact norm scaling on the nonzero phase-odd vertical-arrow client of the
actual four-torus augmented action. -/
theorem norm_rowPhaseSeries_scaledCutoffOneKernel_odd_verticalOriginArrow (N : ℕ) :
    ‖RowTransferenceL2.phaseSeries model (scaledCutoffOneKernel N)
      (oddLift model
        (SingularSheetRawPhaseDictionary.Client.verticalOriginArrowL2 model))‖ =
      (1 / ((N : ℝ) + 1)) *
        ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 1)
          (oddLift model
            (SingularSheetRawPhaseDictionary.Client.verticalOriginArrowL2 model))‖ := by
  rw [rowPhaseSeries_scaledCutoffOneKernel, smul_apply, norm_smul,
    SingularSheetNonSummableApproximation.Client.norm_cutoffScale]

/-- Every diluted phase cutoff remains nonzero on the same actual square-ice
finite-orbit client; convergence to zero is therefore not eventual collapse. -/
theorem rowPhaseSeries_scaledCutoffOneKernel_odd_verticalOriginArrow_ne_zero (N : ℕ) :
    RowTransferenceL2.phaseSeries model (scaledCutoffOneKernel N)
      (oddLift model
        (SingularSheetRawPhaseDictionary.Client.verticalOriginArrowL2 model)) ≠ 0 := by
  rw [rowPhaseSeries_scaledCutoffOneKernel]
  exact smul_ne_zero (cutoffScale_ne_zero N)
    SingularSheetRawPhaseDictionary.Client.phase_cutoffOne_odd_verticalOriginArrow_ne_zero

end

end DiscreteMikhlin.SingularSheetPhaseClosureObstruction.Client
