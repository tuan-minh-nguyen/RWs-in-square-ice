import SquareIce.Analysis.SingularSheetRawPhaseCutoffTwoEnergy
import SquareIce.Analysis.SingularSheetRawPhaseCutoffTwoClient

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Nonzero period-six client of the cutoff-two energy budget

The vertical origin arrow has unit norm in the existing period-six stationary
model.  Its two cutoff-two phase energies sum to `20/3` and the complementary
control has squared norm `2/3`.  In particular the general eight-times energy
budget has nonzero input and nonzero explicit defect on this client.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoEnergy.Client

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwo
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoEnergy
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwo.Client
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference

noncomputable section

private lemma norm_sq_eq_integral_client {μ : Measure Environment} (v : Lp ℂ 2 μ) :
    ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards with x
  simp [pow_two]

/-- The nonzero period-six input observable has unit squared norm. -/
theorem norm_sq_sixColumnOriginArrowL2 :
    ‖sixColumnOriginArrowL2‖ ^ 2 = 1 := by
  rw [norm_sq_eq_integral_client]
  calc
    (∫ x, ‖sixColumnOriginArrowL2 x‖ ^ 2 ∂sixColumnModel.π) =
        ∫ _x : Environment, (1 : ℝ) ∂sixColumnModel.π := by
      apply integral_congr_ae
      filter_upwards [coeFn_sixColumnOriginArrowL2] with x hx
      rw [hx]
      rcases arrow_pm 1 x 0 with h | h <;>
        simp [sixColumnOriginArrow, h]
    _ = 1 := by simp

/-- The actual two phase outputs account for `20/3` units of squared energy. -/
theorem norm_sq_phase_cutoffTwo_pair_sixColumn :
    ‖RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 2)
      (evenLift sixColumnModel 2 sixColumnOriginArrowL2)‖ ^ 2 +
      ‖RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 2)
        (oddLift sixColumnModel sixColumnOriginArrowL2)‖ ^ 2 = 20 / 3 := by
  rw [phase_cutoffTwo_even_sixColumnOriginArrow_norm_sq,
    phase_cutoffTwo_odd_sixColumnOriginArrow_norm_sq]
  norm_num

/-- The complementary period-six control has the predicted nonzero value. -/
theorem norm_sq_cutoffTwoControl_sixColumn :
    ‖cutoffTwoControl sixColumnModel sixColumnOriginArrowL2‖ ^ 2 = 2 / 3 := by
  have h := norm_sq_phaseSeries_truncatedSheetKernel_two_add_control
    sixColumnModel sixColumnOriginArrowL2
  rw [phase_cutoffTwo_even_sixColumnOriginArrow_norm_sq,
    phase_cutoffTwo_odd_sixColumnOriginArrow_norm_sq,
    norm_sq_sixColumnOriginArrowL2] at h
  norm_num at h ⊢
  linarith

/-- The period-six long and short base parts have total squared norm `10/3`. -/
theorem norm_sq_cutoffTwoLong_short_sixColumn :
    ‖cutoffTwoLong sixColumnModel sixColumnOriginArrowL2‖ ^ 2 +
      ‖cutoffTwoShort sixColumnModel sixColumnOriginArrowL2‖ ^ 2 = 10 / 3 := by
  have h := norm_sq_cutoffTwoLong_short_control sixColumnModel sixColumnOriginArrowL2
  rw [norm_sq_cutoffTwoControl_sixColumn, norm_sq_sixColumnOriginArrowL2] at h
  norm_num at h ⊢
  linarith

/-- The phase pair is nonzero and the universal budget has strict slack here. -/
theorem phase_cutoffTwo_pair_sixColumn_pos_and_lt_budget :
    0 < ‖RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 2)
      (evenLift sixColumnModel 2 sixColumnOriginArrowL2)‖ ^ 2 +
      ‖RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 2)
        (oddLift sixColumnModel sixColumnOriginArrowL2)‖ ^ 2 ∧
    ‖RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 2)
      (evenLift sixColumnModel 2 sixColumnOriginArrowL2)‖ ^ 2 +
      ‖RowTransferenceL2.phaseSeries sixColumnModel (truncatedSheetKernel 2)
        (oddLift sixColumnModel sixColumnOriginArrowL2)‖ ^ 2 <
      8 * ‖sixColumnOriginArrowL2‖ ^ 2 := by
  rw [norm_sq_phase_cutoffTwo_pair_sixColumn, norm_sq_sixColumnOriginArrowL2]
  norm_num

end

end DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoEnergy.Client
