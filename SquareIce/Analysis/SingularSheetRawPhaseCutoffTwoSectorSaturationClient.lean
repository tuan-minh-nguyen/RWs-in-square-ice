import SquareIce.Analysis.SingularSheetRawPhaseCutoffTwoSectorSaturation
import SquareIce.Analysis.SingularSheetRawPhaseCutoffTwoSaturationClient

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Positive separate-sector energies on the period-four defect orbit

The existing two-step antisymmetric vertical arrow on the actual period-four
square-ice translation orbit satisfies the general saturation premise.  Each
of its even and odd cutoff-two phase outputs consequently has squared norm
`4 * ‖v‖ ^ 2`, and each is strictly positive because the existing arrow
computation proves `v ≠ 0`.  No total-energy-only or zero-output client is
substituted for these separate calculations.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoSectorSaturation.Client

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwo
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoSaturation
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoSectorSaturation
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoSaturation.Client
open DiscreteMikhlin.SingularSheetRawPhaseDictionary.Client
open SquareIce SquareIce.MassiveMultiplier SquareIce.FiniteOrbitExample
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryModel SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.TorusLimit

noncomputable section

/-- The unchanged Wave 90 antisymmetric vertical arrow satisfies the literal
minus-one two-step translation premise used by the separate-sector formulas. -/
theorem translate_two_twoStepAntiperiodicVertical :
    model.translateL ((2 : ℤ) • InfiniteVolume.step 0) twoStepAntiperiodicVertical =
      -twoStepAntiperiodicVertical :=
  (cutoffTwoControl_eq_zero_iff_translate_two model twoStepAntiperiodicVertical).1
    cutoffTwoControl_twoStepAntiperiodicVertical

/-- The actual even phase output has the exact separate saturation energy on
the nonzero period-four client. -/
theorem norm_sq_phase_even_twoStepAntiperiodicVertical :
    ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 2)
        (evenLift model 2 twoStepAntiperiodicVertical)‖ ^ 2 =
      4 * ‖twoStepAntiperiodicVertical‖ ^ 2 :=
  norm_sq_phaseSeries_truncatedSheetKernel_two_evenLift_of_translate_two
    model twoStepAntiperiodicVertical translate_two_twoStepAntiperiodicVertical

/-- The actual odd phase output independently has the same exact separate
saturation energy on the nonzero period-four client. -/
theorem norm_sq_phase_odd_twoStepAntiperiodicVertical :
    ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 2)
        (oddLift model twoStepAntiperiodicVertical)‖ ^ 2 =
      4 * ‖twoStepAntiperiodicVertical‖ ^ 2 :=
  norm_sq_phaseSeries_truncatedSheetKernel_two_oddLift_of_translate_two
    model twoStepAntiperiodicVertical translate_two_twoStepAntiperiodicVertical

/-- The even sector alone has strictly positive energy on the period-four
square-ice client. -/
theorem norm_sq_phase_even_twoStepAntiperiodicVertical_pos :
    0 < ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 2)
      (evenLift model 2 twoStepAntiperiodicVertical)‖ ^ 2 := by
  rw [norm_sq_phase_even_twoStepAntiperiodicVertical]
  have hn : 0 < ‖twoStepAntiperiodicVertical‖ :=
    norm_pos_iff.mpr twoStepAntiperiodicVertical_ne_zero
  nlinarith [sq_nonneg ‖twoStepAntiperiodicVertical‖]

/-- The odd sector alone also has strictly positive energy on the same client. -/
theorem norm_sq_phase_odd_twoStepAntiperiodicVertical_pos :
    0 < ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 2)
      (oddLift model twoStepAntiperiodicVertical)‖ ^ 2 := by
  rw [norm_sq_phase_odd_twoStepAntiperiodicVertical]
  have hn : 0 < ‖twoStepAntiperiodicVertical‖ :=
    norm_pos_iff.mpr twoStepAntiperiodicVertical_ne_zero
  nlinarith [sq_nonneg ‖twoStepAntiperiodicVertical‖]

end

end DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoSectorSaturation.Client
