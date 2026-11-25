import SquareIce.Analysis.SingularSheetRawPhaseCutoffTwoSaturation

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Separate phase-sector norms at cutoff-two saturation

On the minus-one eigenspace of horizontal two-step translation, the long
part of the cutoff-two dictionary vanishes and the short part is twice the
one-step translate.  The actual even and odd phase outputs therefore have
separate norms `2 * ‖v‖`, and separate squared norms `4 * ‖v‖ ^ 2`.  This
refines the joint `8 * ‖v‖ ^ 2` saturation identity without any period,
cutoff-one, higher-cutoff, or untruncated-kernel hypothesis.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoSectorSaturation

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawBridge
open DiscreteMikhlin.SingularSheetRawPhaseDictionary
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwo
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoEnergy
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoSaturation
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference

noncomputable section

private lemma translate_neg_two_eq_neg_of_translate_two_sat
    (D : StationaryModel) (v : D.H)
    (htwo : D.translateL ((2 : ℤ) • step 0) v = -v) :
    D.translateL (-((2 : ℤ) • step 0)) v = -v := by
  have h := congrArg (D.translateL (-((2 : ℤ) • step 0))) htwo
  simp only [map_neg, D.translateL_neg_apply] at h
  apply neg_injective
  simpa only [neg_neg] using h.symm

private lemma translate_neg_one_eq_neg_translate_one_of_translate_two_sat
    (D : StationaryModel) (v : D.H)
    (htwo : D.translateL ((2 : ℤ) • step 0) v = -v) :
    D.translateL (-step 0) v = -D.translateL (step 0) v := by
  have h := congrArg (D.translateL (-step 0)) htwo
  simp only [map_neg, D.translateL_apply_translateL] at h
  have hz : -step 0 + (2 : ℤ) • step 0 = step 0 := by module
  rw [hz] at h
  have hneg := congrArg (fun w : D.H => -w) h
  simp only [neg_neg] at hneg
  exact hneg.symm

/-- Two-step antisymmetry forces the half-weighted long part to vanish. -/
theorem cutoffTwoLong_eq_zero_of_translate_two
    (D : StationaryModel) (v : D.H)
    (htwo : D.translateL ((2 : ℤ) • step 0) v = -v) :
    cutoffTwoLong D v = 0 := by
  rw [cutoffTwoLong, htwo, translate_neg_two_eq_neg_of_translate_two_sat D v htwo]
  module

/-- Two-step antisymmetry identifies the one-step short part with twice the
forward one-step translate. -/
theorem cutoffTwoShort_eq_two_translate_of_translate_two
    (D : StationaryModel) (v : D.H)
    (htwo : D.translateL ((2 : ℤ) • step 0) v = -v) :
    cutoffTwoShort D v = (2 : ℂ) • D.translateL (step 0) v := by
  rw [cutoffTwoShort, translate_neg_one_eq_neg_translate_one_of_translate_two_sat D v htwo]
  module

/-- The actual even cutoff-two phase output is twice the even lift of the
forward one-step translate on the two-step minus-one eigenspace. -/
theorem phaseSeries_truncatedSheetKernel_two_evenLift_of_translate_two
    (D : StationaryModel) (v : D.H)
    (htwo : D.translateL ((2 : ℤ) • step 0) v = -v) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (evenLift D 2 v) =
      (2 : ℂ) • evenLift D 2 (D.translateL (step 0) v) := by
  rw [phaseSeries_truncatedSheetKernel_two_evenLift,
    cutoffTwoLong_eq_zero_of_translate_two D v htwo,
    cutoffTwoShort_eq_two_translate_of_translate_two D v htwo]
  simp only [zero_add, map_smul]

/-- The actual odd cutoff-two phase output is minus twice the odd lift of the
forward one-step translate on the same eigenspace. -/
theorem phaseSeries_truncatedSheetKernel_two_oddLift_of_translate_two
    (D : StationaryModel) (v : D.H)
    (htwo : D.translateL ((2 : ℤ) • step 0) v = -v) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (oddLift D v) =
      -((2 : ℂ) • oddLift D (D.translateL (step 0) v)) := by
  rw [phaseSeries_truncatedSheetKernel_two_oddLift,
    cutoffTwoLong_eq_zero_of_translate_two D v htwo,
    cutoffTwoShort_eq_two_translate_of_translate_two D v htwo]
  simp only [zero_sub, map_neg, map_smul]

/-- Separate exact norm of the even cutoff-two phase output at saturation. -/
theorem norm_phaseSeries_truncatedSheetKernel_two_evenLift_of_translate_two
    (D : StationaryModel) (v : D.H)
    (htwo : D.translateL ((2 : ℤ) • step 0) v = -v) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (evenLift D 2 v)‖ =
      2 * ‖v‖ := by
  rw [phaseSeries_truncatedSheetKernel_two_evenLift_of_translate_two D v htwo,
    norm_smul, (evenLift D 2).norm_map, D.norm_translateL]
  norm_num

/-- Separate exact norm of the odd cutoff-two phase output at saturation. -/
theorem norm_phaseSeries_truncatedSheetKernel_two_oddLift_of_translate_two
    (D : StationaryModel) (v : D.H)
    (htwo : D.translateL ((2 : ℤ) • step 0) v = -v) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (oddLift D v)‖ =
      2 * ‖v‖ := by
  rw [phaseSeries_truncatedSheetKernel_two_oddLift_of_translate_two D v htwo,
    norm_neg, norm_smul, (oddLift D).norm_map, D.norm_translateL]
  norm_num

/-- The even sector carries exactly half of the joint saturation budget. -/
theorem norm_sq_phaseSeries_truncatedSheetKernel_two_evenLift_of_translate_two
    (D : StationaryModel) (v : D.H)
    (htwo : D.translateL ((2 : ℤ) • step 0) v = -v) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (evenLift D 2 v)‖ ^ 2 =
      4 * ‖v‖ ^ 2 := by
  rw [norm_phaseSeries_truncatedSheetKernel_two_evenLift_of_translate_two D v htwo]
  ring

/-- The odd sector independently carries exactly half of the joint saturation
budget; this is not inferred from a sum of two possibly different terms. -/
theorem norm_sq_phaseSeries_truncatedSheetKernel_two_oddLift_of_translate_two
    (D : StationaryModel) (v : D.H)
    (htwo : D.translateL ((2 : ℤ) • step 0) v = -v) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (oddLift D v)‖ ^ 2 =
      4 * ‖v‖ ^ 2 := by
  rw [norm_phaseSeries_truncatedSheetKernel_two_oddLift_of_translate_two D v htwo]
  ring

end

end DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoSectorSaturation
