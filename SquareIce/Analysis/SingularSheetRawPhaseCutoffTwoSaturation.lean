import SquareIce.Analysis.SingularSheetRawPhaseCutoffTwoEnergy

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Saturation and the control kernel at cutoff two

The cutoff-two phase-pair budget is saturated exactly on the kernel of the
complementary control.  That kernel is precisely the minus-one eigenspace of
horizontal two-step translation.  Consequently, if four-step translation fixes
a vector, its two-step antisymmetric part gives a constructive saturation
vector.  These are exact finite-cutoff Hilbert-space statements.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoSaturation

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawBridge
open DiscreteMikhlin.SingularSheetRawPhaseDictionary
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwo
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoEnergy
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference

noncomputable section

private lemma inner_translate_pair_sat (D : StationaryModel) (z w : Lattice) (v : D.H) :
    inner ℂ (D.translateL z v) (D.translateL w v) =
      inner ℂ v (D.translateL (w - z) v) := by
  rw [← (D.translateL z).adjoint_inner_right]
  rw [D.adjoint_translateL, D.translateL_apply_translateL]
  congr 2
  abel_nf

private lemma inner_translate_right_sat (D : StationaryModel) (z : Lattice) (v : D.H) :
    inner ℂ (D.translateL z v) v = inner ℂ v (D.translateL (-z) v) := by
  simpa using inner_translate_pair_sat D z 0 v

private lemma re_inner_translate_neg_sat (D : StationaryModel) (z : Lattice) (v : D.H) :
    (inner ℂ v (D.translateL (-z) v)).re = (inner ℂ v (D.translateL z v)).re := by
  rw [← inner_translate_right_sat]
  simpa only [Complex.conj_re] using congrArg Complex.re
    (inner_conj_symm (𝕜 := ℂ) v (D.translateL z v))

/-- The complementary control vanishes exactly on the minus-one eigenspace of
horizontal two-step translation.  No finite-period hypothesis is needed. -/
theorem cutoffTwoControl_eq_zero_iff_translate_two (D : StationaryModel) (v : D.H) :
    cutoffTwoControl D v = 0 ↔ D.translateL ((2 : ℤ) • step 0) v = -v := by
  constructor
  · intro hcontrol
    have hinner := congrArg (fun w : D.H => (inner ℂ v w).re) hcontrol
    simp only [cutoffTwoControl, inner_add_right, inner_smul_right, inner_zero_right,
      Complex.add_re, Complex.mul_re] at hinner
    have hself : (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [hself, re_inner_translate_neg_sat] at hinner
    norm_num at hinner
    have hre : (inner ℂ (D.translateL ((2 : ℤ) • step 0) v) v).re =
        (inner ℂ v (D.translateL ((2 : ℤ) • step 0) v)).re := by
      simpa only [Complex.conj_re] using (congrArg Complex.re
        (inner_conj_symm (𝕜 := ℂ) (D.translateL ((2 : ℤ) • step 0) v) v)).symm
    have hnorm : ‖D.translateL ((2 : ℤ) • step 0) v + v‖ ^ 2 = 0 := by
      rw [norm_add_sq (𝕜 := ℂ), D.norm_translateL]
      simp only [RCLike.re_eq_complex_re]
      rw [hre]
      norm_num at hinner ⊢
      linarith
    have hsum : D.translateL ((2 : ℤ) • step 0) v + v = 0 := by
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    exact eq_neg_iff_add_eq_zero.mpr hsum
  · intro htwo
    have hneg : D.translateL (-((2 : ℤ) • step 0)) v = -v := by
      have h := congrArg (D.translateL (-((2 : ℤ) • step 0))) htwo
      simp only [map_neg, D.translateL_neg_apply] at h
      apply neg_injective
      simpa only [neg_neg] using h.symm
    rw [cutoffTwoControl, htwo, hneg]
    module

/-- The upper bound for the two actual cutoff-two phase energies is an equality
precisely when the complementary control vector vanishes. -/
theorem norm_sq_phase_pair_eq_eight_iff_control_eq_zero
    (D : StationaryModel) (v : D.H) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (evenLift D 2 v)‖ ^ 2 +
        ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (oddLift D v)‖ ^ 2 =
      8 * ‖v‖ ^ 2 ↔ cutoffTwoControl D v = 0 := by
  have h := norm_sq_phaseSeries_truncatedSheetKernel_two_add_control D v
  constructor
  · intro heq
    have hz : ‖cutoffTwoControl D v‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖cutoffTwoControl D v‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · intro hcontrol
    rw [hcontrol] at h
    norm_num at h
    exact h

/-- A four-periodic vector has its two-step antisymmetric part in the control
kernel.  This supplies a constructive way to obtain saturation from any vector
whose two-step translate is different from itself. -/
theorem cutoffTwoControl_sub_translate_two_of_translate_four
    (D : StationaryModel) (v : D.H)
    (hfour : D.translateL ((4 : ℤ) • step 0) v = v) :
    cutoffTwoControl D (v - D.translateL ((2 : ℤ) • step 0) v) = 0 := by
  apply (cutoffTwoControl_eq_zero_iff_translate_two D _).2
  rw [map_sub, D.translateL_apply_translateL]
  have hz : (2 : ℤ) • step 0 + (2 : ℤ) • step 0 = (4 : ℤ) • step 0 := by module
  rw [hz, hfour]
  module

/-- The two-step antisymmetric part of a four-periodic vector saturates the
actual cutoff-two phase-pair energy budget. -/
theorem norm_sq_phase_pair_sub_translate_two_of_translate_four
    (D : StationaryModel) (v : D.H)
    (hfour : D.translateL ((4 : ℤ) • step 0) v = v) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2)
        (evenLift D 2 (v - D.translateL ((2 : ℤ) • step 0) v))‖ ^ 2 +
      ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2)
        (oddLift D (v - D.translateL ((2 : ℤ) • step 0) v))‖ ^ 2 =
      8 * ‖v - D.translateL ((2 : ℤ) • step 0) v‖ ^ 2 :=
  (norm_sq_phase_pair_eq_eight_iff_control_eq_zero D _).2
    (cutoffTwoControl_sub_translate_two_of_translate_four D v hfour)

end

end DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoSaturation
