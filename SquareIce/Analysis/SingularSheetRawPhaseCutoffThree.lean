import SquareIce.Analysis.SingularSheetRawPhaseCutoffTwo

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The sharp reciprocal-sheet dictionary and energy at cutoff three

At cutoff three the raw reflected phase series is the seven-term augmented
translation sum at horizontal displacements `-3,-2,-1,0,1,2,3`, with the zero
displacement absent. On the even and odd phase sectors it is respectively
`L+N` and `L-N`, where `L` is the half-weighted two-step difference and `N`
is the sum of the unit-weight one-step and third-weighted three-step
differences.

The two squared output norms and two explicit complementary controls satisfy
an exact `82/9` budget. Saturation is equivalent to four-step translation
acting as minus the identity on the input. These are finite-cutoff
Hilbert-space calculations, not an approximation or transference claim.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawPhaseCutoffThree

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawBridge
open DiscreteMikhlin.SingularSheetRawPhaseDictionary
open DiscreteMikhlin.SingularSheetRawPhaseCutoffTwo
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference

noncomputable section

set_option maxHeartbeats 1600000

private lemma frequencyWindow_three :
    frequencyWindow 3 = ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) := by
  decide

/-- The third-weighted three-step part of the cutoff-three sector expressions. -/
def cutoffThreeThird (D : StationaryModel) (v : D.H) : D.H :=
  (3 : ℂ)⁻¹ • (D.translateL ((3 : ℤ) • step 0) v -
    D.translateL (-((3 : ℤ) • step 0)) v)

/-- The combined one-step and three-step part. -/
def cutoffThreeNear (D : StationaryModel) (v : D.H) : D.H :=
  cutoffThreeThird D v + cutoffTwoShort D v

/-- The first complementary control in the exact cutoff-three budget. -/
def cutoffThreeControl (D : StationaryModel) (v : D.H) : D.H :=
  (2 : ℂ)⁻¹ • v + (2 : ℂ) • D.translateL ((2 : ℤ) • step 0) v +
    (2 : ℂ) • D.translateL (-((2 : ℤ) • step 0)) v +
    (2 : ℂ)⁻¹ • D.translateL ((4 : ℤ) • step 0) v

/-- Vanishing of this symmetric two-step control characterizes saturation. -/
def cutoffThreeSaturationControl (D : StationaryModel) (v : D.H) : D.H :=
  D.translateL ((2 : ℤ) • step 0) v + D.translateL (-((2 : ℤ) • step 0)) v

/-- The exact seven-term cutoff-three augmented translation dictionary. -/
theorem phaseSeries_truncatedSheetKernel_three
    (D : StationaryModel) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3) =
      (3 : ℂ)⁻¹ • (translateLp D 2 ((3 : ℤ) • step 0)).toContinuousLinearMap -
        (3 : ℂ)⁻¹ • (translateLp D 2 (-((3 : ℤ) • step 0))).toContinuousLinearMap +
        (2 : ℂ)⁻¹ • (translateLp D 2 ((2 : ℤ) • step 0)).toContinuousLinearMap -
        (2 : ℂ)⁻¹ • (translateLp D 2 (-((2 : ℤ) • step 0))).toContinuousLinearMap +
        (translateLp D 2 (step 0)).toContinuousLinearMap -
        (translateLp D 2 (-step 0)).toContinuousLinearMap := by
  rw [phaseSeries_truncatedSheetKernel, frequencyWindow_three]
  norm_num [reciprocalKernel, sheetPoint, twoIndexLattice, step]
  module

/-- On the even lift, cutoff three is the two-step part plus the combined
one-step and three-step part. -/
theorem phaseSeries_truncatedSheetKernel_three_evenLift
    (D : StationaryModel) (v : D.H) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3) (evenLift D 2 v) =
      evenLift D 2 (cutoffTwoLong D v + cutoffThreeNear D v) := by
  rw [phaseSeries_truncatedSheetKernel_three]
  simp only [add_apply, sub_apply, smul_apply]
  change (3 : ℂ)⁻¹ • phaseTranslate D ((3 : ℤ) • step 0) (evenLift D 2 v) -
    (3 : ℂ)⁻¹ • phaseTranslate D (-((3 : ℤ) • step 0)) (evenLift D 2 v) +
    (2 : ℂ)⁻¹ • phaseTranslate D ((2 : ℤ) • step 0) (evenLift D 2 v) -
    (2 : ℂ)⁻¹ • phaseTranslate D (-((2 : ℤ) • step 0)) (evenLift D 2 v) +
    phaseTranslate D (step 0) (evenLift D 2 v) -
    phaseTranslate D (-step 0) (evenLift D 2 v) = _
  simp only [phaseTranslate_evenLift, cutoffThreeNear, cutoffThreeThird,
    cutoffTwoLong, cutoffTwoShort, map_add, map_sub, map_smul]
  module

/-- On the odd lift, the one-step and three-step signs flip, while the
two-step signs stay positive. -/
theorem phaseSeries_truncatedSheetKernel_three_oddLift
    (D : StationaryModel) (v : D.H) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3) (oddLift D v) =
      oddLift D (cutoffTwoLong D v - cutoffThreeNear D v) := by
  rw [phaseSeries_truncatedSheetKernel_three]
  simp only [add_apply, sub_apply, smul_apply]
  change (3 : ℂ)⁻¹ • phaseTranslate D ((3 : ℤ) • step 0) (oddLift D v) -
    (3 : ℂ)⁻¹ • phaseTranslate D (-((3 : ℤ) • step 0)) (oddLift D v) +
    (2 : ℂ)⁻¹ • phaseTranslate D ((2 : ℤ) • step 0) (oddLift D v) -
    (2 : ℂ)⁻¹ • phaseTranslate D (-((2 : ℤ) • step 0)) (oddLift D v) +
    phaseTranslate D (step 0) (oddLift D v) -
    phaseTranslate D (-step 0) (oddLift D v) = _
  rw [phaseTranslate_oddLift, phaseTranslate_oddLift,
    phaseTranslate_oddLift, phaseTranslate_oddLift,
    phaseTranslate_oddLift, phaseTranslate_oddLift]
  have hthree : phaseSign (phaseIncrement ((3 : ℤ) • step 0 : Lattice)) = -1 := by
    norm_num [phaseSign, phaseIncrement, step]; decide
  have hmthree : phaseSign (phaseIncrement (-((3 : ℤ) • step 0) : Lattice)) = -1 := by
    norm_num [phaseSign, phaseIncrement, step]; decide
  have htwo : phaseSign (phaseIncrement ((2 : ℤ) • step 0 : Lattice)) = 1 := by
    norm_num [phaseSign, phaseIncrement, step]; decide
  have hmtwo : phaseSign (phaseIncrement (-((2 : ℤ) • step 0) : Lattice)) = 1 := by
    norm_num [phaseSign, phaseIncrement, step]; decide
  have hone : phaseSign (phaseIncrement (step 0 : Lattice)) = -1 := by
    norm_num [phaseSign, phaseIncrement, step]
  have hmone : phaseSign (phaseIncrement (-step 0 : Lattice)) = -1 := by
    norm_num [phaseSign, phaseIncrement, step]
  rw [hthree, hmthree, htwo, hmtwo, hone, hmone]
  simp only [one_smul, neg_smul, cutoffThreeNear, cutoffThreeThird,
    cutoffTwoLong, cutoffTwoShort, map_add, map_sub, map_smul]
  module

/-- Exact cross-term comparison of the two cutoff-three phase-sector norms. -/
theorem norm_sq_phaseSeries_truncatedSheetKernel_three_sub
    (D : StationaryModel) (v : D.H) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3) (evenLift D 2 v)‖ ^ 2 -
      ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3) (oddLift D v)‖ ^ 2 =
      4 * (inner ℂ (cutoffTwoLong D v) (cutoffThreeNear D v)).re := by
  rw [phaseSeries_truncatedSheetKernel_three_evenLift,
    phaseSeries_truncatedSheetKernel_three_oddLift,
    (oddLift D).norm_map, norm_evenLift]
  rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
  simp only [RCLike.re_eq_complex_re]
  ring

private lemma inner_translateL_pair_three (D : StationaryModel) (z w : Lattice)
    (v : D.H) :
    inner ℂ (D.translateL z v) (D.translateL w v) =
      inner ℂ v (D.translateL (w - z) v) := by
  rw [← (D.translateL z).adjoint_inner_right]
  rw [D.adjoint_translateL, D.translateL_apply_translateL]
  congr 2
  abel

private lemma inner_translateL_right_three (D : StationaryModel) (z : Lattice)
    (v : D.H) :
    inner ℂ (D.translateL z v) v = inner ℂ v (D.translateL (-z) v) := by
  simpa using inner_translateL_pair_three D z 0 v

private lemma re_inner_translateL_neg_three (D : StationaryModel) (z : Lattice)
    (v : D.H) :
    (inner ℂ v (D.translateL (-z) v)).re = (inner ℂ v (D.translateL z v)).re := by
  rw [← inner_translateL_right_three]
  simpa only [Complex.conj_re] using congrArg Complex.re
    (inner_conj_symm (𝕜 := ℂ) v (D.translateL z v))

/-- The exact two-control energy identity at cutoff three. -/
theorem norm_sq_phase_pair_cutoffThree_add_controls
    (D : StationaryModel) (v : D.H) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3) (evenLift D 2 v)‖ ^ 2 +
        ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3) (oddLift D v)‖ ^ 2 +
        (2 / 9 : ℝ) * ‖cutoffThreeControl D v‖ ^ 2 +
        (8 / 9 : ℝ) * ‖cutoffThreeSaturationControl D v‖ ^ 2 =
      (82 / 9 : ℝ) * ‖v‖ ^ 2 := by
  rw [phaseSeries_truncatedSheetKernel_three_evenLift,
    phaseSeries_truncatedSheetKernel_three_oddLift,
    (oddLift D).norm_map, norm_evenLift]
  simp only [cutoffThreeNear, cutoffThreeThird, cutoffTwoLong, cutoffTwoShort,
    cutoffThreeControl, cutoffThreeSaturationControl, norm_smul, norm_inv,
    norm_ofNat, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), inner_add_right,
    inner_add_left, inner_sub_right, inner_sub_left, inner_smul_right,
    inner_smul_left, D.norm_translateL]
  simp only [mul_pow, norm_sub_sq (𝕜 := ℂ)]
  simp_rw [inner_translateL_pair_three]
  simp only [RCLike.re_eq_complex_re]
  simp only [D.norm_translateL]
  norm_num [Complex.mul_re, Complex.add_re, Complex.sub_re]
  have h2 := re_inner_translateL_neg_three D ((2, 0) : Lattice) v
  have h4 := re_inner_translateL_neg_three D ((4, 0) : Lattice) v
  have h6 := re_inner_translateL_neg_three D ((6, 0) : Lattice) v
  norm_num at h2 h4 h6
  ring_nf
  linarith

/-- Uniform finite strong-L2 control of the pair of cutoff-three outputs. -/
theorem norm_sq_phase_pair_cutoffThree_le
    (D : StationaryModel) (v : D.H) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3) (evenLift D 2 v)‖ ^ 2 +
        ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3) (oddLift D v)‖ ^ 2 ≤
      (82 / 9 : ℝ) * ‖v‖ ^ 2 := by
  have h := norm_sq_phase_pair_cutoffThree_add_controls D v
  have hc := sq_nonneg ‖cutoffThreeControl D v‖
  have hs := sq_nonneg ‖cutoffThreeSaturationControl D v‖
  nlinarith

/-- The saturation control vanishes exactly when four-step translation acts
as minus the identity. -/
theorem cutoffThreeSaturationControl_eq_zero_iff_translate_four
    (D : StationaryModel) (v : D.H) :
    cutoffThreeSaturationControl D v = 0 ↔
      D.translateL ((4 : ℤ) • step 0) v = -v := by
  constructor
  · intro h
    have h' := congrArg (D.translateL ((2 : ℤ) • step 0)) h
    simp only [cutoffThreeSaturationControl, map_add, map_zero,
      D.translateL_apply_translateL] at h'
    have h22 : (2 : ℤ) • step 0 + (2 : ℤ) • step 0 = (4 : ℤ) • step 0 := by module
    have h2m2 : (2 : ℤ) • step 0 + -((2 : ℤ) • step 0) = 0 := by module
    rw [h22, h2m2] at h'
    simp only [D.translateL_zero] at h'
    exact eq_neg_iff_add_eq_zero.mpr h'
  · intro h
    have h' := congrArg (D.translateL (-((2 : ℤ) • step 0)))
      (eq_neg_iff_add_eq_zero.mp h)
    simp only [map_add, map_zero, D.translateL_apply_translateL] at h'
    have hm24 : -((2 : ℤ) • step 0) + (4 : ℤ) • step 0 = (2 : ℤ) • step 0 := by module
    have hm20 : -((2 : ℤ) • step 0) + 0 = -((2 : ℤ) • step 0) := by module
    rw [hm24] at h'
    exact h'

/-- Equality in the `82/9` budget is exactly the minus-one four-step
translation eigenspace, including the zero vector. -/
theorem norm_sq_phase_pair_cutoffThree_eq_budget_iff
    (D : StationaryModel) (v : D.H) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3) (evenLift D 2 v)‖ ^ 2 +
        ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3) (oddLift D v)‖ ^ 2 =
      (82 / 9 : ℝ) * ‖v‖ ^ 2 ↔
      D.translateL ((4 : ℤ) • step 0) v = -v := by
  rw [← cutoffThreeSaturationControl_eq_zero_iff_translate_four]
  have h := norm_sq_phase_pair_cutoffThree_add_controls D v
  constructor
  · intro heq
    have hc : ‖cutoffThreeControl D v‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖cutoffThreeControl D v‖,
        sq_nonneg ‖cutoffThreeSaturationControl D v‖]
    have hs : ‖cutoffThreeSaturationControl D v‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖cutoffThreeControl D v‖,
        sq_nonneg ‖cutoffThreeSaturationControl D v‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · intro hs
    have hcontrol : cutoffThreeControl D v = 0 := by
      have h22 : (2 : ℤ) • step 0 + (2 : ℤ) • step 0 = (4 : ℤ) • step 0 := by module
      have h2m2 : (2 : ℤ) • step 0 + -((2 : ℤ) • step 0) = 0 := by module
      calc
        cutoffThreeControl D v = (2 : ℂ) • cutoffThreeSaturationControl D v +
            (2 : ℂ)⁻¹ • D.translateL ((2 : ℤ) • step 0)
              (cutoffThreeSaturationControl D v) := by
          simp only [cutoffThreeControl, cutoffThreeSaturationControl, smul_add, map_add,
            D.translateL_apply_translateL, h22, h2m2, D.translateL_zero]
          module
        _ = 0 := by rw [hs, map_zero]; module
    rw [hs, hcontrol] at h
    norm_num at h ⊢
    exact h

/-- On every six-periodic vector the three-step difference vanishes. Thus a
period-six client cannot test the new cutoff-three coefficient. -/
theorem cutoffThreeThird_eq_zero_of_translate_six
    (D : StationaryModel) (v : D.H)
    (hsix : D.translateL ((6 : ℤ) • step 0) v = v) :
    cutoffThreeThird D v = 0 := by
  have h := congrArg (D.translateL (-((3 : ℤ) • step 0))) hsix
  simp only [D.translateL_apply_translateL] at h
  have hz : -((3 : ℤ) • step 0) + (6 : ℤ) • step 0 = (3 : ℤ) • step 0 := by module
  rw [hz] at h
  rw [cutoffThreeThird, h]
  module

/-- The antisymmetric part of an eight-periodic vector under four-step
translation saturates the exact cutoff-three budget. -/
theorem norm_sq_phase_pair_cutoffThree_sub_translate_four_of_translate_eight
    (D : StationaryModel) (v : D.H)
    (height : D.translateL ((8 : ℤ) • step 0) v = v) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3)
        (evenLift D 2 (v - D.translateL ((4 : ℤ) • step 0) v))‖ ^ 2 +
      ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3)
        (oddLift D (v - D.translateL ((4 : ℤ) • step 0) v))‖ ^ 2 =
      (82 / 9 : ℝ) * ‖v - D.translateL ((4 : ℤ) • step 0) v‖ ^ 2 := by
  apply (norm_sq_phase_pair_cutoffThree_eq_budget_iff D _).2
  rw [map_sub, D.translateL_apply_translateL]
  have hz : (4 : ℤ) • step 0 + (4 : ℤ) • step 0 = (8 : ℤ) • step 0 := by module
  rw [hz, height]
  module

/-- A four-periodic nonzero vector cannot saturate cutoff three: its required
minus-one four-step eigenspace meets the fixed-point space only at zero. -/
theorem eq_zero_of_translate_four_fixed_of_cutoffThree_saturated
    (D : StationaryModel) (v : D.H)
    (hfixed : D.translateL ((4 : ℤ) • step 0) v = v)
    (hsaturated :
      ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3) (evenLift D 2 v)‖ ^ 2 +
        ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 3) (oddLift D v)‖ ^ 2 =
      (82 / 9 : ℝ) * ‖v‖ ^ 2) : v = 0 := by
  have hneg := (norm_sq_phase_pair_cutoffThree_eq_budget_iff D v).1 hsaturated
  rw [hfixed] at hneg
  have hsum : v + v = 0 := by
    calc
      v + v = -v + v := congrArg (fun w : D.H => w + v) hneg
      _ = 0 := neg_add_cancel v
  have htwo : (2 : ℂ) • v = 0 := by
    rw [two_smul]
    exact hsum
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

end

end DiscreteMikhlin.SingularSheetRawPhaseCutoffThree
