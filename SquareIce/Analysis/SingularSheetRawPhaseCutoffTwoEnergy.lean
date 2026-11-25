import SquareIce.Analysis.SingularSheetRawPhaseCutoffTwo

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Exact finite energy control at cutoff two

The two reciprocal-sheet phase outputs at cutoff two are controlled by an
exact base-space energy identity.  The complementary control vector is the
one associated with the Fourier scalar `1 + cos (2 * theta)`.  This is only a
finite-cutoff Hilbert-space calculation, not an approximation or transference
claim.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoEnergy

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

private lemma inner_translateL_pair (D : StationaryModel) (z w : Lattice) (v : D.H) :
    inner ℂ (D.translateL z v) (D.translateL w v) =
      inner ℂ v (D.translateL (w - z) v) := by
  rw [← (D.translateL z).adjoint_inner_right]
  rw [D.adjoint_translateL, D.translateL_apply_translateL]
  congr 2
  abel

private lemma inner_translateL_right (D : StationaryModel) (z : Lattice) (v : D.H) :
    inner ℂ (D.translateL z v) v = inner ℂ v (D.translateL (-z) v) := by
  simpa using inner_translateL_pair D z 0 v

private lemma re_inner_translateL_neg (D : StationaryModel) (z : Lattice) (v : D.H) :
    (inner ℂ v (D.translateL (-z) v)).re = (inner ℂ v (D.translateL z v)).re := by
  rw [← inner_translateL_right]
  simpa only [Complex.conj_re] using congrArg Complex.re
    (inner_conj_symm (𝕜 := ℂ) v (D.translateL z v))

/-- The complementary control vector `v + (T_2 + T_(-2))v/2`. -/
def cutoffTwoControl (D : StationaryModel) (v : D.H) : D.H :=
  v + (2 : ℂ)⁻¹ • (D.translateL ((2 : ℤ) • step 0) v +
    D.translateL (-((2 : ℤ) • step 0)) v)

/-- The exact three-term base energy identity at cutoff two. -/
theorem norm_sq_cutoffTwoLong_short_control (D : StationaryModel) (v : D.H) :
    ‖cutoffTwoLong D v‖ ^ 2 + ‖cutoffTwoShort D v‖ ^ 2 +
      ‖cutoffTwoControl D v‖ ^ 2 = 4 * ‖v‖ ^ 2 := by
  simp only [cutoffTwoLong, cutoffTwoShort, cutoffTwoControl, norm_smul, norm_inv,
    norm_ofNat, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), inner_add_right,
    inner_smul_right, D.norm_translateL]
  simp only [mul_pow, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
  simp_rw [inner_translateL_pair]
  have hfour : -((2 : ℤ) • step 0) - (2 : ℤ) • step 0 =
      -((4 : ℤ) • step 0) := by module
  have htwo : -step 0 - step 0 = -((2 : ℤ) • step 0) := by module
  rw [hfour, htwo]
  simp only [RCLike.re_eq_complex_re]
  simp_rw [re_inner_translateL_neg]
  simp only [D.norm_translateL]
  norm_num [Complex.mul_re, Complex.add_re]
  have hneg := re_inner_translateL_neg D ((2, 0) : Lattice) v
  norm_num at hneg
  ring_nf
  linarith

/-- Sum of the two actual cutoff-two phase energies, with its exact defect. -/
theorem norm_sq_phaseSeries_truncatedSheetKernel_two_add_control
    (D : StationaryModel) (v : D.H) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (evenLift D 2 v)‖ ^ 2 +
      ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (oddLift D v)‖ ^ 2 +
      2 * ‖cutoffTwoControl D v‖ ^ 2 = 8 * ‖v‖ ^ 2 := by
  rw [phaseSeries_truncatedSheetKernel_two_evenLift,
    phaseSeries_truncatedSheetKernel_two_oddLift, (oddLift D).norm_map, norm_evenLift,
    norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
  have h := norm_sq_cutoffTwoLong_short_control D v
  nlinarith

/-- Uniform finite strong-L2 control of the pair of phase outputs. -/
theorem norm_sq_phaseSeries_truncatedSheetKernel_two_add_le
    (D : StationaryModel) (v : D.H) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (evenLift D 2 v)‖ ^ 2 +
      ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (oddLift D v)‖ ^ 2 ≤
      8 * ‖v‖ ^ 2 := by
  have h := norm_sq_phaseSeries_truncatedSheetKernel_two_add_control D v
  have hc := sq_nonneg ‖cutoffTwoControl D v‖
  nlinarith

end

end DiscreteMikhlin.SingularSheetRawPhaseCutoffTwoEnergy
