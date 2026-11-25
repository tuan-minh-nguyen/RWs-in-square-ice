import SquareIce.Analysis.SingularSheetRawPhaseDictionary

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The sharp reciprocal-sheet dictionary at cutoff two

At cutoff two the raw reflected phase series is the five-term augmented
translation sum at horizontal displacements `-2,-1,0,1,2`, with the zero
displacement absent.  On the even and odd canonical phase sectors it becomes
respectively `L+S` and `L-S`, where `L` is the half-weighted two-step
difference and `S` is the one-step difference.  Consequently the squared
sector norms differ by four times the real `L,S` cross term.  This is an exact
finite-cutoff result, not an untruncated approximation or transference proof.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawPhaseCutoffTwo

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawBridge
open DiscreteMikhlin.SingularSheetRawPhaseDictionary
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference

noncomputable section

set_option maxHeartbeats 800000

private lemma frequencyWindow_two :
    frequencyWindow 2 = ({-2, -1, 0, 1, 2} : Finset ℤ) := by
  decide

/-- The half-weighted two-step part of the cutoff-two sector expressions. -/
def cutoffTwoLong (D : StationaryModel) (v : D.H) : D.H :=
  (2 : ℂ)⁻¹ • (D.translateL ((2 : ℤ) • step 0) v -
    D.translateL (-((2 : ℤ) • step 0)) v)

/-- The unit-weight one-step part of the cutoff-two sector expressions. -/
def cutoffTwoShort (D : StationaryModel) (v : D.H) : D.H :=
  D.translateL (step 0) v - D.translateL (-step 0) v

/-- The exact five-term cutoff-two augmented translation dictionary. -/
theorem phaseSeries_truncatedSheetKernel_two
    (D : StationaryModel) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) =
      (2 : ℂ)⁻¹ • (translateLp D 2 ((2 : ℤ) • step 0)).toContinuousLinearMap -
        (2 : ℂ)⁻¹ • (translateLp D 2 (-((2 : ℤ) • step 0))).toContinuousLinearMap +
        (translateLp D 2 (step 0)).toContinuousLinearMap -
        (translateLp D 2 (-step 0)).toContinuousLinearMap := by
  rw [phaseSeries_truncatedSheetKernel, frequencyWindow_two]
  norm_num [reciprocalKernel, sheetPoint, twoIndexLattice, step]
  module

/-- On the even lift, cutoff two is the sum of the long and short parts. -/
theorem phaseSeries_truncatedSheetKernel_two_evenLift
    (D : StationaryModel) (v : D.H) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (evenLift D 2 v) =
      evenLift D 2 (cutoffTwoLong D v + cutoffTwoShort D v) := by
  rw [phaseSeries_truncatedSheetKernel_two]
  simp only [add_apply, sub_apply, smul_apply]
  change (2 : ℂ)⁻¹ • phaseTranslate D ((2 : ℤ) • step 0) (evenLift D 2 v) -
    (2 : ℂ)⁻¹ • phaseTranslate D (-((2 : ℤ) • step 0)) (evenLift D 2 v) +
    phaseTranslate D (step 0) (evenLift D 2 v) -
    phaseTranslate D (-step 0) (evenLift D 2 v) = _
  rw [phaseTranslate_evenLift, phaseTranslate_evenLift,
    phaseTranslate_evenLift, phaseTranslate_evenLift]
  simp only [cutoffTwoLong, cutoffTwoShort, map_add, map_sub, map_smul]
  module

/-- On the odd lift the two-step signs stay positive and the one-step signs
flip, giving the difference of the long and short parts. -/
theorem phaseSeries_truncatedSheetKernel_two_oddLift
    (D : StationaryModel) (v : D.H) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (oddLift D v) =
      oddLift D (cutoffTwoLong D v - cutoffTwoShort D v) := by
  rw [phaseSeries_truncatedSheetKernel_two]
  simp only [add_apply, sub_apply, smul_apply]
  change (2 : ℂ)⁻¹ • phaseTranslate D ((2 : ℤ) • step 0) (oddLift D v) -
    (2 : ℂ)⁻¹ • phaseTranslate D (-((2 : ℤ) • step 0)) (oddLift D v) +
    phaseTranslate D (step 0) (oddLift D v) -
    phaseTranslate D (-step 0) (oddLift D v) = _
  rw [phaseTranslate_oddLift, phaseTranslate_oddLift,
    phaseTranslate_oddLift, phaseTranslate_oddLift]
  have htwo : phaseSign (phaseIncrement ((2 : ℤ) • step 0 : Lattice)) = 1 := by
    norm_num [phaseSign, phaseIncrement, step]; decide
  have hmtwo : phaseSign (phaseIncrement (-((2 : ℤ) • step 0) : Lattice)) = 1 := by
    norm_num [phaseSign, phaseIncrement, step]; decide
  have hone : phaseSign (phaseIncrement (step 0 : Lattice)) = -1 := by
    norm_num [phaseSign, phaseIncrement, step]
  have hmone : phaseSign (phaseIncrement (-step 0 : Lattice)) = -1 := by
    norm_num [phaseSign, phaseIncrement, step]
  rw [htwo, hmtwo, hone, hmone]
  simp only [one_smul, neg_smul, map_sub]
  simp only [cutoffTwoLong, cutoffTwoShort, map_sub, map_smul]
  module

/-- Exact cross-term comparison of the two cutoff-two phase-sector norms. -/
theorem norm_sq_phaseSeries_truncatedSheetKernel_two_sub
    (D : StationaryModel) (v : D.H) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (evenLift D 2 v)‖ ^ 2 -
      ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 2) (oddLift D v)‖ ^ 2 =
      4 * (inner ℂ (cutoffTwoLong D v) (cutoffTwoShort D v)).re := by
  rw [phaseSeries_truncatedSheetKernel_two_evenLift,
    phaseSeries_truncatedSheetKernel_two_oddLift,
    (oddLift D).norm_map, norm_evenLift]
  rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
  simp only [RCLike.re_eq_complex_re]
  ring

end

end DiscreteMikhlin.SingularSheetRawPhaseCutoffTwo
