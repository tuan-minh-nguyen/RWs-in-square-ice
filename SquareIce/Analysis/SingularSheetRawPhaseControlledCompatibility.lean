import SquareIce.Analysis.SingularSheetRawPhaseDictionary

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Controlled raw/phase Hilbert compatibility at every sharp cutoff

The sharp reciprocal-sheet dictionary is separated into its even and odd
horizontal displacements.  On the subspace fixed by horizontal four-step
translation, the even displacement part cancels and the two canonical phase
outputs have exactly the same Hilbert inner products.  This is a finite-cutoff
statement, not an untruncated norm approximation or transference theorem.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawPhaseControlledCompatibility

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawBridge
open DiscreteMikhlin.SingularSheetRawPhaseDictionary
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference

noncomputable section

set_option maxHeartbeats 1600000

/-- The part of the cutoff dictionary supported at even horizontal
 displacements. -/
def cutoffEvenHorizontalPart (D : StationaryModel) (N : ℕ) (v : D.H) : D.H := by
  classical
  exact ∑ x ∈ (frequencyWindow N).filter (fun x => Even x),
    (reciprocalKernel x : ℂ) • D.translateL (x • step 0) v

/-- The part of the cutoff dictionary supported at odd horizontal
 displacements (implemented as the complement of `Even`). -/
def cutoffOddHorizontalPart (D : StationaryModel) (N : ℕ) (v : D.H) : D.H := by
  classical
  exact ∑ x ∈ (frequencyWindow N).filter (fun x => ¬ Even x),
    (reciprocalKernel x : ℂ) • D.translateL (x • step 0) v

private lemma sheetPoint_translation (x : ℤ) :
    twoIndexLattice (sheetPoint x 0) = x • step 0 := by
  ext <;> simp [twoIndexLattice, sheetPoint, step]

private lemma phaseSign_sheetPoint_of_even {x : ℤ} (hx : Even x) :
    phaseSign (phaseIncrement (twoIndexLattice (sheetPoint x 0))) = 1 := by
  have hcast : (x : Phase) = 0 := ZMod.intCast_eq_zero_iff_even.mpr hx
  simp [phaseSign, phaseIncrement, twoIndexLattice, sheetPoint, hcast]

private lemma phaseSign_sheetPoint_of_not_even {x : ℤ} (hx : ¬ Even x) :
    phaseSign (phaseIncrement (twoIndexLattice (sheetPoint x 0))) = -1 := by
  have hcast : (x : Phase) ≠ 0 := by
    intro h
    exact hx (ZMod.intCast_eq_zero_iff_even.mp h)
  simp [phaseSign, phaseIncrement, twoIndexLattice, sheetPoint, hcast]

private lemma phaseSign_step_of_even {x : ℤ} (hx : Even x) :
    phaseSign (phaseIncrement (x • step 0)) = 1 := by
  rw [← sheetPoint_translation]
  exact phaseSign_sheetPoint_of_even hx

private lemma phaseSign_step_of_not_even {x : ℤ} (hx : ¬ Even x) :
    phaseSign (phaseIncrement (x • step 0)) = -1 := by
  rw [← sheetPoint_translation]
  exact phaseSign_sheetPoint_of_not_even hx

/-- The arbitrary-cutoff phase operator on the even lift is obtained by
lifting the even-displacement part plus the odd-displacement part. -/
theorem phaseSeries_truncatedSheetKernel_evenLift_parity
    (D : StationaryModel) (N : ℕ) (v : D.H) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (evenLift D 2 v) =
      evenLift D 2 (cutoffEvenHorizontalPart D N v + cutoffOddHorizontalPart D N v) := by
  classical
  rw [phaseSeries_truncatedSheetKernel]
  simp only [sum_apply, smul_apply]
  simp_rw [sheetPoint_translation]
  change (∑ x ∈ frequencyWindow N, (reciprocalKernel x : ℂ) •
      phaseTranslate D (x • step 0) (evenLift D 2 v)) = _
  simp_rw [phaseTranslate_evenLift]
  rw [map_add]
  simp only [cutoffEvenHorizontalPart, cutoffOddHorizontalPart, map_sum, map_smul]
  exact (Finset.sum_filter_add_sum_filter_not (frequencyWindow N) (fun x => Even x)
    (fun x => (reciprocalKernel x : ℂ) • evenLift D 2 (D.translateL (x • step 0) v))).symm

/-- The arbitrary-cutoff phase operator on the odd lift is obtained by lifting
the even-displacement part minus the odd-displacement part. -/
theorem phaseSeries_truncatedSheetKernel_oddLift_parity
    (D : StationaryModel) (N : ℕ) (v : D.H) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (oddLift D v) =
      oddLift D (cutoffEvenHorizontalPart D N v - cutoffOddHorizontalPart D N v) := by
  classical
  rw [phaseSeries_truncatedSheetKernel]
  simp only [sum_apply, smul_apply]
  simp_rw [sheetPoint_translation]
  change (∑ x ∈ frequencyWindow N, (reciprocalKernel x : ℂ) •
      phaseTranslate D (x • step 0) (oddLift D v)) = _
  rw [← Finset.sum_filter_add_sum_filter_not (frequencyWindow N) (fun x => Even x)
    (fun x => (reciprocalKernel x : ℂ) • phaseTranslate D (x • step 0) (oddLift D v))]
  rw [map_sub]
  simp only [cutoffEvenHorizontalPart, cutoffOddHorizontalPart, map_sum, map_smul]
  have heven :
      (∑ x ∈ (frequencyWindow N).filter (fun x => Even x),
        (reciprocalKernel x : ℂ) • phaseTranslate D (x • step 0) (oddLift D v)) =
      ∑ x ∈ (frequencyWindow N).filter (fun x => Even x),
        (reciprocalKernel x : ℂ) • oddLift D (D.translateL (x • step 0) v) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxe : Even x := (Finset.mem_filter.mp hx).2
    rw [phaseTranslate_oddLift, phaseSign_step_of_even hxe]
    simp
  have hodd :
      (∑ x ∈ (frequencyWindow N).filter (fun x => ¬ Even x),
        (reciprocalKernel x : ℂ) • phaseTranslate D (x • step 0) (oddLift D v)) =
      -(∑ x ∈ (frequencyWindow N).filter (fun x => ¬ Even x),
        (reciprocalKernel x : ℂ) • oddLift D (D.translateL (x • step 0) v)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have hxo : ¬ Even x := (Finset.mem_filter.mp hx).2
    rw [phaseTranslate_oddLift, phaseSign_step_of_not_even hxo]
    simp
  rw [heven, hodd]
  abel

private lemma translate_neg_fixed (D : StationaryModel) (z : Lattice) (v : D.H)
    (hz : D.translateL z v = v) : D.translateL (-z) v = v := by
  have h := congrArg (D.translateL (-z)) hz
  simpa using h.symm

private lemma translate_zsmul_of_fixed (D : StationaryModel) (z : Lattice) (v : D.H)
    (hz : D.translateL z v = v) (k : ℤ) : D.translateL (k • z) v = v := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [show ((k : ℤ) + 1) • z = z + (k : ℤ) • z by module,
        ← D.translateL_apply_translateL, ih, hz]
  | pred k ih =>
      rw [show (-(k : ℤ) - 1) • z = -z + (-(k : ℤ)) • z by module,
        ← D.translateL_apply_translateL, ih, translate_neg_fixed D z v hz]

private lemma translate_neg_step_of_even_of_translate_four
    (D : StationaryModel) (v : D.H) {x : ℤ} (hx : Even x)
    (hfour : D.translateL ((4 : ℤ) • step 0) v = v) :
    D.translateL (-x • step 0) v = D.translateL (x • step 0) v := by
  rcases hx with ⟨k, rfl⟩
  have hper := translate_zsmul_of_fixed D ((4 : ℤ) • step 0) v hfour k
  have hindex : k • ((4 : ℤ) • step 0) = (2 * (k + k) : ℤ) • step 0 := by
    module
  rw [hindex] at hper
  have hper' : D.translateL ((2 * (k + k) : ℤ) • step 0) v = v := hper
  have h := congrArg (D.translateL (-(k + k) • step 0)) hper'
  rw [D.translateL_apply_translateL] at h
  have hz : -(k + k) • step 0 + (2 * (k + k) : ℤ) • step 0 = (k + k) • step 0 := by
    module
  rw [hz] at h
  exact h.symm

/-- On the four-step fixed subspace, every even-displacement contribution
cancels against its negative at every finite cutoff. -/
theorem cutoffEvenHorizontalPart_eq_zero_of_translate_four
    (D : StationaryModel) (N : ℕ) (v : D.H)
    (hfour : D.translateL ((4 : ℤ) • step 0) v = v) :
    cutoffEvenHorizontalPart D N v = 0 := by
  classical
  unfold cutoffEvenHorizontalPart
  apply Finset.sum_involution (fun x _ => -x)
  · intro x hx
    have hxe : Even x := (Finset.mem_filter.mp hx).2
    rw [reciprocalKernel_neg]
    push_cast
    rw [translate_neg_step_of_even_of_translate_four D v hxe hfour]
    simp
  · intro x hx hfx hfix
    have hx0 : x = 0 := by omega
    subst x
    simp at hfx
  · intro x hx
    simp
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨?_, hx'.2.neg⟩
    simp only [frequencyWindow, Finset.mem_Icc] at hx' ⊢
    omega

/-- On the four-step fixed subspace, the even phase output is exactly the
lift of the odd-displacement part, at every finite cutoff. -/
theorem phaseSeries_truncatedSheetKernel_evenLift_of_translate_four
    (D : StationaryModel) (N : ℕ) (v : D.H)
    (hfour : D.translateL ((4 : ℤ) • step 0) v = v) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (evenLift D 2 v) =
      evenLift D 2 (cutoffOddHorizontalPart D N v) := by
  rw [phaseSeries_truncatedSheetKernel_evenLift_parity,
    cutoffEvenHorizontalPart_eq_zero_of_translate_four D N v hfour, zero_add]

/-- On the four-step fixed subspace, the odd phase output is exactly minus
the odd lift of the odd-displacement part, at every finite cutoff. -/
theorem phaseSeries_truncatedSheetKernel_oddLift_of_translate_four
    (D : StationaryModel) (N : ℕ) (v : D.H)
    (hfour : D.translateL ((4 : ℤ) • step 0) v = v) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (oddLift D v) =
      -oddLift D (cutoffOddHorizontalPart D N v) := by
  rw [phaseSeries_truncatedSheetKernel_oddLift_parity,
    cutoffEvenHorizontalPart_eq_zero_of_translate_four D N v hfour, zero_sub, map_neg]

/-- Full complex Hilbert inner-product compatibility between the two canonical
phase-sector output bilinear forms on the four-step fixed subspace. -/
theorem inner_phaseSeries_truncatedSheetKernel_compatibility_of_translate_four
    (D : StationaryModel) (N : ℕ) (u v : D.H)
    (hu : D.translateL ((4 : ℤ) • step 0) u = u)
    (hv : D.translateL ((4 : ℤ) • step 0) v = v) :
    inner ℂ
      (RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (evenLift D 2 u))
      (RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (evenLift D 2 v)) =
    inner ℂ
      (RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (oddLift D u))
      (RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (oddLift D v)) := by
  rw [phaseSeries_truncatedSheetKernel_evenLift_of_translate_four D N u hu,
    phaseSeries_truncatedSheetKernel_evenLift_of_translate_four D N v hv,
    phaseSeries_truncatedSheetKernel_oddLift_of_translate_four D N u hu,
    phaseSeries_truncatedSheetKernel_oddLift_of_translate_four D N v hv]
  simp

/-- In particular, the two actual finite-cutoff phase-sector norms coincide
on every vector fixed by horizontal four-step translation. -/
theorem norm_phaseSeries_truncatedSheetKernel_compatibility_of_translate_four
    (D : StationaryModel) (N : ℕ) (v : D.H)
    (hfour : D.translateL ((4 : ℤ) • step 0) v = v) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (evenLift D 2 v)‖ =
      ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (oddLift D v)‖ := by
  rw [phaseSeries_truncatedSheetKernel_evenLift_of_translate_four D N v hfour,
    phaseSeries_truncatedSheetKernel_oddLift_of_translate_four D N v hfour,
    norm_neg, (oddLift D).norm_map, norm_evenLift]

/-- Exact complex bilinear-form defect between the arbitrary-cutoff phase
sectors, expressed solely by the even/odd horizontal cross terms. -/
theorem inner_phaseSeries_truncatedSheetKernel_sub_parity
    (D : StationaryModel) (N : ℕ) (u v : D.H) :
    inner ℂ
      (RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (evenLift D 2 u))
      (RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (evenLift D 2 v)) -
    inner ℂ
      (RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (oddLift D u))
      (RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (oddLift D v)) =
    2 * (inner ℂ (cutoffEvenHorizontalPart D N u) (cutoffOddHorizontalPart D N v) +
      inner ℂ (cutoffOddHorizontalPart D N u) (cutoffEvenHorizontalPart D N v)) := by
  rw [phaseSeries_truncatedSheetKernel_evenLift_parity,
    phaseSeries_truncatedSheetKernel_evenLift_parity,
    phaseSeries_truncatedSheetKernel_oddLift_parity,
    phaseSeries_truncatedSheetKernel_oddLift_parity]
  simp only [(evenLift D 2).inner_map_map, (oddLift D).inner_map_map,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

/-- Exact squared-norm defect between the arbitrary-cutoff phase sectors. -/
theorem norm_sq_phaseSeries_truncatedSheetKernel_sub_parity
    (D : StationaryModel) (N : ℕ) (v : D.H) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (evenLift D 2 v)‖ ^ 2 -
      ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (oddLift D v)‖ ^ 2 =
    4 * (inner ℂ (cutoffEvenHorizontalPart D N v)
      (cutoffOddHorizontalPart D N v)).re := by
  rw [phaseSeries_truncatedSheetKernel_evenLift_parity,
    phaseSeries_truncatedSheetKernel_oddLift_parity,
    norm_evenLift, (oddLift D).norm_map, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
  simp only [RCLike.re_eq_complex_re]
  ring

/-- At every fixed finite cutoff, equality of the two sector norms is exactly
vanishing of the real even/odd horizontal cross term. -/
theorem norm_phaseSeries_truncatedSheetKernel_eq_iff_parity_inner_re
    (D : StationaryModel) (N : ℕ) (v : D.H) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (evenLift D 2 v)‖ =
      ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) (oddLift D v)‖ ↔
    (inner ℂ (cutoffEvenHorizontalPart D N v)
      (cutoffOddHorizontalPart D N v)).re = 0 := by
  have hdefect := norm_sq_phaseSeries_truncatedSheetKernel_sub_parity D N v
  constructor
  · intro h
    have hsquare := congrArg (fun x : ℝ => x ^ 2) h
    linarith
  · intro hcross
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith

end

end DiscreteMikhlin.SingularSheetRawPhaseControlledCompatibility
