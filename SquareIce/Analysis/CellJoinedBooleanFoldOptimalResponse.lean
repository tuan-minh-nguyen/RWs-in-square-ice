/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBooleanFoldDualResponse

/-!
# Vertical-corrected and optimized dual response of the Boolean fold

The horizontal-path Poincare inequality does not use the vertical Dirichlet
energy. We retain that energy as an exact correction to the full folded
gradient norm, and optimize the resulting positive absorption parameter. The
symmetric fold and its arbitrary common boundary datum are untouched.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators

noncomputable section

/-- The area-normalized horizontal part of the antisymmetric fold energy. -/
def joinedFoldHorizontalEnergy (U : Rect) (fminus fplus : Vertex U → ℝ) : ℝ :=
  (area U)⁻¹ * horizontalEnergy U
    (gradient U (joinedFoldDifference U fminus fplus))

/-- The area-normalized vertical part of the antisymmetric fold energy. -/
def joinedFoldVerticalEnergy (U : Rect) (fminus fplus : Vertex U → ℝ) : ℝ :=
  (area U)⁻¹ * verticalEnergy U
    (gradient U (joinedFoldDifference U fminus fplus))

/-- Full antisymmetric energy is exactly its horizontal and vertical parts. -/
theorem joinedFold_edgeEnergy_eq_horizontal_add_vertical
    (U : Rect) (fminus fplus : Vertex U → ℝ) :
    edgeInner U (gradient U (joinedFoldDifference U fminus fplus))
        (gradient U (joinedFoldDifference U fminus fplus)) =
      joinedFoldHorizontalEnergy U fminus fplus +
        joinedFoldVerticalEnergy U fminus fplus := by
  unfold edgeInner joinedFoldHorizontalEnergy joinedFoldVerticalEnergy
  change (area U)⁻¹ * unnormalizedEnergy U
    (gradient U (joinedFoldDifference U fminus fplus)) = _
  rw [unnormalizedEnergy_eq]
  ring

lemma joinedFoldHorizontalEnergy_nonneg (U : Rect) (fminus fplus : Vertex U → ℝ) :
    0 ≤ joinedFoldHorizontalEnergy U fminus fplus := by
  exact mul_nonneg (inv_nonneg.mpr (area_pos U).le)
    (horizontalEnergy_nonneg U _)

lemma joinedFoldVerticalEnergy_nonneg (U : Rect) (fminus fplus : Vertex U → ℝ) :
    0 ≤ joinedFoldVerticalEnergy U fminus fplus := by
  exact mul_nonneg (inv_nonneg.mpr (area_pos U).le)
    (verticalEnergy_nonneg U _)

private lemma joinedFoldDifference_vertexSq_le_width_sq_horizontal_raw
    (U : Rect) (fminus fplus : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) :
    FiniteCell.Response.Grid.vertexSq U (joinedFoldDifference U fminus fplus) ≤
      (U.m : ℝ) ^ 2 * horizontalEnergy U
        (gradient U (joinedFoldDifference U fminus fplus)) := by
  let d : dirichlet U := ⟨joinedFoldDifference U fminus fplus,
    joinedFoldDifference_boundary U fminus fplus h⟩
  exact FiniteCell.Response.Grid.vertexSq_dirichlet_le_horizontal U d

/-- The exact zero-boundary horizontal-path estimate for the antisymmetric
fold, before the vertical energy is discarded. -/
theorem joinedFoldDifference_norm_sq_le_width_sq_horizontalEnergy
    (U : Rect) (fminus fplus : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) :
    vertexInner U (joinedFoldDifference U fminus fplus)
        (joinedFoldDifference U fminus fplus) ≤
      (U.m : ℝ) ^ 2 * joinedFoldHorizontalEnergy U fminus fplus := by
  have hp := joinedFoldDifference_vertexSq_le_width_sq_horizontal_raw
    U fminus fplus h
  have hmul := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr (area_pos U).le)
  unfold vertexInner joinedFoldHorizontalEnergy
  calc
    _ ≤ (area U)⁻¹ * ((U.m : ℝ) ^ 2 * horizontalEnergy U
        (gradient U (joinedFoldDifference U fminus fplus))) := hmul
    _ = _ := by ring

private lemma weighted_vertex_pairing_sq_le_opt {ι : Type*} [Fintype ι]
    (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * f i * g i) ^ 2 ≤
      (∑ i, w i * f i * f i) * (∑ i, w i * g i * g i) := by
  let a : ι → ℝ := fun i => Real.sqrt (w i) * f i
  let b : ι → ℝ := fun i => Real.sqrt (w i) * g i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hleft : (∑ i, w i * f i * g i) = ∑ i, a i * b i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [a, b]
    calc
      w i * f i * g i =
          (Real.sqrt (w i) * Real.sqrt (w i)) * (f i * g i) := by
        rw [Real.mul_self_sqrt (hw i)]
        ring
      _ = _ := by ring
  have hfirst : (∑ i, a i ^ 2) = ∑ i, w i * f i * f i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt (hw i)]
    ring
  have hsecond : (∑ i, b i ^ 2) = ∑ i, w i * g i * g i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (hw i)]
    ring
  rw [hleft, ← hfirst, ← hsecond]
  exact hcs

private lemma vertexInner_self_nonneg_opt (U : Rect) (f : Vertex U → ℝ) :
    0 ≤ vertexInner U f f := by
  unfold vertexInner
  apply mul_nonneg (inv_nonneg.mpr (area_pos U).le)
  apply Finset.sum_nonneg
  intro x _
  simpa only [mul_assoc] using
    mul_nonneg (vertexWeight_pos U x).le (mul_self_nonneg (f x))

private lemma foldResponseDifference_eq_two_differenceInner_opt
    (U : Rect) (fminus fplus s : Vertex U → ℝ) :
    vertexInner U fminus s - vertexInner U fplus s =
      2 * vertexInner U (joinedFoldDifference U fminus fplus) s := by
  have hsum :
      (∑ x, vertexWeight U x * fminus x * s x) -
          (∑ x, vertexWeight U x * fplus x * s x) =
        2 * ∑ x, vertexWeight U x * joinedFoldDifference U fminus fplus x * s x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    unfold joinedFoldDifference
    ring
  unfold vertexInner
  rw [← mul_sub, hsum]
  ring

/-- Sharper squared dual response: only the horizontal part of the full
weighted antisymmetric gradient energy is needed by the horizontal paths. -/
theorem joinedFold_responseDifference_sq_le_four_width_sq_horizontalEnergy
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) :
    (vertexInner U fminus s - vertexInner U fplus s) ^ 2 ≤
      4 * (U.m : ℝ) ^ 2 * joinedFoldHorizontalEnergy U fminus fplus *
        vertexInner U s s := by
  let d : Vertex U → ℝ := joinedFoldDifference U fminus fplus
  have hcs := weighted_vertex_pairing_sq_le_opt
    (fun x : Vertex U => vertexWeight U x) d s
    (fun x => (vertexWeight_pos U x).le)
  have hp' :
      (∑ x : Vertex U, vertexWeight U x * d x * d x) ≤
        (U.m : ℝ) ^ 2 * horizontalEnergy U (gradient U d) := by
    exact joinedFoldDifference_vertexSq_le_width_sq_horizontal_raw U fminus fplus h
  have hs : 0 ≤ ∑ x : Vertex U, vertexWeight U x * s x * s x := by
    apply Finset.sum_nonneg
    intro x _
    simpa only [mul_assoc] using
      mul_nonneg (vertexWeight_pos U x).le (mul_self_nonneg (s x))
  have hmul := mul_le_mul_of_nonneg_right hp' hs
  have hquad :
      (2 * ∑ x : Vertex U, vertexWeight U x * d x * s x) ^ 2 ≤
        4 * (U.m : ℝ) ^ 2 * horizontalEnergy U (gradient U d) *
          (∑ x : Vertex U, vertexWeight U x * s x * s x) := by
    dsimp only [d] at hcs ⊢
    nlinarith
  rw [foldResponseDifference_eq_two_differenceInner_opt]
  unfold vertexInner joinedFoldHorizontalEnergy
  change (2 * ((area U)⁻¹ * ∑ x : Vertex U,
      vertexWeight U x * d x * s x)) ^ 2 ≤ _
  calc
    (2 * ((area U)⁻¹ * ∑ x : Vertex U,
        vertexWeight U x * d x * s x)) ^ 2 =
        ((area U)⁻¹) ^ 2 *
          (2 * ∑ x : Vertex U, vertexWeight U x * d x * s x) ^ 2 := by ring
    _ ≤ ((area U)⁻¹) ^ 2 *
        (4 * (U.m : ℝ) ^ 2 * horizontalEnergy U (gradient U d) *
          (∑ x : Vertex U, vertexWeight U x * s x * s x)) :=
      mul_le_mul_of_nonneg_left hquad (sq_nonneg _)
    _ = 4 * (U.m : ℝ) ^ 2 *
        ((area U)⁻¹ * horizontalEnergy U (gradient U d)) *
        ((area U)⁻¹ * ∑ x : Vertex U,
          vertexWeight U x * s x * s x) := by ring

/-- The same estimate with the discarded vertical energy kept visibly as an
exact correction to the full antisymmetric gradient energy. -/
theorem joinedFold_responseDifference_sq_le_four_width_sq_edgeEnergy_sub_vertical
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) :
    (vertexInner U fminus s - vertexInner U fplus s) ^ 2 ≤
      4 * (U.m : ℝ) ^ 2 *
        (edgeInner U (gradient U (joinedFoldDifference U fminus fplus))
            (gradient U (joinedFoldDifference U fminus fplus)) -
          joinedFoldVerticalEnergy U fminus fplus) *
        vertexInner U s s := by
  rw [joinedFold_edgeEnergy_eq_horizontal_add_vertical]
  have hsq := joinedFold_responseDifference_sq_le_four_width_sq_horizontalEnergy
    U fminus fplus s h
  simpa only [add_sub_cancel_right] using hsq

/-- Positive-parameter absorption using the vertical-corrected energy. -/
theorem abs_joinedFold_responseDifference_le_scaled_horizontalEnergy_add_source
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) {ε : ℝ} (hε : 0 < ε) :
    |vertexInner U fminus s - vertexInner U fplus s| ≤
      ε * joinedFoldHorizontalEnergy U fminus fplus +
        (U.m : ℝ) ^ 2 / ε * vertexInner U s s := by
  let H : ℝ := joinedFoldHorizontalEnergy U fminus fplus
  let S : ℝ := vertexInner U s s
  let r : ℝ := vertexInner U fminus s - vertexInner U fplus s
  have hsq : r ^ 2 ≤ 4 * (U.m : ℝ) ^ 2 * H * S := by
    exact joinedFold_responseDifference_sq_le_four_width_sq_horizontalEnergy
      U fminus fplus s h
  have hH : 0 ≤ H := joinedFoldHorizontalEnergy_nonneg U fminus fplus
  have hS : 0 ≤ S := vertexInner_self_nonneg_opt U s
  have hm : 0 ≤ (U.m : ℝ) ^ 2 / ε :=
    div_nonneg (sq_nonneg _) hε.le
  have hright : 0 ≤ ε * H + (U.m : ℝ) ^ 2 / ε * S :=
    add_nonneg (mul_nonneg hε.le hH) (mul_nonneg hm hS)
  apply abs_le_of_sq_le_sq _ hright
  have hε0 : ε ≠ 0 := hε.ne'
  have hyoung :
      4 * (U.m : ℝ) ^ 2 * H * S ≤
        (ε * H + (U.m : ℝ) ^ 2 / ε * S) ^ 2 := by
    have hsquare : 0 ≤ (ε * H - (U.m : ℝ) ^ 2 / ε * S) ^ 2 := sq_nonneg _
    have hid :
        (ε * H + (U.m : ℝ) ^ 2 / ε * S) ^ 2 -
            (ε * H - (U.m : ℝ) ^ 2 / ε * S) ^ 2 =
          4 * (U.m : ℝ) ^ 2 * H * S := by
      field_simp [hε0]
      ring
    nlinarith
  exact hsq.trans hyoung

/-- The unique critical absorption parameter in the positive-energy,
positive-source regime. -/
def joinedFoldOptimalEpsilon (U : Rect) (fminus fplus s : Vertex U → ℝ) : ℝ :=
  (U.m : ℝ) * Real.sqrt (vertexInner U s s) /
    Real.sqrt (joinedFoldHorizontalEnergy U fminus fplus)

/-- The exact value of the vertical-corrected absorption function at its
positive critical parameter. -/
def joinedFoldOptimalDualValue (U : Rect) (fminus fplus s : Vertex U → ℝ) : ℝ :=
  2 * (U.m : ℝ) * Real.sqrt (joinedFoldHorizontalEnergy U fminus fplus) *
    Real.sqrt (vertexInner U s s)

private lemma absorption_gap (w H S ε : ℝ) (hε : ε ≠ 0)
    (hH : 0 ≤ H) (hS : 0 ≤ S) :
    ε * H + w ^ 2 / ε * S - 2 * w * Real.sqrt H * Real.sqrt S =
      (ε * Real.sqrt H - w * Real.sqrt S) ^ 2 / ε := by
  have hH' : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH
  have hS' : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS
  have hcalc : (ε * Real.sqrt H - w * Real.sqrt S) ^ 2 =
      ε ^ 2 * H - ε * w * 2 * Real.sqrt H * Real.sqrt S + w ^ 2 * S := by
    calc
      _ = ε ^ 2 * (Real.sqrt H) ^ 2 - ε * w * 2 * Real.sqrt H * Real.sqrt S +
          w ^ 2 * (Real.sqrt S) ^ 2 := by ring
      _ = _ := by rw [hH', hS']
  field_simp [hε]
  rw [hcalc]
  ring

private lemma optimalEpsilon_mul_sqrt (w H S : ℝ) (hH : 0 < H) :
    (w * Real.sqrt S / Real.sqrt H) * Real.sqrt H = w * Real.sqrt S := by
  have hs : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH).ne'
  field_simp [hs]

private lemma absorption_optimal_value {w H S : ℝ}
    (hw : 0 < w) (hH : 0 < H) (hS : 0 < S) :
    let ε := w * Real.sqrt S / Real.sqrt H
    ε * H + w ^ 2 / ε * S = 2 * w * Real.sqrt H * Real.sqrt S := by
  dsimp only
  let ε : ℝ := w * Real.sqrt S / Real.sqrt H
  have hε : 0 < ε := div_pos (mul_pos hw (Real.sqrt_pos.mpr hS))
    (Real.sqrt_pos.mpr hH)
  have hgap := absorption_gap w H S ε hε.ne' hH.le hS.le
  have hzero : (ε * Real.sqrt H - w * Real.sqrt S) ^ 2 / ε = 0 := by
    dsimp only [ε]
    rw [optimalEpsilon_mul_sqrt w H S hH]
    simp
  change ε * H + w ^ 2 / ε * S = _
  rw [hzero] at hgap
  linarith

private lemma absorption_ge_optimal {w H S ε : ℝ}
    (hε : 0 < ε) (hH : 0 ≤ H) (hS : 0 ≤ S) :
    2 * w * Real.sqrt H * Real.sqrt S ≤ ε * H + w ^ 2 / ε * S := by
  have hgap := absorption_gap w H S ε hε.ne' hH hS
  have hfrac : 0 ≤ (ε * Real.sqrt H - w * Real.sqrt S) ^ 2 / ε :=
    div_nonneg (sq_nonneg _) hε.le
  linarith

private lemma absorption_eq_optimal_iff {w H S ε : ℝ}
    (hε : 0 < ε) (hH : 0 < H) (hS : 0 < S) :
    ε * H + w ^ 2 / ε * S = 2 * w * Real.sqrt H * Real.sqrt S ↔
      ε = w * Real.sqrt S / Real.sqrt H := by
  have hs : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH).ne'
  constructor
  · intro heq
    have hgap := absorption_gap w H S ε hε.ne' hH.le hS.le
    rw [heq] at hgap
    have hzero : (ε * Real.sqrt H - w * Real.sqrt S) ^ 2 / ε = 0 := by
      linarith
    have hnum : (ε * Real.sqrt H - w * Real.sqrt S) ^ 2 = 0 :=
      (div_eq_zero_iff).mp hzero |>.resolve_right hε.ne'
    have hc : ε * Real.sqrt H = w * Real.sqrt S := by
      have := sq_eq_zero_iff.mp hnum
      linarith
    exact (eq_div_iff hs).mpr hc
  · rintro rfl
    have hw : 0 < w := by
      by_contra hn
      have hw0 : w ≤ 0 := le_of_not_gt hn
      have hnonpos : w * Real.sqrt S / Real.sqrt H ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hw0 (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      exact (not_lt_of_ge hnonpos) hε
    exact absorption_optimal_value hw hH hS

lemma joinedFoldOptimalEpsilon_pos (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (hH : 0 < joinedFoldHorizontalEnergy U fminus fplus)
    (hS : 0 < vertexInner U s s) :
    0 < joinedFoldOptimalEpsilon U fminus fplus s := by
  exact div_pos
    (mul_pos (Nat.cast_pos.mpr U.hm) (Real.sqrt_pos.mpr hS))
    (Real.sqrt_pos.mpr hH)

/-- Exact minimized absorption value. -/
theorem joinedFold_optimal_absorption_value
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (hH : 0 < joinedFoldHorizontalEnergy U fminus fplus)
    (hS : 0 < vertexInner U s s) :
    joinedFoldOptimalEpsilon U fminus fplus s *
          joinedFoldHorizontalEnergy U fminus fplus +
        (U.m : ℝ) ^ 2 / (joinedFoldOptimalEpsilon U fminus fplus s) *
          vertexInner U s s = joinedFoldOptimalDualValue U fminus fplus s := by
  exact absorption_optimal_value (Nat.cast_pos.mpr U.hm) hH hS

/-- The exact critical parameter is a global minimum over all positive
absorption parameters. -/
theorem joinedFold_optimal_absorption_le
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    joinedFoldOptimalDualValue U fminus fplus s ≤
      ε * joinedFoldHorizontalEnergy U fminus fplus +
        (U.m : ℝ) ^ 2 / ε * vertexInner U s s := by
  exact absorption_ge_optimal hε
    (joinedFoldHorizontalEnergy_nonneg U fminus fplus)
    (vertexInner_self_nonneg_opt U s)

/-- Among positive parameters, the absorption minimum has exactly one
minimizer when both the corrected energy and source norm are positive. -/
theorem joinedFold_absorption_eq_optimal_iff
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (hH : 0 < joinedFoldHorizontalEnergy U fminus fplus)
    (hS : 0 < vertexInner U s s) {ε : ℝ} (hε : 0 < ε) :
    ε * joinedFoldHorizontalEnergy U fminus fplus +
          (U.m : ℝ) ^ 2 / ε * vertexInner U s s =
        joinedFoldOptimalDualValue U fminus fplus s ↔
      ε = joinedFoldOptimalEpsilon U fminus fplus s := by
  exact absorption_eq_optimal_iff hε hH hS

/-- Optimized dual-response estimate, with the minimizing positive parameter
actually attained rather than merely asserted as an infimum. -/
theorem abs_joinedFold_responseDifference_le_optimalDualValue
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus)
    (hH : 0 < joinedFoldHorizontalEnergy U fminus fplus)
    (hS : 0 < vertexInner U s s) :
    |vertexInner U fminus s - vertexInner U fplus s| ≤
      joinedFoldOptimalDualValue U fminus fplus s := by
  have hbound := abs_joinedFold_responseDifference_le_scaled_horizontalEnergy_add_source
    U fminus fplus s h (joinedFoldOptimalEpsilon_pos U fminus fplus s hH hS)
  rwa [joinedFold_optimal_absorption_value U fminus fplus s hH hS] at hbound

/-- If the source vanishes in norm but the corrected energy is positive, no
positive parameter is a minimizer: halving it strictly lowers the value. -/
theorem joinedFold_no_positive_absorption_minimizer_of_sourceNorm_zero
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (hH : 0 < joinedFoldHorizontalEnergy U fminus fplus)
    (hS : vertexInner U s s = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      δ * joinedFoldHorizontalEnergy U fminus fplus +
          (U.m : ℝ) ^ 2 / δ * vertexInner U s s <
        ε * joinedFoldHorizontalEnergy U fminus fplus +
          (U.m : ℝ) ^ 2 / ε * vertexInner U s s := by
  refine ⟨ε / 2, by positivity, ?_⟩
  rw [hS]
  simp only [mul_zero, add_zero]
  have hpos : 0 < ε * joinedFoldHorizontalEnergy U fminus fplus := mul_pos hε hH
  nlinarith

/-- If the corrected energy vanishes but the source norm is positive, no
positive parameter is a minimizer: doubling it strictly lowers the value. -/
theorem joinedFold_no_positive_absorption_minimizer_of_horizontalEnergy_zero
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (hH : joinedFoldHorizontalEnergy U fminus fplus = 0)
    (hS : 0 < vertexInner U s s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      δ * joinedFoldHorizontalEnergy U fminus fplus +
          (U.m : ℝ) ^ 2 / δ * vertexInner U s s <
        ε * joinedFoldHorizontalEnergy U fminus fplus +
          (U.m : ℝ) ^ 2 / ε * vertexInner U s s := by
  refine ⟨2 * ε, mul_pos (by norm_num) hε, ?_⟩
  rw [hH]
  simp only [mul_zero, zero_add]
  have hcoef : 0 < (U.m : ℝ) ^ 2 / ε * vertexInner U s s :=
    mul_pos (div_pos (pow_pos (Nat.cast_pos.mpr U.hm) 2) hε) hS
  have hid : (U.m : ℝ) ^ 2 / (2 * ε) * vertexInner U s s =
      (1 / 2) * ((U.m : ℝ) ^ 2 / ε * vertexInner U s s) := by
    field_simp [hε.ne']
  rw [hid]
  linarith

/-- With both quantities zero, every absorption parameter gives zero; there is
no unique critical parameter in this degenerate case. -/
theorem joinedFold_absorption_eq_zero_of_both_zero
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (hH : joinedFoldHorizontalEnergy U fminus fplus = 0)
    (hS : vertexInner U s s = 0) (ε : ℝ) :
    ε * joinedFoldHorizontalEnergy U fminus fplus +
      (U.m : ℝ) ^ 2 / ε * vertexInner U s s = 0 := by
  rw [hH, hS]
  simp

end

end SquareIce.CellGrid.Rect
