/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBooleanFoldOptimalResponse

/-!
# Both-axis dual response of the Boolean fold

The horizontal-path Poincare inequality has an exact vertical transpose. On
an antisymmetric Boolean fold, which vanishes on the common geometric
boundary, this gives a second response estimate with height `n` and vertical
energy. We also minimize the vertical absorption scalar and retain the better
of the horizontal and vertical optimized values. The symmetric fold remains
completely arbitrary. These are fixed-cell algebraic estimates, not a
physical minimizing-pair, changing-cell, Moser or small-mass statement.
-/

namespace SquareIce.FiniteCell.Response.Grid

open scoped BigOperators
open SquareIce.CellGrid

noncomputable section

/-- Pointwise bottom-path bound for an actual zero-boundary grid potential.
Only the left (zero) endpoint of each vertical column is used. -/
lemma dirichlet_apply_sq_le_vertical (U : CellGrid.Rect) (u : Rect.dirichlet U)
    (i : Fin (U.m + 1)) (j : Fin (U.n + 1)) :
    u.1 (i, j) ^ 2 ≤ (U.n : ℝ) *
      ∑ k : Fin U.n, (Rect.gradient U u.1 (Sum.inr (i, k))) ^ 2 := by
  have h := nat_left_dirichlet_sq_le U.n j.val (Nat.le_of_lt_succ j.isLt)
    (fun k => Rect.extendVertices U u.1 i.val k)
    (Rect.extendVertices_dirichlet U u (Or.inr (Or.inr (Or.inl rfl))))
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => (Rect.extendVertices U u.1 i.val (k + 1) -
      Rect.extendVertices U u.1 i.val k) ^ 2) U.n] at h
  have hext : Rect.extendVertices U u.1 i.val j.val = u.1 (i, j) := by
    simp [Rect.extendVertices, i.isLt, j.isLt]
  rw [hext] at h
  have hzero (k : Fin U.n) :
      Rect.extendVertices U u.1 i.val k.val = u.1 (i, k.castSucc) := by
    simp [Rect.extendVertices, i.isLt, Nat.lt_succ_of_lt k.isLt]
    congr 2
  have hone (k : Fin U.n) :
      Rect.extendVertices U u.1 i.val (k.val + 1) = u.1 (i, k.succ) := by
    simp [Rect.extendVertices, i.isLt, Nat.succ_lt_succ k.isLt]
    congr 2
  simpa only [Rect.gradient_v, hzero, hone] using h

/-- Exact unnormalized rectangular vertical-path Poincare inequality. The
constant is the squared height, and only vertical bonds occur. -/
lemma vertexSq_dirichlet_le_vertical (U : CellGrid.Rect) (u : Rect.dirichlet U) :
    vertexSq U u.1 ≤ (U.n : ℝ) ^ 2 *
      Rect.verticalEnergy U (Rect.gradient U u.1) := by
  classical
  have hcol (i : Fin (U.m + 1)) :
      (∑ j : Fin (U.n + 1), Rect.coordWeight U.n j * u.1 (i, j) ^ 2) ≤
        (U.n : ℝ) ^ 2 * ∑ k : Fin U.n,
          (Rect.gradient U u.1 (Sum.inr (i, k))) ^ 2 := by
    calc
      (∑ j : Fin (U.n + 1), Rect.coordWeight U.n j * u.1 (i, j) ^ 2) ≤
          ∑ j : Fin (U.n + 1), Rect.coordWeight U.n j *
            ((U.n : ℝ) * ∑ k : Fin U.n,
              (Rect.gradient U u.1 (Sum.inr (i, k))) ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (dirichlet_apply_sq_le_vertical U u i j)
          (Rect.coordWeight_pos j).le
      _ = ((U.n : ℝ) * ∑ k : Fin U.n,
          (Rect.gradient U u.1 (Sum.inr (i, k))) ^ 2) *
          ∑ j : Fin (U.n + 1), Rect.coordWeight U.n j := by
        rw [← Finset.sum_mul]
        ring
      _ = (U.n : ℝ) ^ 2 * ∑ k : Fin U.n,
          (Rect.gradient U u.1 (Sum.inr (i, k))) ^ 2 := by
        rw [Rect.coordWeight_sum U.hn]
        ring
  rw [vertexSq, Rect.verticalEnergy, Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc
    (∑ i : Fin (U.m + 1), ∑ j : Fin (U.n + 1),
        Rect.vertexWeight U (i, j) * u.1 (i, j) * u.1 (i, j)) =
        ∑ i : Fin (U.m + 1), Rect.coordWeight U.m i *
          ∑ j : Fin (U.n + 1), Rect.coordWeight U.n j * u.1 (i, j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Rect.vertexWeight]
      ring
    _ ≤ ∑ i : Fin (U.m + 1), Rect.coordWeight U.m i *
        ((U.n : ℝ) ^ 2 * ∑ k : Fin U.n,
          (Rect.gradient U u.1 (Sum.inr (i, k))) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hcol i) (Rect.coordWeight_pos i).le
    _ = (U.n : ℝ) ^ 2 * ∑ i : Fin (U.m + 1), ∑ k : Fin U.n,
        Rect.coordWeight U.m i * Rect.gradient U u.1 (Sum.inr (i, k)) *
          Rect.gradient U u.1 (Sum.inr (i, k)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring

end

end SquareIce.FiniteCell.Response.Grid

namespace SquareIce.CellGrid.Rect

open scoped BigOperators

noncomputable section

private lemma joinedFoldDifference_vertexSq_le_height_sq_vertical_raw
    (U : Rect) (fminus fplus : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) :
    FiniteCell.Response.Grid.vertexSq U (joinedFoldDifference U fminus fplus) ≤
      (U.n : ℝ) ^ 2 * verticalEnergy U
        (gradient U (joinedFoldDifference U fminus fplus)) := by
  let d : dirichlet U := ⟨joinedFoldDifference U fminus fplus,
    joinedFoldDifference_boundary U fminus fplus h⟩
  exact FiniteCell.Response.Grid.vertexSq_dirichlet_le_vertical U d

/-- Normalized vertical-path Poincare inequality for the antisymmetric fold. -/
theorem joinedFoldDifference_norm_sq_le_height_sq_verticalEnergy
    (U : Rect) (fminus fplus : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) :
    vertexInner U (joinedFoldDifference U fminus fplus)
        (joinedFoldDifference U fminus fplus) ≤
      (U.n : ℝ) ^ 2 * joinedFoldVerticalEnergy U fminus fplus := by
  have hp := joinedFoldDifference_vertexSq_le_height_sq_vertical_raw U fminus fplus h
  have hmul := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr (area_pos U).le)
  unfold vertexInner joinedFoldVerticalEnergy
  calc
    _ ≤ (area U)⁻¹ * ((U.n : ℝ) ^ 2 * verticalEnergy U
        (gradient U (joinedFoldDifference U fminus fplus))) := hmul
    _ = _ := by ring

private lemma weighted_vertex_pairing_sq_le_bothAxis {ι : Type*} [Fintype ι]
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

private lemma vertexInner_self_nonneg_bothAxis (U : Rect) (f : Vertex U → ℝ) :
    0 ≤ vertexInner U f f := by
  unfold vertexInner
  apply mul_nonneg (inv_nonneg.mpr (area_pos U).le)
  apply Finset.sum_nonneg
  intro x _
  simpa only [mul_assoc] using
    mul_nonneg (vertexWeight_pos U x).le (mul_self_nonneg (f x))

private lemma foldResponseDifference_eq_two_differenceInner_bothAxis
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

private lemma foldResponse_sq_le_of_raw_bothAxis
    (U : Rect) (fminus fplus s : Vertex U → ℝ) (w A : ℝ)
    (hp : FiniteCell.Response.Grid.vertexSq U
        (joinedFoldDifference U fminus fplus) ≤ w ^ 2 * A) :
    (vertexInner U fminus s - vertexInner U fplus s) ^ 2 ≤
      4 * w ^ 2 * ((area U)⁻¹ * A) * vertexInner U s s := by
  let d : Vertex U → ℝ := joinedFoldDifference U fminus fplus
  have hcs := weighted_vertex_pairing_sq_le_bothAxis
    (fun x : Vertex U => vertexWeight U x) d s
    (fun x => (vertexWeight_pos U x).le)
  have hp' : (∑ x : Vertex U, vertexWeight U x * d x * d x) ≤ w ^ 2 * A := hp
  have hs : 0 ≤ ∑ x : Vertex U, vertexWeight U x * s x * s x := by
    apply Finset.sum_nonneg
    intro x _
    simpa only [mul_assoc] using
      mul_nonneg (vertexWeight_pos U x).le (mul_self_nonneg (s x))
  have hmul := mul_le_mul_of_nonneg_right hp' hs
  have hquad : (2 * ∑ x : Vertex U, vertexWeight U x * d x * s x) ^ 2 ≤
      4 * w ^ 2 * A * (∑ x : Vertex U, vertexWeight U x * s x * s x) := by
    dsimp only [d] at hcs ⊢
    nlinarith
  rw [foldResponseDifference_eq_two_differenceInner_bothAxis]
  unfold vertexInner
  change (2 * ((area U)⁻¹ * ∑ x : Vertex U,
      vertexWeight U x * d x * s x)) ^ 2 ≤ _
  calc
    (2 * ((area U)⁻¹ * ∑ x : Vertex U,
        vertexWeight U x * d x * s x)) ^ 2 =
        ((area U)⁻¹) ^ 2 *
          (2 * ∑ x : Vertex U, vertexWeight U x * d x * s x) ^ 2 := by ring
    _ ≤ ((area U)⁻¹) ^ 2 *
        (4 * w ^ 2 * A * (∑ x : Vertex U, vertexWeight U x * s x * s x)) :=
      mul_le_mul_of_nonneg_left hquad (sq_nonneg _)
    _ = 4 * w ^ 2 * ((area U)⁻¹ * A) *
        ((area U)⁻¹ * ∑ x : Vertex U, vertexWeight U x * s x * s x) := by ring

/-- Squared vertical dual response, with no horizontal-energy loss. -/
theorem joinedFold_responseDifference_sq_le_four_height_sq_verticalEnergy
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) :
    (vertexInner U fminus s - vertexInner U fplus s) ^ 2 ≤
      4 * (U.n : ℝ) ^ 2 * joinedFoldVerticalEnergy U fminus fplus *
        vertexInner U s s := by
  exact foldResponse_sq_le_of_raw_bothAxis U fminus fplus s (U.n : ℝ)
    (verticalEnergy U (gradient U (joinedFoldDifference U fminus fplus)))
    (joinedFoldDifference_vertexSq_le_height_sq_vertical_raw U fminus fplus h)

/-- The vertical estimate as an exact horizontal-energy correction to the full
antisymmetric gradient norm. -/
theorem joinedFold_responseDifference_sq_le_four_height_sq_edgeEnergy_sub_horizontal
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) :
    (vertexInner U fminus s - vertexInner U fplus s) ^ 2 ≤
      4 * (U.n : ℝ) ^ 2 *
        (edgeInner U (gradient U (joinedFoldDifference U fminus fplus))
            (gradient U (joinedFoldDifference U fminus fplus)) -
          joinedFoldHorizontalEnergy U fminus fplus) *
        vertexInner U s s := by
  rw [joinedFold_edgeEnergy_eq_horizontal_add_vertical]
  have hsq := joinedFold_responseDifference_sq_le_four_height_sq_verticalEnergy
    U fminus fplus s h
  simpa only [add_sub_cancel_left] using hsq

private lemma abs_le_two_mul_sqrt_of_sq_bothAxis {r w E S : ℝ}
    (hw : 0 ≤ w) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hsq : r ^ 2 ≤ 4 * w ^ 2 * E * S) :
    |r| ≤ 2 * w * Real.sqrt E * Real.sqrt S := by
  have hright : 0 ≤ 2 * w * Real.sqrt E * Real.sqrt S := by positivity
  apply abs_le_of_sq_le_sq _ hright
  have hE' : (Real.sqrt E) ^ 2 = E := Real.sq_sqrt hE
  have hS' : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS
  have heq : (2 * w * Real.sqrt E * Real.sqrt S) ^ 2 = 4 * w ^ 2 * E * S := by
    calc
      _ = 4 * w ^ 2 * (Real.sqrt E) ^ 2 * (Real.sqrt S) ^ 2 := by ring
      _ = _ := by rw [hE', hS']
  rw [heq]
  exact hsq

/-- Universal vertical square-root response bound, including zero energy and
zero source without any inverse or critical-parameter convention. -/
theorem abs_joinedFold_responseDifference_le_two_height_mul_sqrt_verticalEnergy
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) :
    |vertexInner U fminus s - vertexInner U fplus s| ≤
      2 * (U.n : ℝ) * Real.sqrt (joinedFoldVerticalEnergy U fminus fplus) *
        Real.sqrt (vertexInner U s s) := by
  exact abs_le_two_mul_sqrt_of_sq_bothAxis (Nat.cast_nonneg U.n)
    (joinedFoldVerticalEnergy_nonneg U fminus fplus)
    (vertexInner_self_nonneg_bothAxis U s)
    (joinedFold_responseDifference_sq_le_four_height_sq_verticalEnergy
      U fminus fplus s h)

/-- Positive-parameter vertical absorption. -/
theorem abs_joinedFold_responseDifference_le_scaled_verticalEnergy_add_source
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) {ε : ℝ} (hε : 0 < ε) :
    |vertexInner U fminus s - vertexInner U fplus s| ≤
      ε * joinedFoldVerticalEnergy U fminus fplus +
        (U.n : ℝ) ^ 2 / ε * vertexInner U s s := by
  let V : ℝ := joinedFoldVerticalEnergy U fminus fplus
  let S : ℝ := vertexInner U s s
  let r : ℝ := vertexInner U fminus s - vertexInner U fplus s
  have hsq : r ^ 2 ≤ 4 * (U.n : ℝ) ^ 2 * V * S :=
    joinedFold_responseDifference_sq_le_four_height_sq_verticalEnergy
      U fminus fplus s h
  have hV : 0 ≤ V := joinedFoldVerticalEnergy_nonneg U fminus fplus
  have hS : 0 ≤ S := vertexInner_self_nonneg_bothAxis U s
  have hn : 0 ≤ (U.n : ℝ) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  have hright : 0 ≤ ε * V + (U.n : ℝ) ^ 2 / ε * S :=
    add_nonneg (mul_nonneg hε.le hV) (mul_nonneg hn hS)
  apply abs_le_of_sq_le_sq _ hright
  have hyoung : 4 * (U.n : ℝ) ^ 2 * V * S ≤
      (ε * V + (U.n : ℝ) ^ 2 / ε * S) ^ 2 := by
    have hsquare : 0 ≤ (ε * V - (U.n : ℝ) ^ 2 / ε * S) ^ 2 := sq_nonneg _
    have hid : (ε * V + (U.n : ℝ) ^ 2 / ε * S) ^ 2 -
        (ε * V - (U.n : ℝ) ^ 2 / ε * S) ^ 2 =
          4 * (U.n : ℝ) ^ 2 * V * S := by
      field_simp [hε.ne']
      ring
    nlinarith
  exact hsq.trans hyoung

/-- Critical vertical absorption parameter. -/
def joinedFoldVerticalOptimalEpsilon (U : Rect) (fminus fplus s : Vertex U → ℝ) : ℝ :=
  (U.n : ℝ) * Real.sqrt (vertexInner U s s) /
    Real.sqrt (joinedFoldVerticalEnergy U fminus fplus)

/-- Minimized vertical absorption value. -/
def joinedFoldVerticalOptimalDualValue (U : Rect) (fminus fplus s : Vertex U → ℝ) : ℝ :=
  2 * (U.n : ℝ) * Real.sqrt (joinedFoldVerticalEnergy U fminus fplus) *
    Real.sqrt (vertexInner U s s)

private lemma absorption_gap_bothAxis (w H S ε : ℝ) (hε : ε ≠ 0)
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

private lemma absorption_ge_optimal_bothAxis {w H S ε : ℝ}
    (hε : 0 < ε) (hH : 0 ≤ H) (hS : 0 ≤ S) :
    2 * w * Real.sqrt H * Real.sqrt S ≤ ε * H + w ^ 2 / ε * S := by
  have hgap := absorption_gap_bothAxis w H S ε hε.ne' hH hS
  have hfrac : 0 ≤ (ε * Real.sqrt H - w * Real.sqrt S) ^ 2 / ε :=
    div_nonneg (sq_nonneg _) hε.le
  linarith

private lemma absorption_optimal_value_bothAxis {w H S : ℝ}
    (hw : 0 < w) (hH : 0 < H) (hS : 0 < S) :
    let ε := w * Real.sqrt S / Real.sqrt H
    ε * H + w ^ 2 / ε * S = 2 * w * Real.sqrt H * Real.sqrt S := by
  dsimp only
  let ε : ℝ := w * Real.sqrt S / Real.sqrt H
  have hε : 0 < ε := div_pos (mul_pos hw (Real.sqrt_pos.mpr hS))
    (Real.sqrt_pos.mpr hH)
  have hgap := absorption_gap_bothAxis w H S ε hε.ne' hH.le hS.le
  have hs : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH).ne'
  have hzero : (ε * Real.sqrt H - w * Real.sqrt S) ^ 2 / ε = 0 := by
    dsimp only [ε]
    rw [div_mul_cancel₀ _ hs]
    simp
  change ε * H + w ^ 2 / ε * S = _
  rw [hzero] at hgap
  linarith

private lemma absorption_eq_optimal_iff_bothAxis {w H S ε : ℝ}
    (hε : 0 < ε) (hH : 0 < H) (hS : 0 < S) :
    ε * H + w ^ 2 / ε * S = 2 * w * Real.sqrt H * Real.sqrt S ↔
      ε = w * Real.sqrt S / Real.sqrt H := by
  have hs : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH).ne'
  constructor
  · intro heq
    have hgap := absorption_gap_bothAxis w H S ε hε.ne' hH.le hS.le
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
    exact absorption_optimal_value_bothAxis hw hH hS

lemma joinedFoldVerticalOptimalEpsilon_pos (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (hV : 0 < joinedFoldVerticalEnergy U fminus fplus)
    (hS : 0 < vertexInner U s s) :
    0 < joinedFoldVerticalOptimalEpsilon U fminus fplus s := by
  exact div_pos
    (mul_pos (Nat.cast_pos.mpr U.hn) (Real.sqrt_pos.mpr hS))
    (Real.sqrt_pos.mpr hV)

/-- Exact minimized vertical absorption value. -/
theorem joinedFold_vertical_optimal_absorption_value
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (hV : 0 < joinedFoldVerticalEnergy U fminus fplus)
    (hS : 0 < vertexInner U s s) :
    joinedFoldVerticalOptimalEpsilon U fminus fplus s *
          joinedFoldVerticalEnergy U fminus fplus +
        (U.n : ℝ) ^ 2 / (joinedFoldVerticalOptimalEpsilon U fminus fplus s) *
          vertexInner U s s = joinedFoldVerticalOptimalDualValue U fminus fplus s := by
  exact absorption_optimal_value_bothAxis (Nat.cast_pos.mpr U.hn) hV hS

/-- The vertical critical value is a global lower bound for every positive
absorption parameter. -/
theorem joinedFold_vertical_optimal_absorption_le
    (U : Rect) (fminus fplus s : Vertex U → ℝ) {ε : ℝ} (hε : 0 < ε) :
    joinedFoldVerticalOptimalDualValue U fminus fplus s ≤
      ε * joinedFoldVerticalEnergy U fminus fplus +
        (U.n : ℝ) ^ 2 / ε * vertexInner U s s := by
  exact absorption_ge_optimal_bothAxis hε
    (joinedFoldVerticalEnergy_nonneg U fminus fplus)
    (vertexInner_self_nonneg_bothAxis U s)

/-- Uniqueness of the positive vertical minimizer when energy and source are
strictly positive. -/
theorem joinedFold_vertical_absorption_eq_optimal_iff
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (hV : 0 < joinedFoldVerticalEnergy U fminus fplus)
    (hS : 0 < vertexInner U s s) {ε : ℝ} (hε : 0 < ε) :
    ε * joinedFoldVerticalEnergy U fminus fplus +
          (U.n : ℝ) ^ 2 / ε * vertexInner U s s =
        joinedFoldVerticalOptimalDualValue U fminus fplus s ↔
      ε = joinedFoldVerticalOptimalEpsilon U fminus fplus s := by
  exact absorption_eq_optimal_iff_bothAxis hε hV hS

/-- The optimized vertical response bound also covers every degenerate case. -/
theorem abs_joinedFold_responseDifference_le_verticalOptimalDualValue
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) :
    |vertexInner U fminus s - vertexInner U fplus s| ≤
      joinedFoldVerticalOptimalDualValue U fminus fplus s := by
  exact abs_joinedFold_responseDifference_le_two_height_mul_sqrt_verticalEnergy
    U fminus fplus s h

/-- Source-zero degeneracy: halving strictly decreases the vertical absorption
value whenever the vertical energy is positive. -/
theorem joinedFold_no_positive_vertical_absorption_minimizer_of_sourceNorm_zero
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (hV : 0 < joinedFoldVerticalEnergy U fminus fplus)
    (hS : vertexInner U s s = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      δ * joinedFoldVerticalEnergy U fminus fplus +
          (U.n : ℝ) ^ 2 / δ * vertexInner U s s <
        ε * joinedFoldVerticalEnergy U fminus fplus +
          (U.n : ℝ) ^ 2 / ε * vertexInner U s s := by
  refine ⟨ε / 2, by positivity, ?_⟩
  rw [hS]
  simp only [mul_zero, add_zero]
  have hpos : 0 < ε * joinedFoldVerticalEnergy U fminus fplus := mul_pos hε hV
  nlinarith

/-- Vertical-energy-zero degeneracy: doubling strictly decreases the
absorption value whenever the source norm is positive. -/
theorem joinedFold_no_positive_vertical_absorption_minimizer_of_verticalEnergy_zero
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (hV : joinedFoldVerticalEnergy U fminus fplus = 0)
    (hS : 0 < vertexInner U s s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      δ * joinedFoldVerticalEnergy U fminus fplus +
          (U.n : ℝ) ^ 2 / δ * vertexInner U s s <
        ε * joinedFoldVerticalEnergy U fminus fplus +
          (U.n : ℝ) ^ 2 / ε * vertexInner U s s := by
  refine ⟨2 * ε, mul_pos (by norm_num) hε, ?_⟩
  rw [hV]
  simp only [mul_zero, zero_add]
  have hcoef : 0 < (U.n : ℝ) ^ 2 / ε * vertexInner U s s :=
    mul_pos (div_pos (pow_pos (Nat.cast_pos.mpr U.hn) 2) hε) hS
  have hid : (U.n : ℝ) ^ 2 / (2 * ε) * vertexInner U s s =
      (1 / 2) * ((U.n : ℝ) ^ 2 / ε * vertexInner U s s) := by
    field_simp [hε.ne']
  rw [hid]
  linarith

/-- If vertical energy and source both vanish, every absorption parameter has
value zero; there is no distinguished positive minimizer. -/
theorem joinedFold_vertical_absorption_eq_zero_of_both_zero
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (hV : joinedFoldVerticalEnergy U fminus fplus = 0)
    (hS : vertexInner U s s = 0) (ε : ℝ) :
    ε * joinedFoldVerticalEnergy U fminus fplus +
      (U.n : ℝ) ^ 2 / ε * vertexInner U s s = 0 := by
  rw [hV, hS]
  simp

/-- The better of the two already minimized one-axis dual values. -/
def joinedFoldBothAxisOptimalDualValue (U : Rect) (fminus fplus s : Vertex U → ℝ) : ℝ :=
  min (joinedFoldOptimalDualValue U fminus fplus s)
    (joinedFoldVerticalOptimalDualValue U fminus fplus s)

/-- New unconditional two-axis response estimate. The minimum is taken after
optimizing each axis separately; no energy addition or independence claim is
used, and all zero cases are included. -/
theorem abs_joinedFold_responseDifference_le_bothAxisOptimalDualValue
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) :
    |vertexInner U fminus s - vertexInner U fplus s| ≤
      joinedFoldBothAxisOptimalDualValue U fminus fplus s := by
  apply le_min
  · exact abs_le_two_mul_sqrt_of_sq_bothAxis (Nat.cast_nonneg U.m)
      (joinedFoldHorizontalEnergy_nonneg U fminus fplus)
      (vertexInner_self_nonneg_bothAxis U s)
      (joinedFold_responseDifference_sq_le_four_width_sq_horizontalEnergy
        U fminus fplus s h)
  · exact abs_joinedFold_responseDifference_le_verticalOptimalDualValue
      U fminus fplus s h

/-- Explicit vanishing test: if both optimized axes have minimum zero, the
actual copy-response discrepancy is exactly zero. -/
theorem joinedFold_responseDifference_eq_zero_of_bothAxisOptimalDualValue_eq_zero
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus)
    (hz : joinedFoldBothAxisOptimalDualValue U fminus fplus s = 0) :
    vertexInner U fminus s - vertexInner U fplus s = 0 := by
  have hb := abs_joinedFold_responseDifference_le_bothAxisOptimalDualValue
    U fminus fplus s h
  rw [hz] at hb
  exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))

end

end SquareIce.CellGrid.Rect
