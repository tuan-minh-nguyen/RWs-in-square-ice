/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3BoundaryFlux
import SquareIce.Analysis.O3WideMacroBoundaryComparison
import SquareIce.Analysis.O3TileDualComparison

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

/-!
# Boundary support and coordinate bounds for the wide-corrector defect

The local/global stream discrepancy vanishes on every transverse interior
edge. This file writes its squared weighted norm using only boundary edges,
computes the exact boundary mass `2*r`, and retains the resulting factor
`2/r`. Pointwise coordinate formulas then give a `128/r` estimate against
source and macro-field caps. This is a deterministic estimate for the
complete `tileStreamBoundaryDefect`; it does not assert probabilistic
smallness of the caps.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundarySupport

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open CellGrid.Rect

noncomputable section

/-- One on the transverse boundary edges of a rectangle and zero elsewhere. -/
def boundaryEdgeMask (U : Rect) : Edge U → ℝ
  | Sum.inl e => if e.2.val = 0 ∨ e.2.val = U.n then 1 else 0
  | Sum.inr e => if e.1.val = 0 ∨ e.1.val = U.m then 1 else 0

lemma boundaryEdgeMask_nonneg (U : Rect) (e : Edge U) :
    0 ≤ boundaryEdgeMask U e := by
  cases e <;> simp only [boundaryEdgeMask] <;> split <;> norm_num

lemma boundaryEdgeMask_eq_zero_or_one (U : Rect) (e : Edge U) :
    boundaryEdgeMask U e = 0 ∨ boundaryEdgeMask U e = 1 := by
  cases e <;> simp [boundaryEdgeMask] <;> tauto

/-- Weighted energy with every interior edge removed. -/
def boundaryWeightedEnergy (U : Rect) (F : EdgeField U) : ℝ :=
  (area U)⁻¹ * ∑ e : Edge U,
    boundaryEdgeMask U e * edgeWeight U e * F e * F e

lemma boundaryWeightedEnergy_eq_norm_sq_of_vanish
    (U : Rect) (F : EdgeField U)
    (hF : ∀ e, boundaryEdgeMask U e = 0 → F e = 0) :
    boundaryWeightedEnergy U F = ‖F‖ ^ 2 := by
  rw [norm_sq_eq_unnormalizedEnergy]
  unfold boundaryWeightedEnergy unnormalizedEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro e _he
  rcases boundaryEdgeMask_eq_zero_or_one U e with hm | hm
  · rw [hm, hF e hm]
    ring
  · rw [hm]
    ring

/-- The exact local-minus-restricted-global stream discrepancy. -/
def tileStreamDiscrepancy
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (q : Fin N × Fin N) (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr)) : EdgeField (smallSquare r hr) :=
  streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
      (restrictTileEdge N r hN hr q F) -
    restrictTileEdge N r hN hr q
      (streamOperator (largeSquare N r hN hr) g F)

lemma tileStreamDiscrepancy_horizontal_interior
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (q : Fin N × Fin N) (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    (i : Fin r) (j : Fin (r + 1)) (hj0 : j.val ≠ 0) (hjr : j.val ≠ r) :
    tileStreamDiscrepancy N r hN hr q g F (Sum.inl (i, j)) = 0 := by
  exact sub_eq_zero.mpr
    (restrictTile_stream_horizontal_interior N r hN hr q g F i j hj0 hjr).symm

lemma tileStreamDiscrepancy_vertical_interior
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (q : Fin N × Fin N) (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    (i : Fin (r + 1)) (j : Fin r) (hi0 : i.val ≠ 0) (hir : i.val ≠ r) :
    tileStreamDiscrepancy N r hN hr q g F (Sum.inr (i, j)) = 0 := by
  exact sub_eq_zero.mpr
    (restrictTile_stream_vertical_interior N r hN hr q g F i j hi0 hir).symm

/-- Only transverse boundary coordinates contribute to the discrepancy. -/
lemma tileStreamDiscrepancy_eq_boundaryWeightedEnergy
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (q : Fin N × Fin N) (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr)) :
    boundaryWeightedEnergy (smallSquare r hr)
      (tileStreamDiscrepancy N r hN hr q g F) =
      ‖tileStreamDiscrepancy N r hN hr q g F‖ ^ 2 := by
  apply boundaryWeightedEnergy_eq_norm_sq_of_vanish
  intro e he
  cases e with
  | inl x =>
      have hj0 : x.2.val ≠ 0 := by
        intro hj
        simp [boundaryEdgeMask, hj] at he
      have hjr : x.2.val ≠ r := by
        intro hj
        have hn : (smallSquare r hr).n = r := rfl
        simp [boundaryEdgeMask, hj, hn, hr.ne'] at he
      exact tileStreamDiscrepancy_horizontal_interior
        N r hN hr q g F x.1 x.2 hj0 hjr
  | inr x =>
      have hi0 : x.1.val ≠ 0 := by
        intro hi
        simp [boundaryEdgeMask, hi] at he
      have hir : x.1.val ≠ r := by
        intro hi
        have hm : (smallSquare r hr).m = r := rfl
        simp [boundaryEdgeMask, hi, hm, hr.ne'] at he
      exact tileStreamDiscrepancy_vertical_interior
        N r hN hr q g F x.1 x.2 hi0 hir

/-- The entire defect is the sum of boundary-weighted energies. -/
lemma tileStreamBoundaryDefect_eq_boundaryWeightedEnergy
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr)) :
    tileStreamBoundaryDefect N r hN hr g F =
      ∑ q : Fin N × Fin N, tileMass N r hN hr *
        boundaryWeightedEnergy (smallSquare r hr)
          (tileStreamDiscrepancy N r hN hr q g F) := by
  unfold tileStreamBoundaryDefect
  apply Finset.sum_congr rfl
  intro q _hq
  rw [tileStreamDiscrepancy_eq_boundaryWeightedEnergy]
  rfl

lemma boundary_coordWeight_sum {r : ℕ} (hr : 0 < r) :
    (∑ j : Fin (r + 1),
      if j.val = 0 ∨ j.val = r then coordWeight r j else 0) = 1 := by
  classical
  let t : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
  have ht : t ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    exact hr.ne' hv
  have he (j : Fin (r + 1)) :
      (if j.val = 0 ∨ j.val = r then coordWeight r j else 0) =
        (if j = 0 then (1 : ℝ) / 2 else 0) +
          (if j = t then (1 : ℝ) / 2 else 0) := by
    have h0 : j.val = 0 ↔ j = 0 := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have h1 : j.val = r ↔ j = t := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    by_cases h : j = 0
    · subst j
      simp [coordWeight, Ne.symm ht]
    · by_cases h' : j = t
      · subst j
        simp [coordWeight, t, ht]
      · have hv0 : j.val ≠ 0 := fun hv => h (h0.mp hv)
        have hv1 : j.val ≠ r := fun hv => h' (h1.mp hv)
        simp [hv0, hv1, h, h']
  simp_rw [he, Finset.sum_add_distrib]
  simp
  norm_num

lemma horizontal_boundaryMask_weight_sum {r : ℕ} (hr : 0 < r) :
    (∑ e : Fin r × Fin (r + 1),
      (if e.2.val = 0 ∨ e.2.val = r then (1 : ℝ) else 0) * coordWeight r e.2) =
        (r : ℝ) := by
  rw [Fintype.sum_prod_type]
  have he (i : Fin r) (j : Fin (r + 1)) :
      (if j.val = 0 ∨ j.val = r then (1 : ℝ) else 0) * coordWeight r j =
        if j.val = 0 ∨ j.val = r then coordWeight r j else 0 := by
    split <;> simp_all
  calc
    (∑ i : Fin r, ∑ j : Fin (r + 1),
      (if j.val = 0 ∨ j.val = r then (1 : ℝ) else 0) * coordWeight r j) =
        ∑ i : Fin r, ∑ j : Fin (r + 1),
          if j.val = 0 ∨ j.val = r then coordWeight r j else 0 := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact Finset.sum_congr rfl (fun j _hj => he i j)
    _ = ∑ _i : Fin r, (1 : ℝ) := by
      simp_rw [boundary_coordWeight_sum hr]
    _ = (r : ℝ) := by simp

lemma vertical_boundaryMask_weight_sum {r : ℕ} (hr : 0 < r) :
    (∑ e : Fin (r + 1) × Fin r,
      (if e.1.val = 0 ∨ e.1.val = r then (1 : ℝ) else 0) * coordWeight r e.1) =
        (r : ℝ) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have he (j : Fin r) (i : Fin (r + 1)) :
      (if i.val = 0 ∨ i.val = r then (1 : ℝ) else 0) * coordWeight r i =
        if i.val = 0 ∨ i.val = r then coordWeight r i else 0 := by
    split <;> simp_all
  calc
    (∑ j : Fin r, ∑ i : Fin (r + 1),
      (if i.val = 0 ∨ i.val = r then (1 : ℝ) else 0) * coordWeight r i) =
        ∑ j : Fin r, ∑ i : Fin (r + 1),
          if i.val = 0 ∨ i.val = r then coordWeight r i else 0 := by
      apply Finset.sum_congr rfl
      intro j _hj
      exact Finset.sum_congr rfl (fun i _hi => he j i)
    _ = ∑ _j : Fin r, (1 : ℝ) := by
      simp_rw [boundary_coordWeight_sum hr]
    _ = (r : ℝ) := by simp

/-- The exact boundary weight of a side-`r` cell is `2*r`. -/
lemma boundaryMask_weight_sum_smallSquare {r : ℕ} (hr : 0 < r) :
    (∑ e : Edge (smallSquare r hr),
      boundaryEdgeMask (smallSquare r hr) e * edgeWeight (smallSquare r hr) e) =
        2 * (r : ℝ) := by
  rw [Fintype.sum_sum_type]
  change
    (∑ e : Fin r × Fin (r + 1),
      (if e.2.val = 0 ∨ e.2.val = r then (1 : ℝ) else 0) * coordWeight r e.2) +
    (∑ e : Fin (r + 1) × Fin r,
      (if e.1.val = 0 ∨ e.1.val = r then (1 : ℝ) else 0) * coordWeight r e.1) = _
  rw [horizontal_boundaryMask_weight_sum hr, vertical_boundaryMask_weight_sum hr]
  ring

lemma boundaryWeightedEnergy_le_two_inv_mul
    {r : ℕ} (hr : 0 < r) (F : EdgeField (smallSquare r hr))
    {M : ℝ} (hF : ∀ e, F e ^ 2 ≤ M) :
    boundaryWeightedEnergy (smallSquare r hr) F ≤ 2 * (r : ℝ)⁻¹ * M := by
  have hmask (e : Edge (smallSquare r hr)) :
      0 ≤ boundaryEdgeMask (smallSquare r hr) e * edgeWeight (smallSquare r hr) e :=
    mul_nonneg (boundaryEdgeMask_nonneg _ _) (edgeWeight_pos _ _).le
  have hterm (e : Edge (smallSquare r hr)) :
      boundaryEdgeMask (smallSquare r hr) e * edgeWeight (smallSquare r hr) e *
          F e * F e ≤
        M * (boundaryEdgeMask (smallSquare r hr) e *
          edgeWeight (smallSquare r hr) e) := by
    have h := mul_le_mul_of_nonneg_left (hF e) (hmask e)
    nlinarith
  have hsum :
      (∑ e : Edge (smallSquare r hr),
        boundaryEdgeMask (smallSquare r hr) e * edgeWeight (smallSquare r hr) e *
          F e * F e) ≤ M * (2 * (r : ℝ)) := by
    calc
      _ ≤ ∑ e : Edge (smallSquare r hr),
          M * (boundaryEdgeMask (smallSquare r hr) e *
            edgeWeight (smallSquare r hr) e) := Finset.sum_le_sum (fun e _ => hterm e)
      _ = M * ∑ e : Edge (smallSquare r hr),
          boundaryEdgeMask (smallSquare r hr) e * edgeWeight (smallSquare r hr) e := by
        rw [Finset.mul_sum]
      _ = _ := by rw [boundaryMask_weight_sum_smallSquare hr]
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have harea : area (smallSquare r hr) = (r : ℝ) * (r : ℝ) := rfl
  rw [boundaryWeightedEnergy, harea]
  calc
    ((r : ℝ) * (r : ℝ))⁻¹ *
        (∑ e : Edge (smallSquare r hr),
          boundaryEdgeMask (smallSquare r hr) e * edgeWeight (smallSquare r hr) e *
            F e * F e) ≤ ((r : ℝ) * (r : ℝ))⁻¹ * (M * (2 * (r : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * (r : ℝ)⁻¹ * M := by
      field_simp [hrR.ne']

/-- Uniform coordinate bound for the complete tile defect. -/
lemma tileStreamBoundaryDefect_le_two_inv_mul
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    {M : ℝ}
    (hD : ∀ (q : Fin N × Fin N) (e : Edge (smallSquare r hr)),
      tileStreamDiscrepancy N r hN hr q g F e ^ 2 ≤ M) :
    tileStreamBoundaryDefect N r hN hr g F ≤ 2 * (r : ℝ)⁻¹ * M := by
  rw [tileStreamBoundaryDefect_eq_boundaryWeightedEnergy]
  calc
    _ ≤ ∑ q : Fin N × Fin N,
        tileMass N r hN hr * (2 * (r : ℝ)⁻¹ * M) := by
      apply Finset.sum_le_sum
      intro q _hq
      exact mul_le_mul_of_nonneg_left
        (boundaryWeightedEnergy_le_two_inv_mul hr _ (hD q))
        (tileMass_nonneg N r hN hr)
    _ = _ := by
      rw [← Finset.sum_mul, sum_tileMass N r hN hr, one_mul]

lemma inv_coordWeight_le_two {N : ℕ} (i : Fin (N + 1)) :
    (coordWeight N i)⁻¹ ≤ 2 := by
  have hw : (1 : ℝ) / 2 ≤ coordWeight N i := by
    unfold coordWeight
    split <;> norm_num
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hw
  norm_num at hi ⊢
  exact hi

lemma faceA_abs_le {U : Rect} (F : EdgeField U) {A : ℝ}
    (hF : ∀ e, |F e| ≤ A) (x : Face U) :
    |faceA U F x| ≤ A := by
  unfold faceA
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  calc
    |F (Sum.inl (x.1, x.2.castSucc)) + F (Sum.inl (x.1, x.2.succ))| ≤
        |F (Sum.inl (x.1, x.2.castSucc))| + |F (Sum.inl (x.1, x.2.succ))| := abs_add_le _ _
    _ ≤ A + A := add_le_add (hF _) (hF _)
    _ = A * 2 := by ring

lemma faceB_abs_le {U : Rect} (F : EdgeField U) {A : ℝ}
    (hF : ∀ e, |F e| ≤ A) (x : Face U) :
    |faceB U F x| ≤ A := by
  unfold faceB
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  calc
    |F (Sum.inr (x.1.castSucc, x.2)) + F (Sum.inr (x.1.succ, x.2))| ≤
        |F (Sum.inr (x.1.castSucc, x.2))| + |F (Sum.inr (x.1.succ, x.2))| := abs_add_le _ _
    _ ≤ A + A := add_le_add (hF _) (hF _)
    _ = A * 2 := by ring

lemma horizontalIncident_abs_le (U : Rect) (h : Face U → ℝ) (F : EdgeField U)
    {H A : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hh : ∀ z, |h z| ≤ H) (hF : ∀ e, |F e| ≤ A) (e : HEdge U) :
    |horizontalIncident U h F e| ≤ 2 * H * A := by
  have hterm (z : Face U) : |h z * faceB U F z| ≤ H * A := by
    rw [abs_mul]
    exact mul_le_mul (hh z) (faceB_abs_le F hF z) (abs_nonneg _) hH
  have htop : |(if he : e.2.val < U.n then
      h (e.1, ⟨e.2.val, he⟩) * faceB U F (e.1, ⟨e.2.val, he⟩) else 0)| ≤ H * A := by
    split
    · exact hterm _
    · simpa using mul_nonneg hH hA
  have hbottom : |(if he : 0 < e.2.val then
      h (e.1, ⟨e.2.val - 1, by omega⟩) *
        faceB U F (e.1, ⟨e.2.val - 1, by omega⟩) else 0)| ≤ H * A := by
    split
    · exact hterm _
    · simpa using mul_nonneg hH hA
  unfold horizontalIncident
  calc
    _ ≤ |(if he : e.2.val < U.n then
        h (e.1, ⟨e.2.val, he⟩) * faceB U F (e.1, ⟨e.2.val, he⟩) else 0)| +
      |(if he : 0 < e.2.val then
        h (e.1, ⟨e.2.val - 1, by omega⟩) *
          faceB U F (e.1, ⟨e.2.val - 1, by omega⟩) else 0)| := abs_add_le _ _
    _ ≤ H * A + H * A := add_le_add htop hbottom
    _ = 2 * H * A := by ring

lemma verticalIncident_abs_le (U : Rect) (h : Face U → ℝ) (F : EdgeField U)
    {H A : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hh : ∀ z, |h z| ≤ H) (hF : ∀ e, |F e| ≤ A) (e : VEdge U) :
    |verticalIncident U h F e| ≤ 2 * H * A := by
  have hterm (z : Face U) : |h z * faceA U F z| ≤ H * A := by
    rw [abs_mul]
    exact mul_le_mul (hh z) (faceA_abs_le F hF z) (abs_nonneg _) hH
  have hleft : |(if he : 0 < e.1.val then
      h (⟨e.1.val - 1, by omega⟩, e.2) *
        faceA U F (⟨e.1.val - 1, by omega⟩, e.2) else 0)| ≤ H * A := by
    split
    · exact hterm _
    · simpa using mul_nonneg hH hA
  have hright : |(if he : e.1.val < U.m then
      h (⟨e.1.val, he⟩, e.2) * faceA U F (⟨e.1.val, he⟩, e.2) else 0)| ≤ H * A := by
    split
    · exact hterm _
    · simpa using mul_nonneg hH hA
  unfold verticalIncident
  calc
    _ ≤ |(if he : 0 < e.1.val then
        h (⟨e.1.val - 1, by omega⟩, e.2) *
          faceA U F (⟨e.1.val - 1, by omega⟩, e.2) else 0)| +
      |(if he : e.1.val < U.m then
        h (⟨e.1.val, he⟩, e.2) * faceA U F (⟨e.1.val, he⟩, e.2) else 0)| := abs_add_le _ _
    _ ≤ H * A + H * A := add_le_add hleft hright
    _ = 2 * H * A := by ring

lemma streamOperator_horizontal_abs_le (U : Rect) (h : Face U → ℝ) (F : EdgeField U)
    {H A : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hh : ∀ z, |h z| ≤ H) (hF : ∀ e, |F e| ≤ A) (e : HEdge U) :
    |streamOperator U h F (Sum.inl e)| ≤ 4 * H * A := by
  rw [streamOperator_horizontal_apply, abs_mul, abs_neg, abs_inv,
    abs_of_pos (coordWeight_pos e.2)]
  have hi := horizontalIncident_abs_le U h F hH hA hh hF e
  have hw := inv_coordWeight_le_two e.2
  calc
    (coordWeight U.n e.2)⁻¹ * |horizontalIncident U h F e| ≤ 2 * (2 * H * A) :=
      mul_le_mul hw hi (abs_nonneg _) (by norm_num)
    _ = 4 * H * A := by ring

lemma streamOperator_vertical_abs_le (U : Rect) (h : Face U → ℝ) (F : EdgeField U)
    {H A : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hh : ∀ z, |h z| ≤ H) (hF : ∀ e, |F e| ≤ A) (e : VEdge U) :
    |streamOperator U h F (Sum.inr e)| ≤ 4 * H * A := by
  rw [streamOperator_vertical_apply, abs_mul, abs_inv,
    abs_of_pos (coordWeight_pos e.1)]
  have hi := verticalIncident_abs_le U h F hH hA hh hF e
  have hw := inv_coordWeight_le_two e.1
  calc
    (coordWeight U.m e.1)⁻¹ * |verticalIncident U h F e| ≤ 2 * (2 * H * A) :=
      mul_le_mul hw hi (abs_nonneg _) (by norm_num)
    _ = 4 * H * A := by ring

lemma tileStreamDiscrepancy_sq_le_of_caps
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (q : Fin N × Fin N) (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    {H A : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hg : ∀ z, |g z| ≤ H) (hF : ∀ e, |F e| ≤ A)
    (e : Edge (smallSquare r hr)) :
    tileStreamDiscrepancy N r hN hr q g F e ^ 2 ≤ 64 * H ^ 2 * A ^ 2 := by
  have hlocalF (e : Edge (smallSquare r hr)) :
      |restrictTileEdge N r hN hr q F e| ≤ A := hF (tileEdge N r hN hr q e)
  have hlocalg (z : Face (smallSquare r hr)) :
      |restrictTileFace N r hN hr q g z| ≤ H := hg (tileFace N r hN hr q z)
  have hglobal (e : Edge (smallSquare r hr)) :
      |restrictTileEdge N r hN hr q
        (streamOperator (largeSquare N r hN hr) g F) e| ≤ 4 * H * A := by
    cases e with
    | inl x =>
        change |streamOperator (largeSquare N r hN hr) g F
          (Sum.inl (tileIndex q.1 x.1, tileVertexIndex q.2 x.2))| ≤ _
        exact streamOperator_horizontal_abs_le _ _ _ hH hA hg hF _
    | inr x =>
        change |streamOperator (largeSquare N r hN hr) g F
          (Sum.inr (tileVertexIndex q.1 x.1, tileIndex q.2 x.2))| ≤ _
        exact streamOperator_vertical_abs_le _ _ _ hH hA hg hF _
  have hlocal (e : Edge (smallSquare r hr)) :
      |streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
        (restrictTileEdge N r hN hr q F) e| ≤ 4 * H * A := by
    cases e with
    | inl x => exact streamOperator_horizontal_abs_le _ _ _ hH hA hlocalg hlocalF x
    | inr x => exact streamOperator_vertical_abs_le _ _ _ hH hA hlocalg hlocalF x
  have habs : |tileStreamDiscrepancy N r hN hr q g F e| ≤ 8 * H * A := by
    change |streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
        (restrictTileEdge N r hN hr q F) e -
      restrictTileEdge N r hN hr q
        (streamOperator (largeSquare N r hN hr) g F) e| ≤ _
    calc
      _ ≤ |streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g)
          (restrictTileEdge N r hN hr q F) e| +
        |restrictTileEdge N r hN hr q
          (streamOperator (largeSquare N r hN hr) g F) e| := abs_sub _ _
      _ ≤ 4 * H * A + 4 * H * A := add_le_add (hlocal e) (hglobal e)
      _ = 8 * H * A := by ring
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 8 * H * A)).mpr habs
  rw [sq_abs] at hs
  nlinarith

/-- The complete boundary defect with its exact `128/r` cap estimate. -/
theorem tileStreamBoundaryDefect_le_of_caps
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (g : Face (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr))
    {H A : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hg : ∀ z, |g z| ≤ H) (hF : ∀ e, |F e| ≤ A) :
    tileStreamBoundaryDefect N r hN hr g F ≤
      128 * (r : ℝ)⁻¹ * H ^ 2 * A ^ 2 := by
  have h := tileStreamBoundaryDefect_le_two_inv_mul N r hN hr g F
    (fun q e => tileStreamDiscrepancy_sq_le_of_caps N r hN hr q g F hH hA hg hF e)
  nlinarith

end
end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundarySupport
