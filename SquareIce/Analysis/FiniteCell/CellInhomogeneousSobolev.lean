import SquareIce.Analysis.FiniteCell.CellDirichletSobolevL4
import SquareIce.Analysis.JoinedCell.BoundaryResidualRecursion

set_option warningAsError true

/-!
# Sobolev estimate with unrestricted boundary values

The weighted mean of the squared field replaces the zero-boundary input in
the one-dimensional chain estimate. Applying this estimate in both
directions proves the scale-independent inhomogeneous fourth-moment
inequality needed in Step 2 of the manuscript's maximum estimate.
The joined graph has its actual doubled boundary weights. No source
equation, small boundary residual, or probability hypothesis is used here.

Source: paper/main.tex, Lemma lem:cell.maximum, Step 2.
The chain and energy estimates are reused from CellDirichletSobolevL4.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open FiniteCell.Response.Grid
open FiniteCell FiniteCell.Grid
open SquareIce.CellMoserConvex

noncomputable section

private theorem chain_square_sub_zero_abs_le {N : ℕ} (f : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) :
    |f i ^ 2 - f 0 ^ 2| ≤ chainAbsSquareIncrement f := by
  let g : ℕ → ℝ := fun k => if hk : k < N + 1 then f ⟨k, hk⟩ else 0
  have hg0 : g 0 = f 0 := by
    dsimp [g]
  have hgi : g i.val = f i := by
    dsimp [g]
    rw [if_pos i.isLt]
  have hsum : f i ^ 2 - f 0 ^ 2 = ∑ k ∈ Finset.range i.val, (g (k + 1) ^ 2 - g k ^ 2) := by
    have hs := Finset.sum_range_sub (fun k => g k ^ 2) i.val
    simpa [hgi, hg0] using hs.symm
  have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
  calc
    |f i ^ 2 - f 0 ^ 2| = |∑ k ∈ Finset.range i.val, (g (k + 1) ^ 2 - g k ^ 2)| := by rw [hsum]
    _ ≤ ∑ k ∈ Finset.range i.val, |g (k + 1) ^ 2 - g k ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, |g (k + 1) ^ 2 - g k ^ 2| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      exact fun _ _ _ => abs_nonneg _
    _ = chainAbsSquareIncrement f := by
      unfold chainAbsSquareIncrement
      symm
      calc
        (∑ k : Fin N, |f k.succ ^ 2 - f k.castSucc ^ 2|) =
            ∑ k : Fin N, |g (k.val + 1) ^ 2 - g k.val ^ 2| := by
          apply Finset.sum_congr rfl
          intro k _
          have hk0 : k.val < N + 1 := Nat.lt_succ_of_lt k.isLt
          have hk1 : k.val + 1 < N + 1 := Nat.succ_lt_succ k.isLt
          have hs : (⟨k.val + 1, hk1⟩ : Fin (N + 1)) = k.succ := by
            apply Fin.ext
            rfl
          have hc : (⟨k.val, hk0⟩ : Fin (N + 1)) = k.castSucc := by
            apply Fin.ext
            rfl
          simp only [g, hk0, hk1, dite_true]
          rw [hs, hc]
        _ = ∑ k ∈ Finset.range N, |g (k + 1) ^ 2 - g k ^ 2| :=
          Fin.sum_univ_eq_sum_range
            (fun k : ℕ => |g (k + 1) ^ 2 - g k ^ 2|) N

/-- A pointwise bound by the actual chain mean and twice the total variation
of the squares, valid for every boundary datum. -/
theorem chain_sq_le_mean_add_variation {N : ℕ} (hN : 0 < N)
    (f : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    f i ^ 2 ≤ (N : ℝ)⁻¹ *
      (∑ j : Fin (N + 1), coordWeight N j * f j ^ 2) +
      2 * chainAbsSquareIncrement f := by
  have hp (j : Fin (N + 1)) :
      f i ^ 2 ≤ f j ^ 2 + 2 * chainAbsSquareIncrement f := by
    have hi := le_trans (le_abs_self (f i ^ 2 - f 0 ^ 2))
      (chain_square_sub_zero_abs_le f i)
    have hj := le_trans (neg_le_abs (f j ^ 2 - f 0 ^ 2))
      (chain_square_sub_zero_abs_le f j)
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_left (hp j) (coordWeight_pos j).le)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    coordWeight_sum hN] at hs
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm : (N : ℝ) * ((N : ℝ)⁻¹ *
      (∑ j : Fin (N + 1), coordWeight N j * f j ^ 2)) =
      ∑ j : Fin (N + 1), coordWeight N j * f j ^ 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  have hscaled : (N : ℝ) * f i ^ 2 ≤ (N : ℝ) *
      ((N : ℝ)⁻¹ * (∑ j : Fin (N + 1), coordWeight N j * f j ^ 2) +
        2 * chainAbsSquareIncrement f) := by
    rw [mul_add, hm]
    exact hs
  exact le_of_mul_le_mul_left hscaled hn

/-- The inhomogeneous discrete fourth-moment bound on a square, with arbitrary
vertex values and the manuscript's endpoint half-weights. -/
theorem vertexFourth_le_inhomogeneous_square (U : Rect) (hU : U.m = U.n)
    (f : Vertex U → ℝ) :
    vertexFourth U f ≤
      2 * (U.m : ℝ)⁻¹ ^ 2 * vertexSq U f ^ 2 +
      32 * vertexSq U f * unnormalizedEnergy U (gradient U f) := by
  let X : ℝ := weightedChainAbsSquareIncrement (fun j : Fin (U.n + 1) => coordWeight U.n j)
    (fun j i => f (i, j))
  let Y : ℝ := weightedChainAbsSquareIncrement (fun i : Fin (U.m + 1) => coordWeight U.m i)
    (fun i j => f (i, j))
  let R : Fin (U.n + 1) → ℝ := fun j =>
    (U.m : ℝ)⁻¹ * (∑ i : Fin (U.m + 1), coordWeight U.m i * f (i, j) ^ 2) +
      2 * chainAbsSquareIncrement (fun i => f (i, j))
  let C : Fin (U.m + 1) → ℝ := fun i =>
    (U.n : ℝ)⁻¹ * (∑ j : Fin (U.n + 1), coordWeight U.n j * f (i, j) ^ 2) +
      2 * chainAbsSquareIncrement (fun j => f (i, j))
  have hpoint (i : Fin (U.m + 1)) (j : Fin (U.n + 1)) :
      f (i, j) ^ 4 ≤ R j * C i := by
    have hx : f (i, j) ^ 2 ≤ R j :=
      chain_sq_le_mean_add_variation U.hm (fun i => f (i, j)) i
    have hy : f (i, j) ^ 2 ≤ C i :=
      chain_sq_le_mean_add_variation U.hn (fun j => f (i, j)) j
    rw [show f (i, j) ^ 4 = f (i, j) ^ 2 * f (i, j) ^ 2 by ring]
    exact mul_le_mul hx hy (sq_nonneg _) ((sq_nonneg _).trans hx)
  have hfour : vertexFourth U f ≤
      (∑ i, coordWeight U.m i * C i) * (∑ j, coordWeight U.n j * R j) := by
    unfold vertexFourth
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hp := mul_le_mul_of_nonneg_left (hpoint i j)
      (mul_nonneg (coordWeight_pos i).le (coordWeight_pos j).le)
    simp only [vertexWeight]
    calc
      (coordWeight U.m i * coordWeight U.n j) * f (i, j) ^ 4 ≤
          (coordWeight U.m i * coordWeight U.n j) * (R j * C i) := hp
      _ = (coordWeight U.m i * C i) * (coordWeight U.n j * R j) := by ring
  have hR : (∑ j, coordWeight U.n j * R j) =
      (U.m : ℝ)⁻¹ * vertexSq U f + 2 * X := by
    have hmean :
        (∑ j, coordWeight U.n j * ((U.m : ℝ)⁻¹ *
          ∑ i : Fin (U.m + 1), coordWeight U.m i * f (i, j) ^ 2)) =
        (U.m : ℝ)⁻¹ * vertexSq U f := by
      unfold vertexSq
      rw [Fintype.sum_prod_type]
      have hswap : (∑ i : Fin (U.m + 1), ∑ j : Fin (U.n + 1),
          vertexWeight U (i, j) * f (i, j) * f (i, j)) =
          ∑ j : Fin (U.n + 1), ∑ i : Fin (U.m + 1),
            vertexWeight U (i, j) * f (i, j) * f (i, j) := Finset.sum_comm
      rw [hswap]
      calc
        _ = ∑ j, (U.m : ℝ)⁻¹ * (∑ i : Fin (U.m + 1),
            coordWeight U.n j * (coordWeight U.m i * f (i, j) ^ 2)) := by
          apply Finset.sum_congr rfl
          intro j _
          calc
            coordWeight U.n j * ((U.m : ℝ)⁻¹ *
                ∑ i : Fin (U.m + 1), coordWeight U.m i * f (i, j) ^ 2) =
                (U.m : ℝ)⁻¹ * (coordWeight U.n j *
                  ∑ i : Fin (U.m + 1), coordWeight U.m i * f (i, j) ^ 2) := by ring
            _ = (U.m : ℝ)⁻¹ * (∑ i : Fin (U.m + 1),
                coordWeight U.n j * (coordWeight U.m i * f (i, j) ^ 2)) := by
              congr 1
              rw [Finset.mul_sum]
        _ = (U.m : ℝ)⁻¹ * (∑ j, ∑ i : Fin (U.m + 1),
            coordWeight U.n j * (coordWeight U.m i * f (i, j) ^ 2)) := by
          rw [Finset.mul_sum]
        _ = (U.m : ℝ)⁻¹ * (∑ j : Fin (U.n + 1), ∑ i : Fin (U.m + 1),
            vertexWeight U (i, j) * f (i, j) * f (i, j)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          simp only [vertexWeight]
          ring
    have hvariation :
        (∑ j, coordWeight U.n j *
          (2 * chainAbsSquareIncrement (fun i => f (i, j)))) = 2 * X := by
      dsimp only [X, weightedChainAbsSquareIncrement]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc
      (∑ j, coordWeight U.n j * R j) =
          (∑ j, coordWeight U.n j * ((U.m : ℝ)⁻¹ *
            ∑ i : Fin (U.m + 1), coordWeight U.m i * f (i, j) ^ 2)) +
          ∑ j, coordWeight U.n j *
            (2 * chainAbsSquareIncrement (fun i => f (i, j))) := by
        dsimp only [R]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (U.m : ℝ)⁻¹ * vertexSq U f + 2 * X := by rw [hmean, hvariation]
  have hC : (∑ i, coordWeight U.m i * C i) =
      (U.n : ℝ)⁻¹ * vertexSq U f + 2 * Y := by
    have hmean :
        (∑ i, coordWeight U.m i * ((U.n : ℝ)⁻¹ *
          ∑ j : Fin (U.n + 1), coordWeight U.n j * f (i, j) ^ 2)) =
        (U.n : ℝ)⁻¹ * vertexSq U f := by
      unfold vertexSq
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ i, (U.n : ℝ)⁻¹ * (∑ j : Fin (U.n + 1),
            coordWeight U.m i * (coordWeight U.n j * f (i, j) ^ 2)) := by
          apply Finset.sum_congr rfl
          intro i _
          calc
            coordWeight U.m i * ((U.n : ℝ)⁻¹ *
                ∑ j : Fin (U.n + 1), coordWeight U.n j * f (i, j) ^ 2) =
                (U.n : ℝ)⁻¹ * (coordWeight U.m i *
                  ∑ j : Fin (U.n + 1), coordWeight U.n j * f (i, j) ^ 2) := by ring
            _ = (U.n : ℝ)⁻¹ * (∑ j : Fin (U.n + 1),
                coordWeight U.m i * (coordWeight U.n j * f (i, j) ^ 2)) := by
              congr 1
              rw [Finset.mul_sum]
        _ = (U.n : ℝ)⁻¹ * (∑ i, ∑ j : Fin (U.n + 1),
            coordWeight U.m i * (coordWeight U.n j * f (i, j) ^ 2)) := by
          rw [Finset.mul_sum]
        _ = (U.n : ℝ)⁻¹ * (∑ i : Fin (U.m + 1), ∑ j : Fin (U.n + 1),
            vertexWeight U (i, j) * f (i, j) * f (i, j)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          simp only [vertexWeight]
          ring
    have hvariation :
        (∑ i, coordWeight U.m i *
          (2 * chainAbsSquareIncrement (fun j => f (i, j)))) = 2 * Y := by
      dsimp only [Y, weightedChainAbsSquareIncrement]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    calc
      (∑ i, coordWeight U.m i * C i) =
          (∑ i, coordWeight U.m i * ((U.n : ℝ)⁻¹ *
            ∑ j : Fin (U.n + 1), coordWeight U.n j * f (i, j) ^ 2)) +
          ∑ i, coordWeight U.m i *
            (2 * chainAbsSquareIncrement (fun j => f (i, j))) := by
        dsimp only [C]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (U.n : ℝ)⁻¹ * vertexSq U f + 2 * Y := by rw [hmean, hvariation]
  have hX2 : X ^ 2 ≤ 8 * vertexSq U f * horizontalEnergy U (gradient U f) := by
    have h := weightedChainAbsSquareIncrement_sq_le U.hm
      (fun j : Fin (U.n + 1) => coordWeight U.n j)
      (fun j => ⟨one_half_le_coordWeight j, coordWeight_le_one j⟩)
      (fun _j i => f (i, _j))
    change X ^ 2 ≤ _ at h
    have hA : (∑ j : Fin (U.n + 1), ∑ i : Fin (U.m + 1),
        coordWeight U.n j * coordWeight U.m i * f (i, j) ^ 2) = vertexSq U f := by
      unfold vertexSq
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      simp only [vertexWeight]
      ring
    have hB : (∑ j : Fin (U.n + 1), ∑ k : Fin U.m,
        coordWeight U.n j * (f (k.succ, j) - f (k.castSucc, j)) ^ 2) =
          horizontalEnergy U (gradient U f) := by
      unfold horizontalEnergy
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [gradient_h]
      ring
    rw [hA, hB] at h
    exact h
  have hY2 : Y ^ 2 ≤ 8 * vertexSq U f * verticalEnergy U (gradient U f) := by
    have h := weightedChainAbsSquareIncrement_sq_le U.hn
      (fun i : Fin (U.m + 1) => coordWeight U.m i)
      (fun i => ⟨one_half_le_coordWeight i, coordWeight_le_one i⟩)
      (fun _i j => f (_i, j))
    change Y ^ 2 ≤ _ at h
    have hA : (∑ i : Fin (U.m + 1), ∑ j : Fin (U.n + 1),
        coordWeight U.m i * coordWeight U.n j * f (i, j) ^ 2) = vertexSq U f := by
      unfold vertexSq
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [vertexWeight]
      ring
    have hB : (∑ i : Fin (U.m + 1), ∑ k : Fin U.n,
        coordWeight U.m i * (f (i, k.succ) - f (i, k.castSucc)) ^ 2) =
          verticalEnergy U (gradient U f) := by
      unfold verticalEnergy
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      rw [gradient_v]
      ring
    rw [hA, hB] at h
    exact h
  rw [hC, hR, ← hU] at hfour
  let M : ℝ := (U.m : ℝ)⁻¹ * vertexSq U f
  have hprod : (M + 2 * Y) * (M + 2 * X) ≤
      2 * M ^ 2 + 4 * X ^ 2 + 4 * Y ^ 2 := by
    nlinarith [sq_nonneg (X - Y), sq_nonneg (M - 2 * X),
      sq_nonneg (M - 2 * Y)]
  have hfour' : vertexFourth U f ≤ 2 * M ^ 2 + 4 * X ^ 2 + 4 * Y ^ 2 :=
    hfour.trans hprod
  rw [unnormalizedEnergy_eq]
  dsimp [M] at hfour'
  rw [mul_pow] at hfour'
  nlinarith only [hfour', hX2, hY2]

end

end SquareIce.CellGrid.Rect
