import SquareIce.Analysis.FiniteCell.CellEnergyResidual
import SquareIce.Analysis.FiniteCell.UnitSlitTransport

/-!
# A scale-free discrete `L⁴` Sobolev estimate on a rectangle

The endpoint half-weights make the one-dimensional telescoping/Cauchy--Schwarz
estimate exact. Applying it in both coordinates controls the fourth vertex
moment by the second vertex moment and the unnormalized Dirichlet energy,
with no radius or cell-cardinality factor.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open FiniteCell.Response.Grid
open FiniteCell FiniteCell.Grid

noncomputable section

/-- Total variation of the squares along a finite chain. -/
def chainAbsSquareIncrement {N : ℕ} (f : Fin (N + 1) → ℝ) : ℝ :=
  ∑ k : Fin N, |f k.succ ^ 2 - f k.castSucc ^ 2|

/-- The endpoint-weighted one-dimensional Sobolev estimate, with no chain-length
constant. No boundary condition is required for this algebraic inequality. -/
theorem chainAbsSquareIncrement_sq_le {N : ℕ} (hN : 0 < N)
    (f : Fin (N + 1) → ℝ) :
    (chainAbsSquareIncrement f) ^ 2 ≤
      4 * (∑ i : Fin (N + 1), coordWeight N i * f i ^ 2) *
        ∑ k : Fin N, (f k.succ - f k.castSucc) ^ 2 := by
  let A : ℝ := ∑ i : Fin (N + 1), coordWeight N i * f i ^ 2
  let D : ℝ := ∑ k : Fin N, (f k.succ - f k.castSucc) ^ 2
  let E : ℝ := ∑ k : Fin N, (f k.succ + f k.castSucc) ^ 2
  have hchain : chainAbsSquareIncrement f =
      ∑ k : Fin N, |f k.succ + f k.castSucc| * |f k.succ - f k.castSucc| := by
    unfold chainAbsSquareIncrement
    apply Finset.sum_congr rfl
    intro k _
    rw [← abs_mul]
    congr 1
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k : Fin N => |f k.succ + f k.castSucc|)
    (fun k : Fin N => |f k.succ - f k.castSucc|)
  simp only [sq_abs] at hcs
  have hcs' : (chainAbsSquareIncrement f) ^ 2 ≤ E * D := by
    simpa only [hchain, E, D] using hcs
  have hadj := sum_adjacent_average_fin hN (fun i => f i ^ 2)
  have hsum : (∑ k : Fin N, (f k.succ ^ 2 + f k.castSucc ^ 2)) = 2 * A := by
    have hadj' : (∑ k : Fin N, (f k.castSucc ^ 2 + f k.succ ^ 2)) / 2 = A := by
      rw [Finset.sum_div]
      exact hadj
    have hbase : (∑ k : Fin N, (f k.castSucc ^ 2 + f k.succ ^ 2)) = 2 * A := by
      linarith
    simpa only [add_comm] using hbase
  have hE : E ≤ 4 * A := by
    calc
      E ≤ ∑ k : Fin N, 2 * (f k.succ ^ 2 + f k.castSucc ^ 2) := by
        apply Finset.sum_le_sum
        intro k _
        nlinarith [sq_nonneg (f k.succ - f k.castSucc)]
      _ = 2 * (∑ k : Fin N, (f k.succ ^ 2 + f k.castSucc ^ 2)) := by
        rw [Finset.mul_sum]
      _ = 4 * A := by rw [hsum]; ring
  have hD : 0 ≤ D := by
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    (chainAbsSquareIncrement f) ^ 2 ≤ E * D := hcs'
    _ ≤ (4 * A) * D := mul_le_mul_of_nonneg_right hE hD
    _ = _ := by rfl

/-- A zero-starting value is bounded by the total variation of the squares. -/
theorem apply_sq_le_chainAbsSquareIncrement {N : ℕ} (f : Fin (N + 1) → ℝ)
    (hf : f 0 = 0) (i : Fin (N + 1)) :
    f i ^ 2 ≤ chainAbsSquareIncrement f := by
  let g : ℕ → ℝ := fun k => if hk : k < N + 1 then f ⟨k, hk⟩ else 0
  have hg0 : g 0 = f 0 := by
    dsimp [g]
  have hgi : g i.val = f i := by
    dsimp [g]
    rw [if_pos i.isLt]
  have hsum : f i ^ 2 = ∑ k ∈ Finset.range i.val, (g (k + 1) ^ 2 - g k ^ 2) := by
    have hs := Finset.sum_range_sub (fun k => g k ^ 2) i.val
    simpa [hgi, hg0, hf] using hs.symm
  have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
  calc
    f i ^ 2 = ∑ k ∈ Finset.range i.val, (g (k + 1) ^ 2 - g k ^ 2) := hsum
    _ ≤ ∑ k ∈ Finset.range i.val, |g (k + 1) ^ 2 - g k ^ 2| := by
      exact Finset.sum_le_sum (fun _ _ => le_abs_self _)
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

/-- An outer-weighted family of chain variations. -/
def weightedChainAbsSquareIncrement {ι : Type*} [Fintype ι] {N : ℕ}
    (w : ι → ℝ) (f : ι → Fin (N + 1) → ℝ) : ℝ :=
  ∑ j, w j * chainAbsSquareIncrement (f j)

/-- Weighted family form of the scale-free chain estimate. The outer weights
are between `1/2` and one, as are the rectangular transverse coordinate weights.
The explicit factor eight includes comparison with an unweighted chain gradient. -/
theorem weightedChainAbsSquareIncrement_sq_le {ι : Type*} [Fintype ι] {N : ℕ}
    (hN : 0 < N) (w : ι → ℝ) (hw0 : ∀ j, 1 / 2 ≤ w j ∧ w j ≤ 1)
    (f : ι → Fin (N + 1) → ℝ) :
    (weightedChainAbsSquareIncrement w f) ^ 2 ≤
      8 * (∑ j, ∑ i : Fin (N + 1), w j * coordWeight N i * (f j i) ^ 2) *
        ∑ j, ∑ k : Fin N, w j * (f j k.succ - f j k.castSucc) ^ 2 := by
  let A : ℝ := ∑ j, ∑ i : Fin (N + 1), w j * coordWeight N i * (f j i) ^ 2
  let D : ℝ := ∑ j, ∑ k : Fin N, w j * (f j k.succ - f j k.castSucc) ^ 2
  let D0 : ℝ := ∑ j, ∑ k : Fin N, (f j k.succ - f j k.castSucc) ^ 2
  let E : ℝ := ∑ j, ∑ k : Fin N, w j * (f j k.succ + f j k.castSucc) ^ 2
  have hchain : weightedChainAbsSquareIncrement w f =
      ∑ j, ∑ k : Fin N, (w j * |f j k.succ + f j k.castSucc|) *
        |f j k.succ - f j k.castSucc| := by
    unfold weightedChainAbsSquareIncrement chainAbsSquareIncrement
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [show f j k.succ ^ 2 - f j k.castSucc ^ 2 =
      (f j k.succ + f j k.castSucc) * (f j k.succ - f j k.castSucc) by ring,
      abs_mul]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : ι × Fin N => w x.1 * |f x.1 x.2.succ + f x.1 x.2.castSucc|)
    (fun x : ι × Fin N => |f x.1 x.2.succ - f x.1 x.2.castSucc|)
  simp only [sq_abs, Fintype.sum_prod_type] at hcs
  have hEcs :
      (∑ j, ∑ k : Fin N, (w j * |f j k.succ + f j k.castSucc|) ^ 2) ≤ E := by
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro k _
    have hw : (w j) ^ 2 ≤ w j := by nlinarith [(hw0 j).1, (hw0 j).2]
    have hs : 0 ≤ (f j k.succ + f j k.castSucc) ^ 2 := sq_nonneg _
    rw [mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right hw hs
  have hD0 : 0 ≤ D0 := by
    apply Finset.sum_nonneg
    intro j _
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs' : (weightedChainAbsSquareIncrement w f) ^ 2 ≤ E * D0 := by
    calc
      (weightedChainAbsSquareIncrement w f) ^ 2 ≤
          (∑ j, ∑ k : Fin N, (w j * |f j k.succ + f j k.castSucc|) ^ 2) * D0 := by
        simpa only [hchain, D0, mul_assoc] using hcs
      _ ≤ E * D0 := mul_le_mul_of_nonneg_right hEcs hD0
  have hE : E ≤ 4 * A := by
    dsimp [E, A]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hadj := sum_adjacent_average_fin hN (fun i => (f j i) ^ 2)
    have hsum : (∑ k : Fin N, (f j k.succ ^ 2 + f j k.castSucc ^ 2)) =
        2 * ∑ i : Fin (N + 1), coordWeight N i * (f j i) ^ 2 := by
      have hadj' : (∑ k : Fin N, (f j k.castSucc ^ 2 + f j k.succ ^ 2)) / 2 =
          ∑ i : Fin (N + 1), coordWeight N i * (f j i) ^ 2 := by
        rw [Finset.sum_div]
        exact hadj
      have hbase : (∑ k : Fin N, (f j k.castSucc ^ 2 + f j k.succ ^ 2)) =
          2 * ∑ i : Fin (N + 1), coordWeight N i * (f j i) ^ 2 := by
        linarith
      simpa only [add_comm] using hbase
    have hwj : 0 ≤ w j := by linarith [(hw0 j).1]
    calc
      (∑ k : Fin N, w j * (f j k.succ + f j k.castSucc) ^ 2) ≤
          ∑ k : Fin N, w j * (2 * (f j k.succ ^ 2 + f j k.castSucc ^ 2)) := by
        apply Finset.sum_le_sum
        intro k _
        apply mul_le_mul_of_nonneg_left _ hwj
        nlinarith [sq_nonneg (f j k.succ - f j k.castSucc)]
      _ = w j * (2 * (∑ k : Fin N, (f j k.succ ^ 2 + f j k.castSucc ^ 2))) := by
        simp only [Finset.mul_sum]
      _ = 4 * (w j * ∑ i : Fin (N + 1), coordWeight N i * (f j i) ^ 2) := by
        rw [hsum]
        ring
      _ = 4 * (∑ i : Fin (N + 1), w j * coordWeight N i * (f j i) ^ 2) := by
        rw [Finset.mul_sum]
        simp only [mul_assoc]
  have hD0le : D0 ≤ 2 * D := by
    dsimp [D0, D]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hw := (hw0 j).1
    nlinarith [sq_nonneg (f j k.succ - f j k.castSucc)]
  have hA : 0 ≤ A := by
    apply Finset.sum_nonneg
    intro j _
    have hwj : 0 ≤ w j := by linarith [(hw0 j).1]
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (mul_nonneg hwj (coordWeight_pos i).le) (sq_nonneg _)
  calc
    (weightedChainAbsSquareIncrement w f) ^ 2 ≤ E * D0 := hcs'
    _ ≤ (4 * A) * D0 := mul_le_mul_of_nonneg_right hE hD0
    _ ≤ (4 * A) * (2 * D) := mul_le_mul_of_nonneg_left hD0le (by positivity)
    _ = _ := by ring


/-- Coordinate weights are bounded below by `1/2`, including at endpoints. -/
lemma one_half_le_coordWeight {N : ℕ} (i : Fin (N + 1)) :
    1 / 2 ≤ coordWeight N i := by
  unfold coordWeight
  split <;> norm_num

/-- The fourth unnormalized vertex moment. -/
def vertexFourth (U : Rect) (f : Vertex U → ℝ) : ℝ :=
  ∑ x, vertexWeight U x * f x ^ 4

/-- Scale-free two-dimensional discrete Sobolev inequality on the actual
weighted rectangle. The only gradient quantity is its unnormalized cell energy. -/
theorem vertexFourth_le_vertexSq_mul_energy (U : Rect) (u : dirichlet U) :
    vertexFourth U u.1 ≤
      4 * vertexSq U u.1 * unnormalizedEnergy U (gradient U u.1) := by
  let X : ℝ := weightedChainAbsSquareIncrement (fun j : Fin (U.n + 1) => coordWeight U.n j)
    (fun _j i => u.1 (i, _j))
  let Y : ℝ := weightedChainAbsSquareIncrement (fun i : Fin (U.m + 1) => coordWeight U.m i)
    (fun _i j => u.1 (_i, j))
  have hX0 : 0 ≤ X := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (coordWeight_pos j).le
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hY0 : 0 ≤ Y := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (coordWeight_pos i).le
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hpoint (i : Fin (U.m + 1)) (j : Fin (U.n + 1)) :
      u.1 (i, j) ^ 4 ≤
        chainAbsSquareIncrement (fun i => u.1 (i, j)) *
          chainAbsSquareIncrement (fun j => u.1 (i, j)) := by
    have hx := apply_sq_le_chainAbsSquareIncrement (fun i => u.1 (i, j))
      (u.2 (0, j) (Or.inl rfl)) i
    have hy := apply_sq_le_chainAbsSquareIncrement (fun j => u.1 (i, j))
      (u.2 (i, 0) (Or.inr (Or.inr (Or.inl rfl)))) j
    have hx0 : 0 ≤ chainAbsSquareIncrement (fun i => u.1 (i, j)) :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    calc
      u.1 (i, j) ^ 4 = u.1 (i, j) ^ 2 * u.1 (i, j) ^ 2 := by ring
      _ ≤ _ := mul_le_mul hx hy (sq_nonneg _) hx0
  have hprod : Y * X = ∑ i : Fin (U.m + 1), ∑ j : Fin (U.n + 1),
      coordWeight U.m i * coordWeight U.n j *
        (chainAbsSquareIncrement (fun i => u.1 (i, j)) *
          chainAbsSquareIncrement (fun j => u.1 (i, j))) := by
    dsimp [X, Y, weightedChainAbsSquareIncrement]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hfour : vertexFourth U u.1 ≤ Y * X := by
    rw [hprod]
    unfold vertexFourth
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have hw : 0 ≤ coordWeight U.m i * coordWeight U.n j :=
      mul_nonneg (coordWeight_pos i).le (coordWeight_pos j).le
    have hp := mul_le_mul_of_nonneg_left (hpoint i j) hw
    simpa only [vertexWeight, mul_assoc] using hp
  have hX2 : X ^ 2 ≤ 8 * vertexSq U u.1 * horizontalEnergy U (gradient U u.1) := by
    have h := weightedChainAbsSquareIncrement_sq_le U.hm
      (fun j : Fin (U.n + 1) => coordWeight U.n j)
      (fun j => ⟨one_half_le_coordWeight j, coordWeight_le_one j⟩)
      (fun _j i => u.1 (i, _j))
    change X ^ 2 ≤ _ at h
    have hA : (∑ j : Fin (U.n + 1), ∑ i : Fin (U.m + 1),
        coordWeight U.n j * coordWeight U.m i * u.1 (i, j) ^ 2) = vertexSq U u.1 := by
      unfold vertexSq
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      simp only [vertexWeight]
      ring
    have hB : (∑ j : Fin (U.n + 1), ∑ k : Fin U.m,
        coordWeight U.n j * (u.1 (k.succ, j) - u.1 (k.castSucc, j)) ^ 2) =
          horizontalEnergy U (gradient U u.1) := by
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
  have hY2 : Y ^ 2 ≤ 8 * vertexSq U u.1 * verticalEnergy U (gradient U u.1) := by
    have h := weightedChainAbsSquareIncrement_sq_le U.hn
      (fun i : Fin (U.m + 1) => coordWeight U.m i)
      (fun i => ⟨one_half_le_coordWeight i, coordWeight_le_one i⟩)
      (fun _i j => u.1 (_i, j))
    change Y ^ 2 ≤ _ at h
    have hA : (∑ i : Fin (U.m + 1), ∑ j : Fin (U.n + 1),
        coordWeight U.m i * coordWeight U.n j * u.1 (i, j) ^ 2) = vertexSq U u.1 := by
      unfold vertexSq
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [vertexWeight]
      ring
    have hB : (∑ i : Fin (U.m + 1), ∑ k : Fin U.n,
        coordWeight U.m i * (u.1 (i, k.succ) - u.1 (i, k.castSucc)) ^ 2) =
          verticalEnergy U (gradient U u.1) := by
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
  have hA : 0 ≤ vertexSq U u.1 := by
    apply Finset.sum_nonneg
    intro x _
    simpa only [pow_two, mul_assoc] using
      mul_nonneg (vertexWeight_pos U x).le (sq_nonneg (u.1 x))
  have hBx : 0 ≤ horizontalEnergy U (gradient U u.1) := horizontalEnergy_nonneg _ _
  have hBy : 0 ≤ verticalEnergy U (gradient U u.1) := verticalEnergy_nonneg _ _
  have hcoef : 0 ≤ 8 * vertexSq U u.1 * verticalEnergy U (gradient U u.1) := by positivity
  have hsq : (Y * X) ^ 2 ≤
      (4 * vertexSq U u.1 *
        (horizontalEnergy U (gradient U u.1) + verticalEnergy U (gradient U u.1))) ^ 2 := by
    have hmul := mul_le_mul hY2 hX2 (sq_nonneg X) hcoef
    calc
      (Y * X) ^ 2 = Y ^ 2 * X ^ 2 := by ring
      _ ≤ (8 * vertexSq U u.1 * verticalEnergy U (gradient U u.1)) *
          (8 * vertexSq U u.1 * horizontalEnergy U (gradient U u.1)) := hmul
      _ ≤ (4 * vertexSq U u.1 *
          (horizontalEnergy U (gradient U u.1) + verticalEnergy U (gradient U u.1))) ^ 2 := by
        nlinarith [sq_nonneg (horizontalEnergy U (gradient U u.1) -
          verticalEnergy U (gradient U u.1)), sq_nonneg (vertexSq U u.1)]
  have hright : 0 ≤ 4 * vertexSq U u.1 *
      (horizontalEnergy U (gradient U u.1) + verticalEnergy U (gradient U u.1)) := by positivity
  have hYX : Y * X ≤ 4 * vertexSq U u.1 *
      (horizontalEnergy U (gradient U u.1) + verticalEnergy U (gradient U u.1)) :=
    (sq_le_sq₀ (mul_nonneg hY0 hX0) hright).mp hsq
  rw [unnormalizedEnergy_eq]
  exact hfour.trans (hYX.trans (le_of_eq (by ring)))


/-- Normalized corollary after zero-boundary Poincare. The displayed rectangle
powers are exact; no finite-cardinality norm equivalence is used. -/
theorem vertexFourth_le_width_sq_area_sq_gradient_four (U : Rect) (u : dirichlet U) :
    vertexFourth U u.1 ≤
      4 * (U.m : ℝ) ^ 2 * (area U) ^ 2 * ‖gradient U u.1‖ ^ 4 := by
  have hE : 0 ≤ unnormalizedEnergy U (gradient U u.1) := by
    rw [unnormalizedEnergy_eq]
    exact add_nonneg (horizontalEnergy_nonneg _ _) (verticalEnergy_nonneg _ _)
  have hvs : vertexSq U u.1 ≤ (U.m : ℝ) ^ 2 * unnormalizedEnergy U (gradient U u.1) := by
    calc
      vertexSq U u.1 ≤ (U.m : ℝ) ^ 2 * horizontalEnergy U (gradient U u.1) :=
        vertexSq_dirichlet_le_horizontal U u
      _ ≤ (U.m : ℝ) ^ 2 * unnormalizedEnergy U (gradient U u.1) := by
        rw [unnormalizedEnergy_eq]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (verticalEnergy_nonneg _ _))
          (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hvs hE) (by norm_num : (0 : ℝ) ≤ 4)
  have hnorm : unnormalizedEnergy U (gradient U u.1) = area U * ‖gradient U u.1‖ ^ 2 := by
    rw [norm_sq_eq_unnormalizedEnergy]
    field_simp [ne_of_gt (area_pos U)]
  calc
    vertexFourth U u.1 ≤ 4 * vertexSq U u.1 * unnormalizedEnergy U (gradient U u.1) :=
      vertexFourth_le_vertexSq_mul_energy U u
    _ ≤ 4 * ((U.m : ℝ) ^ 2 * unnormalizedEnergy U (gradient U u.1)) *
        unnormalizedEnergy U (gradient U u.1) := by
      simpa only [mul_assoc] using hmul
    _ = 4 * (U.m : ℝ) ^ 2 * (area U) ^ 2 * ‖gradient U u.1‖ ^ 4 := by
      rw [hnorm]
      ring


/-- The explicit constant-trial coefficient for the minimizing corrector. -/
noncomputable def correctorGradientConstant (ν δ : ℝ) : ℝ :=
  2 * ((1 + ν⁻¹ ^ 2) * (2 + 8 * δ ^ 2) + 1)

/-- Constant-trial control of the actual rectangular minimizing corrector,
uniformly over all face data with the displayed bound. No cell-response or
statistical identity is used. -/
theorem celmassG_norm_sq_le_correctorGradientConstant (U : Rect)
    (g : Face U → ℝ) {δ : ℝ} (hδ : ∀ x, |g x| ≤ δ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ‖celmassG U g ν hν P‖ ^ 2 ≤ correctorGradientConstant ν δ * ‖P‖ ^ 2 := by
  let K := streamOperator U g
  let c := datumConstant U
  let X := primalMinimizer ν hν K c (potZero U) (solZero U) P
  let F := WithLp.fst X
  let p := WithLp.fst P
  let q := WithLp.snd P
  let C : ℝ := 2 + 8 * δ ^ 2
  let A := ‖c p‖ ^ 2
  let B := ‖c q - K (c p)‖ ^ 2
  have hunit := FiniteCell.UnitSlitTransport.grid_unitEnergy_le_height_bound U g hδ P
  simp only [streamEnergy, inv_one, one_mul] at hunit
  change A + B ≤ C * ‖P‖ ^ 2 at hunit
  have hmin := primalMinimizer_energy_le ν hν K c (potZero U) (solZero U) P 0
    (pairSubspace (potZero U) (solZero U)).zero_mem
  simp only [add_zero] at hmin
  have hF0 : ν * ‖F‖ ^ 2 ≤ streamEnergy ν K X := by
    unfold streamEnergy
    exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hν.le) (sq_nonneg _))
  have hconst : streamEnergy ν K (constantMap c P) ≤ (ν + ν⁻¹) * (C * ‖P‖ ^ 2) := by
    have hA : 0 ≤ A := sq_nonneg _
    have hB : 0 ≤ B := sq_nonneg _
    change ν * A + ν⁻¹ * B ≤ (ν + ν⁻¹) * (C * ‖P‖ ^ 2)
    calc
      ν * A + ν⁻¹ * B ≤ ν * (A + B) + ν⁻¹ * (A + B) := by
        nlinarith [mul_nonneg hν.le hB, mul_nonneg (inv_nonneg.mpr hν.le) hA]
      _ = (ν + ν⁻¹) * (A + B) := by ring
      _ ≤ (ν + ν⁻¹) * (C * ‖P‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hunit (add_nonneg hν.le (inv_nonneg.mpr hν.le))
  have hF : ‖F‖ ^ 2 ≤ (1 + ν⁻¹ ^ 2) * C * ‖P‖ ^ 2 := by
    have htotal : ν * ‖F‖ ^ 2 ≤ (ν + ν⁻¹) * (C * ‖P‖ ^ 2) :=
      hF0.trans (hmin.trans hconst)
    calc
      ‖F‖ ^ 2 = ν⁻¹ * (ν * ‖F‖ ^ 2) := by field_simp [hν.ne']
      _ ≤ ν⁻¹ * ((ν + ν⁻¹) * (C * ‖P‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hν.le)
      _ = (1 + ν⁻¹ ^ 2) * C * ‖P‖ ^ 2 := by field_simp [hν.ne']
  have hp : ‖p‖ ^ 2 ≤ ‖P‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hG : celmassG U g ν hν P = F - c p := by rfl
  rw [hG, correctorGradientConstant]
  change ‖F - c p‖ ^ 2 ≤ 2 * ((1 + ν⁻¹ ^ 2) * C + 1) * ‖P‖ ^ 2
  calc
    ‖F - c p‖ ^ 2 ≤ (‖F‖ + ‖c p‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    _ ≤ 2 * (‖F‖ ^ 2 + ‖c p‖ ^ 2) := add_sq_le
    _ ≤ 2 * ((1 + ν⁻¹ ^ 2) * C * ‖P‖ ^ 2 + ‖P‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add hF (by
        rw [show ‖c p‖ ^ 2 = ‖p‖ ^ 2 from
          FiniteCell.Response.Grid.datumConstant_norm_sq U p]
        exact hp)
    _ = 2 * ((1 + ν⁻¹ ^ 2) * C + 1) * ‖P‖ ^ 2 := by ring


/-- The constant-trial coefficient is nonnegative. -/
lemma correctorGradientConstant_nonneg (ν δ : ℝ) :
    0 ≤ correctorGradientConstant ν δ := by
  unfold correctorGradientConstant
  positivity

/-- Fourth-power form of the deterministic constant-trial estimate. -/
theorem celmassG_norm_four_le_correctorGradientConstant_sq (U : Rect)
    (g : Face U → ℝ) {δ : ℝ} (hδ : ∀ x, |g x| ≤ δ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ‖celmassG U g ν hν P‖ ^ 4 ≤
      (correctorGradientConstant ν δ) ^ 2 * ‖P‖ ^ 4 := by
  have h := celmassG_norm_sq_le_correctorGradientConstant U g hδ ν hν P
  have hpow := pow_le_pow_left₀ (sq_nonneg ‖celmassG U g ν hν P‖) h 2
  calc
    ‖celmassG U g ν hν P‖ ^ 4 = (‖celmassG U g ν hν P‖ ^ 2) ^ 2 := by ring
    _ ≤ (correctorGradientConstant ν δ * ‖P‖ ^ 2) ^ 2 := hpow
    _ = (correctorGradientConstant ν δ) ^ 2 * ‖P‖ ^ 4 := by ring

/-- At the actual `celmass2` datum, the fourth cell-gradient moment has the
source's explicit `s⁴` comparison. -/
theorem celmassG_norm_four_le_four_const_sq_s_four (U : Rect)
    (g : Face U → ℝ) {δ : ℝ} (hδ : ∀ x, |g x| ≤ δ)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 1 ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    ‖celmassG U g ν hν (FiniteCell.pair p (s • p))‖ ^ 4 ≤
      4 * (correctorGradientConstant ν δ) ^ 2 * s ^ 4 := by
  let P : Datum2 := FiniteCell.pair p (s • p)
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hP2 : ‖P‖ ^ 2 = 1 + s ^ 2 := by
    dsimp [P]
    rw [norm_pair_sq]
    simp only [norm_smul, Real.norm_eq_abs,
      abs_of_pos hs0]
    nlinarith [hp]
  have hP4 : ‖P‖ ^ 4 ≤ 4 * s ^ 4 := by
    calc
      ‖P‖ ^ 4 = (‖P‖ ^ 2) ^ 2 := by ring
      _ = (1 + s ^ 2) ^ 2 := by rw [hP2]
      _ ≤ (2 * s ^ 2) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) _ 2
        nlinarith [sq_nonneg s]
      _ = 4 * s ^ 4 := by ring
  have h := celmassG_norm_four_le_correctorGradientConstant_sq U g hδ ν hν P
  change ‖celmassG U g ν hν P‖ ^ 4 ≤
    4 * (correctorGradientConstant ν δ) ^ 2 * s ^ 4
  calc
    _ ≤ (correctorGradientConstant ν δ) ^ 2 * ‖P‖ ^ 4 := h
    _ ≤ (correctorGradientConstant ν δ) ^ 2 * (4 * s ^ 4) :=
      mul_le_mul_of_nonneg_left hP4 (sq_nonneg _)
    _ = _ := by ring

end

end SquareIce.CellGrid.Rect
