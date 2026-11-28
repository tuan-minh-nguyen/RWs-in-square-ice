/- Exact trace and cyclic-sum evaluation for the balanced two-row transfer matrix. -/
import SquareIce.TorusLimit.NativeBalancedTwoRowExact

open scoped BigOperators
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedTwoRowExact

open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexRowTrace

noncomputable section

/-- The two-state transfer matrix for balanced two-row configurations. -/
def twoRowTransfer : Matrix Bool Bool ℕ := fun a b => if a = b then 2 else 1

/-- Sum of every matrix entry. -/
def matrixTotal {S : Type*} [Fintype S] (A : Matrix S S ℕ) : ℕ :=
  ∑ i, ∑ j, A i j

lemma twoRowTransfer_isSymm : twoRowTransfer.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  cases i <;> cases j <;> rfl

lemma trace_twoRowTransfer_mul (A : Matrix Bool Bool ℕ) (hA : A.IsSymm) :
    Matrix.trace (twoRowTransfer * A) = Matrix.trace A + matrixTotal A := by
  have hft : A true false = A false true := hA.apply false true
  simp [Matrix.trace, matrixTotal, Matrix.mul_apply, twoRowTransfer]
  rw [hft]
  ring

lemma matrixTotal_twoRowTransfer_mul (A : Matrix Bool Bool ℕ) :
    matrixTotal (twoRowTransfer * A) = 3 * matrixTotal A := by
  simp [matrixTotal, Matrix.mul_apply, twoRowTransfer]
  ring

lemma matrixTotal_twoRowTransfer_pow (N : ℕ) :
    matrixTotal (twoRowTransfer ^ N) = 2 * 3 ^ N := by
  induction N with
  | zero =>
      simp [matrixTotal, Matrix.one_apply]
  | succ N ih =>
      rw [pow_succ', matrixTotal_twoRowTransfer_mul, ih, pow_succ]
      ring

/-- Exact trace formula `tr(W^N)=3^N+1`, with no division. -/
theorem trace_twoRowTransfer_pow (N : ℕ) :
    Matrix.trace (twoRowTransfer ^ N) = 3 ^ N + 1 := by
  induction N with
  | zero =>
      simp [Matrix.trace]
  | succ N ih =>
      rw [pow_succ', trace_twoRowTransfer_mul _ (twoRowTransfer_isSymm.pow N),
        ih, matrixTotal_twoRowTransfer_pow, pow_succ]
      ring

/-- Reindex a cyclic predecessor product as the root trace expansion's successor product. -/
theorem prod_prv_eq_prod_nxt_nat {S : Type*} (A : S → S → ℕ)
    {M : ℕ} (x : Fin M → S) :
    ∏ j : Fin M, A (x (prv j)) (x j) = ∏ j : Fin M, A (x j) (x (finRotate M j)) := by
  calc
    ∏ j : Fin M, A (x (prv j)) (x j) =
        ∏ j : Fin M, A (x (prv (finRotate M j))) (x (finRotate M j)) :=
      (Equiv.prod_comp (finRotate M) (fun j => A (x (prv j)) (x j))).symm
    _ = ∏ j : Fin M, A (x j) (x (finRotate M j)) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [prv, Equiv.symm_apply_apply]

/-- The cyclic balanced-data sum is the exact transfer trace. -/
theorem card_balancedData_eq_trace (n : ℕ) :
    Fintype.card (BalancedData (n + 1)) = Matrix.trace (twoRowTransfer ^ (n + 1)) := by
  rw [card_balancedData, trace_pow_succ_eq_sum_chain]
  apply Finset.sum_congr rfl
  intro h hh
  exact prod_prv_eq_prod_nxt_nat twoRowTransfer h

/-- Exact balanced cardinality on every positive two-row Boolean torus. -/
theorem card_balanced_twoRow (n : ℕ) :
    Fintype.card {ω : TwoRowEnvironment (n + 1) // TwoRowBalanced ω.1} = 3 ^ (n + 1) + 1 := by
  rw [Fintype.card_congr (balancedDataEquiv (n + 1)),
    card_balancedData_eq_trace, trace_twoRowTransfer_pow]

end

end SquareIce.TorusLimit.NativeBalancedTwoRowExact
