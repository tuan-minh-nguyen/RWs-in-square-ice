import SquareIce.TorusLimit.NativeBalancedWidthTwoCharge

set_option autoImplicit false

/-!
# Marked transfer trace for width-two rectangular square ice

The polynomial marker is the shifted total horizontal charge defined in
`NativeBalancedWidthTwoCharge`.  Its trace counts the same actual ice states;
no separate transfer-model law is introduced.
-/

open scoped BigOperators Polynomial
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedWidthTwoTransfer

open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexRowTrace
open SquareIce.TorusLimit.NativeBalancedWidthTwoCharge
open SquareIce.TorusLimit.NativeBalancedTwoRowExact

noncomputable section

/-- One row with prescribed lower and upper vertical states and prescribed
horizontal arrows, marked by its shifted charge. -/
def chargeRowWeight (x y : Finset (Fin 2)) (h : Fin 2 → Bool) : Polynomial ℤ :=
  if Flux x y h then Polynomial.X ^ rowCharge h else 0

/-- The total marked weight of a row transition. -/
def chargeRowSum (x y : Finset (Fin 2)) : Polynomial ℤ :=
  ∑ h : Fin 2 → Bool, chargeRowWeight x y h

/-- The marked width-two transfer matrix on the actual vertical-state carrier. -/
def widthTwoTransfer : Matrix (Finset (Fin 2)) (Finset (Fin 2)) (Polynomial ℤ) :=
  fun x y => chargeRowSum x y

/-- Unit-charge Boltzmann weight of a full arrow configuration. -/
def chargeBoltzmann {L : ℕ} (ω : ArrowConfig 2 L) : Polynomial ℤ :=
  if ω.IceRule then Polynomial.X ^ totalCharge ω else 0

/-- The root ice rule is exactly the row flux rule in every row. -/
theorem iceRule_iff_rowFlux {L : ℕ} (ω : ArrowConfig 2 L) :
    ω.IceRule ↔ ∀ j : Fin L, Flux (stateRows ω.vert (prv j)) (stateRows ω.vert j)
      (fun i => ω.horiz (i, j)) := by
  constructor
  · intro h j i
    rw [decide_mem_stateRows, decide_mem_stateRows]
    exact (inDegree_eq_two_iff _ _ _ _).1 (h (i, j))
  · intro h v
    rcases v with ⟨i, j⟩
    apply (inDegree_eq_two_iff _ _ _ _).2
    simpa only [ArrowConfig.left, ArrowConfig.right, ArrowConfig.below,
      ArrowConfig.above, decide_mem_stateRows] using h j i

/-- The full marked weight factors into its individual rows. -/
theorem chargeBoltzmann_eq_row_product {L : ℕ} (ω : ArrowConfig 2 L) :
    chargeBoltzmann ω = ∏ j : Fin L, chargeRowWeight
      (stateRows ω.vert (prv j)) (stateRows ω.vert j)
      (fun i => ω.horiz (i, j)) := by
  classical
  by_cases h : ∀ j : Fin L, Flux (stateRows ω.vert (prv j)) (stateRows ω.vert j)
    (fun i => ω.horiz (i, j))
  · have hi : ω.IceRule := (iceRule_iff_rowFlux ω).2 h
    rw [chargeBoltzmann, if_pos hi]
    simp only [chargeRowWeight, h, if_true]
    exact (Finset.prod_pow_eq_pow_sum Finset.univ
      (fun j : Fin L => rowCharge (fun i => ω.horiz (i, j))) Polynomial.X).symm
  · have hi : ¬ ω.IceRule := fun ice => h ((iceRule_iff_rowFlux ω).1 ice)
    rw [chargeBoltzmann, if_neg hi]
    push Not at h
    obtain ⟨j, hj⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    unfold chargeRowWeight
    apply if_neg
    exact hj

/-- Polynomial version of the standard independent-row summation identity. -/
theorem sum_prod_rows_poly {M : ℕ}
    (G : Fin M → (Fin 2 → Bool) → Polynomial ℤ) :
    ∑ H : Fin 2 × Fin M → Bool, ∏ j, G j (fun i => H (i, j)) =
      ∏ j, ∑ h, G j h := by
  let e : (Fin 2 × Fin M → Bool) ≃ (Fin M → Fin 2 → Bool) :=
    (Equiv.curry _ _ _).trans (Equiv.piComm _)
  calc
    ∑ H : Fin 2 × Fin M → Bool, ∏ j, G j (fun i => H (i, j)) =
        ∑ x : Fin M → Fin 2 → Bool, ∏ j, G j (x j) :=
      Fintype.sum_equiv e _ _ (fun H => rfl)
    _ = ∏ j, ∑ h, G j h := by
      have := Finset.sum_prod_piFinset
        (Finset.univ : Finset (Fin 2 → Bool)) G
      rwa [Fintype.piFinset_univ] at this

/-- Row decomposition of the complete marked partition sum. -/
theorem boltzmann_sum_eq_chain (l : ℕ) :
    (∑ ω : ArrowConfig 2 (l + 1), chargeBoltzmann ω) =
      ∑ x : Fin (l + 1) → Finset (Fin 2),
        ∏ j, chargeRowSum (x (prv j)) (x j) := by
  classical
  let W : (Fin 2 × Fin (l + 1) → Bool) → (Fin 2 × Fin (l + 1) → Bool) →
      Polynomial ℤ := fun H V => ∏ j : Fin (l + 1), chargeRowWeight
        (stateRows V (prv j)) (stateRows V j) (fun i => H (i, j))
  have h1 : ∀ ω : ArrowConfig 2 (l + 1), chargeBoltzmann ω = W ω.horiz ω.vert :=
    fun ω => chargeBoltzmann_eq_row_product ω
  simp_rw [h1]
  refine (Fintype.sum_equiv (ArrowConfig.equivProd 2 (l + 1)) _
    (fun p : (Fin 2 × Fin (l + 1) → Bool) × (Fin 2 × Fin (l + 1) → Bool) =>
      W p.1 p.2) (fun ω => rfl)).trans ?_
  rw [Fintype.sum_prod_type_right]
  have h2 : ∀ V : Fin 2 × Fin (l + 1) → Bool,
      (∑ H : Fin 2 × Fin (l + 1) → Bool, W H V) =
        ∏ j : Fin (l + 1), chargeRowSum (stateRows V (prv j)) (stateRows V j) := by
    intro V
    exact sum_prod_rows_poly (fun j h => chargeRowWeight
      (stateRows V (prv j)) (stateRows V j) h)
  simp_rw [h2]
  unfold chargeRowSum
  exact Fintype.sum_equiv (stateRowsEquiv 2 (l + 1)) _ _ (fun V => rfl)

/-- Reindexing a cyclic product over any commutative monoid. -/
theorem prod_prv_eq_prod_nxt_poly {S : Type*} {M : ℕ}
    (A : S → S → Polynomial ℤ) (x : Fin M → S) :
    ∏ j : Fin M, A (x (prv j)) (x j) =
      ∏ j : Fin M, A (x j) (x (finRotate M j)) := by
  calc
    ∏ j : Fin M, A (x (prv j)) (x j) =
        ∏ j : Fin M, A (x (prv (finRotate M j))) (x (finRotate M j)) :=
      (Equiv.prod_comp (finRotate M) (fun j => A (x (prv j)) (x j))).symm
    _ = ∏ j : Fin M, A (x j) (x (finRotate M j)) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [prv, Equiv.symm_apply_apply]

/-- The full partition sum, including non-ice configurations with weight zero,
is the marked transfer trace. -/
theorem boltzmann_sum_eq_trace (l : ℕ) :
    (∑ ω : ArrowConfig 2 (l + 1), chargeBoltzmann ω) =
      Matrix.trace (widthTwoTransfer ^ (l + 1)) := by
  classical
  rw [boltzmann_sum_eq_chain, trace_pow_succ_eq_sum_chain]
  apply Finset.sum_congr rfl
  intro x hx
  exact prod_prv_eq_prod_nxt_poly (fun a b => widthTwoTransfer a b) x

/-- The actual unit-charge generating polynomial is the marked transfer trace. -/
theorem chargePartition_eq_trace (l : ℕ) :
    chargePartition l = Matrix.trace (widthTwoTransfer ^ (l + 1)) := by
  classical
  rw [← boltzmann_sum_eq_trace]
  unfold chargePartition chargeBoltzmann
  rw [← Finset.sum_filter]
  symm
  exact Finset.sum_subtype (Finset.univ.filter fun ω : ArrowConfig 2 (l + 1) =>
    ω.IceRule) (by simp) (fun ω => Polynomial.X ^ totalCharge ω)

/-- The distinguished diagonal marked weight. -/
def D : Polynomial ℤ := 1 + Polynomial.X ^ 2

/-- A transparent two-bit representation of horizontal rows. -/
def rowOfPair (p : Bool × Bool) : Fin 2 → Bool := fun i => if i = 0 then p.1 else p.2

/-- Equivalence between two bits and horizontal rows, used for explicit finite
entry computations without polynomial kernel decision procedures. -/
def rowPairEquiv : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun := rowOfPair
  invFun h := (h 0, h 1)
  left_inv _ := rfl
  right_inv h := by
    funext i
    fin_cases i <;> rfl

/-- Explicit entries: all diagonals have weight `D`; the two singleton states
are connected by a row of opposed horizontal arrows and weight `X`. -/
theorem chargeRowSum_explicit (x y : Finset (Fin 2)) :
    chargeRowSum x y = if x = y then D else if x.card = 1 ∧ y.card = 1 then
      Polynomial.X else 0 := by
  have hx : x = ∅ ∨ x = {0} ∨ x = {1} ∨ x = {0, 1} := by decide +revert
  have hy : y = ∅ ∨ y = {0} ∨ y = {1} ∨ y = {0, 1} := by decide +revert
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals
    unfold chargeRowSum
    rw [← Equiv.sum_comp rowPairEquiv]
    change (∑ p : Bool × Bool, chargeRowWeight _ _ (rowOfPair p)) = _
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    simp [chargeRowWeight, Flux, toInt, rowOfPair, rowCharge, D,
      Fin.forall_fin_two, Finset.ext_iff]
    try ring

/-- The same explicit formula on the marked transfer matrix. -/
theorem widthTwoTransfer_apply (x y : Finset (Fin 2)) :
    widthTwoTransfer x y = if x = y then D else if x.card = 1 ∧ y.card = 1 then
      Polynomial.X else 0 :=
  chargeRowSum_explicit x y

/-- The off-diagonal singleton-state matrix. -/
def B : Matrix (Finset (Fin 2)) (Finset (Fin 2)) (Polynomial ℤ) :=
  fun x y => if x ≠ y ∧ x.card = 1 ∧ y.card = 1 then 1 else 0

/-- Projection onto the two singleton vertical states. -/
def P : Matrix (Finset (Fin 2)) (Finset (Fin 2)) (Polynomial ℤ) :=
  fun x y => if x = y ∧ x.card = 1 then 1 else 0

/-- The explicit form of the marked matrix used in the trace calculation. -/
def A : Matrix (Finset (Fin 2)) (Finset (Fin 2)) (Polynomial ℤ) :=
  fun x y => if x = y then D else if x.card = 1 ∧ y.card = 1 then
    Polynomial.X else 0

/-- A four-element enumeration of vertical states, used only in small matrix
entry identities. -/
theorem state_univ : (Finset.univ : Finset (Finset (Fin 2))) =
    {∅, {0}, {1}, {0, 1}} := by decide

/-- The marked matrix is `D I + X B`. -/
theorem A_eq : A = D • (1 : Matrix (Finset (Fin 2)) (Finset (Fin 2)) (Polynomial ℤ)) +
    (Polynomial.X : Polynomial ℤ) • B := by
  have hx (x : Finset (Fin 2)) : x = ∅ ∨ x = {0} ∨ x = {1} ∨ x = {0, 1} := by
    decide +revert
  ext x y
  rcases hx x with rfl | rfl | rfl | rfl <;> rcases hx y with rfl | rfl | rfl | rfl
  all_goals simp [A, B, Finset.ext_iff]

/-- Singleton off-diagonal transitions square to the singleton projection. -/
theorem B_sq : B * B = P := by
  have hx (x : Finset (Fin 2)) : x = ∅ ∨ x = {0} ∨ x = {1} ∨ x = {0, 1} := by
    decide +revert
  ext x y
  rcases hx x with rfl | rfl | rfl | rfl <;> rcases hx y with rfl | rfl | rfl | rfl
  all_goals simp [B, P, Matrix.mul_apply, state_univ, Finset.ext_iff]

/-- The singleton projection is idempotent on the transition matrix. -/
theorem B_mul_P : B * P = B := by
  have hx (x : Finset (Fin 2)) : x = ∅ ∨ x = {0} ∨ x = {1} ∨ x = {0, 1} := by
    decide +revert
  ext x y
  rcases hx x with rfl | rfl | rfl | rfl <;> rcases hx y with rfl | rfl | rfl | rfl
  all_goals simp [B, P, Matrix.mul_apply, state_univ, Finset.ext_iff]

@[simp] theorem trace_B : Matrix.trace B = 0 := by
  simp [Matrix.trace, B, state_univ]

@[simp] theorem trace_P : Matrix.trace P = 2 := by
  rw [Matrix.trace, state_univ]
  norm_num [P]
  norm_cast

/-- Multiplication by the marked matrix on the right, in the singleton block. -/
theorem A_mul_B : A * B = D • B + (Polynomial.X : Polynomial ℤ) • P := by
  rw [A_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, B_sq, Matrix.one_mul]

/-- The same multiplication against the singleton projection. -/
theorem A_mul_P : A * P = D • P + (Polynomial.X : Polynomial ℤ) • B := by
  rw [A_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, B_mul_P, Matrix.one_mul]

/-- First trace recurrence for `A = D I + X B`. -/
theorem trace_A_succ (n : ℕ) : Matrix.trace (A ^ (n + 1)) =
    D * Matrix.trace (A ^ n) + Polynomial.X * Matrix.trace (A ^ n * B) := by
  have h : A ^ (n + 1) = D • A ^ n + (Polynomial.X : Polynomial ℤ) • (A ^ n * B) := by
    rw [pow_succ, A_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one]
  rw [h, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

/-- Second trace recurrence, obtained after `B² = P`. -/
theorem trace_AB_succ (n : ℕ) : Matrix.trace (A ^ (n + 1) * B) =
    D * Matrix.trace (A ^ n * B) + Polynomial.X * Matrix.trace (A ^ n * P) := by
  have h : A ^ (n + 1) * B = D • (A ^ n * B) + (Polynomial.X : Polynomial ℤ) • (A ^ n * P) := by
    rw [pow_succ, Matrix.mul_assoc, A_mul_B, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul]
  rw [h, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

/-- Third trace recurrence, obtained after `B P = B`. -/
theorem trace_AP_succ (n : ℕ) : Matrix.trace (A ^ (n + 1) * P) =
    D * Matrix.trace (A ^ n * P) + Polynomial.X * Matrix.trace (A ^ n * B) := by
  have h : A ^ (n + 1) * P = D • (A ^ n * P) + (Polynomial.X : Polynomial ℤ) • (A ^ n * B) := by
    rw [pow_succ, Matrix.mul_assoc, A_mul_P, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul]
  rw [h, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

/-- Closed trace powers on the four-state carrier.  The two companion
identities are retained because they make the induction fully explicit. -/
theorem trace_A_pow_three (n : ℕ) :
    Matrix.trace (A ^ n) = 2 * D ^ n + (D + Polynomial.X) ^ n +
        (D - Polynomial.X) ^ n ∧
      Matrix.trace (A ^ n * B) = (D + Polynomial.X) ^ n - (D - Polynomial.X) ^ n ∧
      Matrix.trace (A ^ n * P) = (D + Polynomial.X) ^ n + (D - Polynomial.X) ^ n := by
  induction n with
  | zero =>
      norm_num [pow_zero, Matrix.trace_one]
  | succ n ih =>
      rw [trace_A_succ, trace_AB_succ, trace_AP_succ, ih.1, ih.2.1, ih.2.2,
        pow_succ D n, pow_succ (D + Polynomial.X) n, pow_succ (D - Polynomial.X) n]
      constructor
      · ring
      · constructor <;> ring

/-- Closed transfer trace in every positive transverse length. -/
theorem widthTwoTransfer_trace_pow (L : ℕ) :
    Matrix.trace (widthTwoTransfer ^ L) = 2 * D ^ L + (D + Polynomial.X) ^ L +
      (D - Polynomial.X) ^ L := by
  have hA : widthTwoTransfer = A := by
    funext x y
    exact widthTwoTransfer_apply x y
  rw [hA]
  exact (trace_A_pow_three L).1

end

end SquareIce.TorusLimit.NativeBalancedWidthTwoTransfer
