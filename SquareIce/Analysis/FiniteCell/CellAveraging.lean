import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Rat.Star
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Finite cell averaging and checkerboard phases

Deterministic infrastructure for `celav` in the comparison-of-cutoffs section.
The uniform averages below are finite and explicit.  In particular, the
covariance reduction does not assert independence of square-ice cells.

`LoewnerLE` is used instead of the entrywise order on matrices.  The main
checkerboard identity has exactly the odd-grid normalization appearing in the
paper: on an `N × N` grid with `N` odd, the signed sum is one and the number of
cells is `N²`.
-/

open scoped BigOperators Matrix
open Finset

namespace SquareIce
namespace CellAveraging

noncomputable section

/-- A real-valued finite uniform average, written without the expectation
ambiguity of the probabilistic model. -/
def average {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℚ≥0 E]
    (X : ι → E) : E := 𝔼 i, X i

@[simp] lemma average_apply {ι α : Type*} [Fintype ι]
    {π : α → Type*} [∀ a, CommSemiring (π a)] [∀ a, Module ℚ≥0 (π a)]
    (X : ι → ∀ a, π a) (a : α) :
    average X a = average (fun i => X i a) := by
  exact Finset.expect_apply _ _ _

lemma average_add {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℚ≥0 E]
    (X Y : ι → E) : average (fun i => X i + Y i) = average X + average Y := by
  exact Finset.expect_add_distrib _ _ _

lemma average_sub {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℚ≥0 E]
    (X Y : ι → E) : average (fun i => X i - Y i) = average X - average Y := by
  exact Finset.expect_sub_distrib _ _ _

lemma average_const {ι E : Type*} [Fintype ι] [Nonempty ι]
    [AddCommMonoid E] [Module ℚ≥0 E] (x : E) :
    average (fun _ : ι => x) = x := by
  exact Fintype.expect_const _

lemma average_sum {ι κ E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℚ≥0 E]
    (s : Finset κ) (X : ι → κ → E) :
    average (fun i => ∑ k ∈ s, X i k) = ∑ k ∈ s, average (fun i => X i k) := by
  exact Finset.expect_sum_comm _ _ _

lemma average_comm {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid E] [Module ℚ≥0 E] (X : ι → κ → E) :
    average (fun i => average (X i)) = average (fun k => average (fun i => X i k)) := by
  exact Finset.expect_comm _ _ _

/-- Scalar multiplication commutes with the finite average. -/
lemma smul_average {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℚ≥0 E]
    {R : Type*} [DistribSMul R E] [SMulCommClass ℚ≥0 R E]
    (c : R) (X : ι → E) : c • average X = average (fun i => c • X i) := by
  exact Finset.smul_expect _ _ _

/-- A varying real coefficient can be averaged before multiplying a fixed
vector.  The linear map is over `ℚ≥0`, the scalar field used by finite
averages, although the ultimate vector space is real. -/
lemma average_smul_const {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] [Module ℚ≥0 E] (f : ι → ℝ) (x : E) :
    average (fun i => f i • x) = average f • x := by
  let L : ℝ →ₗ[ℚ≥0] E :=
    { toFun := fun r => r • x
      map_add' := fun a b => add_smul a b x
      map_smul' := by
        intro q r
        change ((q : ℝ) • r) • x = q • (r • x)
        rw [smul_assoc, NNRat.cast_smul_eq_nnqsmul] }
  have h := (map_expect L f Finset.univ).symm
  change (𝔼 i, f i • x) = (𝔼 i, f i) • x at h
  exact h

/-- Multiplication on either side commutes with a finite matrixaverage. -/
lemma average_mul {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (X : ι → Matrix n n ℝ) (A : Matrix n n ℝ) :
    average (fun i => X i * A) = average X * A := by
  unfold average
  exact (Finset.expect_mul (M := Matrix n n ℝ) Finset.univ X A).symm

lemma average_left_mul {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (X : ι → Matrix n n ℝ) (A : Matrix n n ℝ) :
    average (fun i => A * X i) = A * average X := by
  unfold average
  exact (Finset.mul_expect (M := Matrix n n ℝ) Finset.univ X A).symm

/-- Triangle inequality for a finite average in a real normed space.  This is
proved here because the library's `RCLike.norm_expect_le` is field-valued. -/
lemma norm_average_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℚ≥0 E] (X : ι → E) :
    ‖average X‖ ≤ average (fun i => ‖X i‖) := by
  apply Finset.le_expect_of_subadditive norm_zero norm_add_le
  intro n x
  let q : ℚ≥0 := (n : ℚ≥0)⁻¹
  change ‖q • x‖ = q • ‖x‖
  rw [← NNRat.cast_smul_eq_nnqsmul ℝ q x,
    ← NNRat.cast_smul_eq_nnqsmul ℝ q ‖x‖, norm_smul]
  simp [q]

lemma average_norm_le_of_forall {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℚ≥0 E] (X : ι → E) {C : ℝ}
    (h : ∀ i, ‖X i‖ ≤ C) : ‖average X‖ ≤ C := by
  calc
    ‖average X‖ ≤ average (fun i => ‖X i‖) := norm_average_le X
    _ ≤ average (fun _ => C) := Finset.expect_le_expect (fun i _ => h i)
    _ = C := average_const C

/-- Expansion of the second moment of a centered finite cell average.  This is
an algebraic identity; statistical decay enters only when the pairwise
covariances on the right are estimated. -/
lemma average_centered_sq {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    [Nonempty Ω] [Nonempty κ] (X : Ω → κ → ℝ) (μ : ℝ) :
    average (fun ω => (average (X ω) - μ) ^ 2) =
      average (fun k : κ => average (fun l : κ =>
        average (fun ω => (X ω k - μ) * (X ω l - μ)))) := by
  have hcenter (ω : Ω) :
      average (X ω) - μ = average (fun k => X ω k - μ) := by
    rw [average_sub, average_const]
  calc
    average (fun ω => (average (X ω) - μ) ^ 2) =
        average (fun ω => (average (fun k => X ω k - μ)) ^ 2) := by
      apply Finset.expect_congr rfl
      intro ω hω
      rw [hcenter]
    _ = average (fun ω => average (fun k => average (fun l =>
          (X ω k - μ) * (X ω l - μ)))) := by
      apply Finset.expect_congr rfl
      intro ω hω
      rw [pow_two]
      exact Finset.expect_mul_expect _ _ _ _
    _ = average (fun k : κ => average (fun ω => average (fun l =>
          (X ω k - μ) * (X ω l - μ)))) := average_comm _
    _ = average (fun k : κ => average (fun l : κ =>
          average (fun ω => (X ω k - μ) * (X ω l - μ)))) := by
      apply Finset.expect_congr rfl
      intro k hk
      exact average_comm _

/-- Covariance in terms of second moments, under stationarity of the scalar
cell means. -/
lemma average_centered_mul_of_stationary {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    [Nonempty Ω] (X : Ω → κ → ℝ) (μ : ℝ)
    (hmean : ∀ k, average (fun ω => X ω k) = μ) (k l : κ) :
    average (fun ω => (X ω k - μ) * (X ω l - μ)) =
      average (fun ω => X ω k * X ω l) - μ ^ 2 := by
  have hμk (j : κ) : average (fun ω => μ * X ω j) = μ ^ 2 := by
    change average (fun ω => μ • X ω j) = μ ^ 2
    rw [← smul_average, hmean j]
    simp [pow_two]
  have hμl : average (fun ω => X ω l * μ) = μ ^ 2 := by
    calc
      average (fun ω => X ω l * μ) = average (fun ω => μ * X ω l) := by
        apply Finset.expect_congr rfl
        intro ω hω
        ring
      _ = μ ^ 2 := hμk l
  have he : (fun ω => (X ω k - μ) * (X ω l - μ)) =
      (fun ω => X ω k * X ω l - μ * X ω k - X ω l * μ + μ ^ 2) := by
    funext ω
    ring
  rw [he]
  simp_rw [average_add, average_sub]
  rw [hμk, hμl, average_const]
  ring

/-- The same expansion after substituting the stationary-mean hypothesis
`average (fun ω => X ω k) = μ` for every cell. -/
lemma average_centered_sq_of_stationary {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    [Nonempty Ω] [Nonempty κ] (X : Ω → κ → ℝ) (μ : ℝ)
    (hmean : ∀ k, average (fun ω => X ω k) = μ) :
    average (fun ω => (average (X ω) - μ) ^ 2) =
      average (fun k : κ => average (fun l : κ =>
        average (fun ω => X ω k * X ω l) - μ ^ 2)) := by
  rw [average_centered_sq X μ]
  apply Finset.expect_congr rfl
  intro k hk
  apply Finset.expect_congr rfl
  intro l hl
  exact average_centered_mul_of_stationary X μ hmean k l

/-- Pointwise covariance control yields control of the mean-square cell
fluctuation, with no product-law or independence assumption. -/
lemma average_centered_sq_le {Ω κ : Type*} [Fintype Ω] [Fintype κ]
    [Nonempty Ω] [Nonempty κ] (X : Ω → κ → ℝ) (μ : ℝ) (C : κ → κ → ℝ)
    (hC : ∀ k l, average (fun ω => (X ω k - μ) * (X ω l - μ)) ≤ C k l) :
    average (fun ω => (average (X ω) - μ) ^ 2) ≤
      average (fun k : κ => average (fun l : κ => C k l)) := by
  rw [average_centered_sq X μ]
  exact Finset.expect_le_expect (fun k _ => Finset.expect_le_expect (fun l _ => hC k l))

/-- Law of total variance for the finite phase/geometry average.  The
centered-phase variable and the fluctuation about its conditional mean have
exactly zero cross term whenever `hcenter` holds. -/
lemma total_centered_sq_eq_fixedPhase_add_phase
    {Φ Ω : Type*} [Fintype Φ] [Fintype Ω] [Nonempty Φ] [Nonempty Ω]
    (A : Φ → Ω → ℝ) (m : Φ → ℝ)
    (hcenter : ∀ σ, average (fun ω => A σ ω - m σ) = 0) :
    average (fun σ => average (fun ω => (A σ ω - average m) ^ 2)) =
      average (fun σ => average (fun ω => (A σ ω - m σ) ^ 2)) +
        average (fun σ => (m σ - average m) ^ 2) := by
  have hvar (σ : Φ) :
      average (fun ω => (A σ ω - average m) ^ 2) =
        average (fun ω => (A σ ω - m σ) ^ 2) + (m σ - average m) ^ 2 := by
    have hdecomp : (fun ω => (A σ ω - average m) ^ 2) =
        (fun ω => (A σ ω - m σ) ^ 2 +
          2 * (m σ - average m) * (A σ ω - m σ) +
          (m σ - average m) ^ 2) := by
      funext ω
      ring
    rw [hdecomp, average_add, average_add, average_const]
    have hcross : average (fun ω =>
        2 * (m σ - average m) * (A σ ω - m σ)) = 0 := by
      change average (fun ω => (2 * (m σ - average m)) • (A σ ω - m σ)) = 0
      rw [← smul_average, hcenter σ, smul_zero]
    rw [hcross, add_zero]
  simp_rw [hvar]
  exact average_add _ _

/-- Deterministic reduction of a finite `celav`-type second-moment estimate.
At fixed phase `σ`, `C σ k l` must dominate the covariance between cells `k`
and `l`; `Q σ` must dominate the squared conditional-phase discrepancy.  This
is the exact place where local mixing is required. -/
lemma total_centered_sq_le_of_covariance
    {Φ Ω κ : Type*} [Fintype Φ] [Fintype Ω] [Fintype κ]
    [Nonempty Φ] [Nonempty Ω] [Nonempty κ]
    (X : Φ → Ω → κ → ℝ) (m : Φ → ℝ)
    (C : Φ → κ → κ → ℝ) (Q : Φ → ℝ)
    (hcenter : ∀ σ, average (fun ω => average (X σ ω) - m σ) = 0)
    (hcov : ∀ σ k l,
      average (fun ω => (X σ ω k - m σ) * (X σ ω l - m σ)) ≤ C σ k l)
    (hphase : ∀ σ, (m σ - average m) ^ 2 ≤ Q σ) :
    average (fun σ => average (fun ω => (average (X σ ω) - average m) ^ 2)) ≤
      average (fun σ => average (fun k : κ => average (fun l : κ => C σ k l))) +
        average Q := by
  let A : Φ → Ω → ℝ := fun σ ω => average (X σ ω)
  have hdecomp := total_centered_sq_eq_fixedPhase_add_phase A m hcenter
  change average (fun σ => average (fun ω => (A σ ω - average m) ^ 2)) ≤ _
  rw [hdecomp]
  apply add_le_add
  · apply Finset.expect_le_expect
    intro σ hσ
    exact average_centered_sq_le (X σ) (m σ) (C σ) (hcov σ)
  · exact Finset.expect_le_expect (fun σ hσ => hphase σ)

/-- Real symmetric-matrix Loewner order. -/
def LoewnerLE {n : Type*} [Fintype n] (A B : Matrix n n ℝ) : Prop :=
  (B - A).PosSemidef

lemma loewner_refl {n : Type*} [Fintype n] (A : Matrix n n ℝ) : LoewnerLE A A := by
  simp [LoewnerLE, Matrix.PosSemidef.zero]

lemma loewner_trans {n : Type*} [Fintype n] {A B C : Matrix n n ℝ}
    (hAB : LoewnerLE A B) (hBC : LoewnerLE B C) : LoewnerLE A C := by
  unfold LoewnerLE at *
  convert hAB.add hBC using 1
  abel

lemma loewner_add {n : Type*} [Fintype n] {A B C D : Matrix n n ℝ}
    (hAB : LoewnerLE A B) (hCD : LoewnerLE C D) :
    LoewnerLE (A + C) (B + D) := by
  unfold LoewnerLE at *
  convert hAB.add hCD using 1
  abel

lemma loewner_smul {n : Type*} [Fintype n] {A B : Matrix n n ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hAB : LoewnerLE A B) : LoewnerLE (c • A) (c • B) := by
  unfold LoewnerLE at *
  simpa only [smul_sub] using hAB.smul hc

lemma loewner_sum {ι n : Type*} [Fintype n] (s : Finset ι)
    {A B : ι → Matrix n n ℝ} (h : ∀ i ∈ s, LoewnerLE (A i) (B i)) :
    LoewnerLE (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [loewner_refl]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact loewner_add (h i (Finset.mem_insert_self _ _))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma loewner_average {ι n : Type*} [Fintype ι] [Nonempty ι] [Fintype n]
    {A B : ι → Matrix n n ℝ} (h : ∀ i, LoewnerLE (A i) (B i)) :
    LoewnerLE (average A) (average B) := by
  unfold LoewnerLE average
  rw [← Finset.expect_sub_distrib]
  unfold Finset.expect
  simpa only [Finset.sum_sub_distrib] using
    (loewner_sum Finset.univ (fun i _ => h i)).smul
      (a := ((Finset.univ : Finset ι).card : ℚ≥0)⁻¹) (by positivity)

lemma trace_le_of_loewner {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (h : LoewnerLE A B) : A.trace ≤ B.trace := by
  have ht := h.trace_nonneg
  rw [Matrix.trace_sub] at ht
  linarith

lemma diagonal_le_of_loewner {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (h : LoewnerLE A B) (i : n) : A i i ≤ B i i := by
  have ht := h.diag_nonneg (i := i)
  simpa using ht

lemma dotProduct_le_of_loewner {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (h : LoewnerLE A B) (x : n → ℝ) :
    star x ⬝ᵥ (A *ᵥ x) ≤ star x ⬝ᵥ (B *ᵥ x) := by
  have hx := h.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, dotProduct_sub] at hx
  linarith

/-- Loewner order is preserved by the congruence `A ↦ Tᴴ A T`.
For real matrices this is `Tᵀ A T`. -/
lemma loewner_conjTranspose {n m : Type*} [Fintype n] [Fintype m]
    {A B : Matrix n n ℝ} (h : LoewnerLE A B) (T : Matrix n m ℝ) :
    LoewnerLE (Tᴴ * A * T) (Tᴴ * B * T) := by
  unfold LoewnerLE at *
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using h.conjTranspose_mul_mul_same T

lemma trace_average {ι n : Type*} [Fintype ι] [Fintype n]
    (A : ι → Matrix n n ℝ) : (average A).trace = average (fun i => (A i).trace) := by
  exact map_expect (Matrix.traceLinearMap n ℚ≥0 ℝ) A Finset.univ

lemma average_conjTranspose {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] (A : ι → Matrix n n ℝ) (T : Matrix n n ℝ) :
    average (fun i => Tᴴ * A i * T) = Tᴴ * average A * T := by
  calc
    average (fun i => Tᴴ * A i * T) = average (fun i => Tᴴ * (A i * T)) := by
      apply Finset.expect_congr rfl
      intro i hi
      rw [Matrix.mul_assoc]
    _ = Tᴴ * average (fun i => A i * T) := average_left_mul _ _
    _ = Tᴴ * average A * T := by rw [average_mul, Matrix.mul_assoc]

lemma posSemidef_sum {ι n : Type*} [Fintype n] (s : Finset ι)
    {A : ι → Matrix n n ℝ} (h : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self _ _)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma posSemidef_average {ι n : Type*} [Fintype ι] [Nonempty ι] [Fintype n]
    {A : ι → Matrix n n ℝ} (h : ∀ i, (A i).PosSemidef) :
    (average A).PosSemidef := by
  unfold average Finset.expect
  exact (posSemidef_sum _ (fun i _ => h i)).smul (by positivity)

/-- If two positive phase means average to `B`, each is at most `2B` in the
Loewner order.  This is the exact two-phase bound used before the neighborhood
pairing argument. -/
lemma phase_mean_le_two_average {n : Type*} [Fintype n]
    {M₀ M₁ B : Matrix n n ℝ} (h₀ : M₀.PosSemidef) (h₁ : M₁.PosSemidef)
    (havg : ((2 : ℝ)⁻¹ • M₀ + (2 : ℝ)⁻¹ • M₁) = B) :
    LoewnerLE M₀ ((2 : ℝ) • B) ∧ LoewnerLE M₁ ((2 : ℝ) • B) := by
  have hsum : M₀ + M₁ = (2 : ℝ) • B := by
    calc
      M₀ + M₁ = (2 : ℝ) • ((2 : ℝ)⁻¹ • M₀ + (2 : ℝ)⁻¹ • M₁) := by
        simp [smul_add, smul_smul]
      _ = (2 : ℝ) • B := by rw [havg]
  constructor
  · unfold LoewnerLE
    rw [← hsum]
    convert h₁ using 1
    abel
  · unfold LoewnerLE
    rw [← hsum]
    convert h₀ using 1
    abel

/-- The real checkerboard sign on an `N × N` grid. -/
def checkerSign {N : ℕ} (x : Fin N × Fin N) : ℝ :=
  (-1 : ℝ) ^ (x.1.val + x.2.val)

lemma sum_neg_one_pow_fin (N : ℕ) :
    (∑ i : Fin N, (-1 : ℝ) ^ i.val) = if Even N then 0 else 1 := by
  rw [Fin.sum_univ_eq_sum_range, neg_one_geom_sum]

/-- The checkerboard sums factor exactly. -/
lemma sum_checkerSign (N : ℕ) :
    (∑ x : Fin N × Fin N, checkerSign x) =
      (if Even N then 0 else 1) * (if Even N then 0 else 1) := by
  rw [Fintype.sum_prod_type]
  simp_rw [checkerSign, pow_add]
  rw [← Finset.sum_mul_sum]
  change (∑ i : Fin N, (-1 : ℝ) ^ i.val) * (∑ j : Fin N, (-1 : ℝ) ^ j.val) = _
  rw [sum_neg_one_pow_fin]

lemma sum_checkerSign_of_odd {N : ℕ} (hN : Odd N) :
    (∑ x : Fin N × Fin N, checkerSign x) = 1 := by
  rw [sum_checkerSign]
  simp [Nat.not_even_iff_odd.mpr hN]

lemma checkerSign_sq {N : ℕ} (x : Fin N × Fin N) : checkerSign x ^ 2 = 1 := by
  unfold checkerSign
  rw [sq, ← pow_add]
  exact Even.neg_one_pow ⟨x.1.val + x.2.val, by omega⟩

lemma checkerSign_abs {N : ℕ} (x : Fin N × Fin N) : |checkerSign x| = 1 := by
  unfold checkerSign
  exact abs_pow (-1 : ℝ) _ |>.trans (by simp)

lemma checkerSign_eq_one_or_neg_one {N : ℕ} (x : Fin N × Fin N) :
    checkerSign x = 1 ∨ checkerSign x = -1 := by
  exact neg_one_pow_eq_or ℝ (x.1.val + x.2.val)

lemma average_checkerSign {N : ℕ} [NeZero N] (hN : Odd N) :
    average (@checkerSign N) = ((N : ℝ) ^ 2)⁻¹ := by
  unfold average
  rw [Finset.expect_eq_sum_div_card, sum_checkerSign_of_odd hN]
  simp [Fintype.card_prod, pow_two]

lemma average_checker_signed {N : ℕ} [NeZero N] (hN : Odd N)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℚ≥0 E]
    (base increment : E) (sign : Fin N × Fin N → ℝ)
    (hsign : ∀ x, sign x = checkerSign x) :
    average (fun x => base + sign x • increment) = base +
        ((N : ℝ) ^ 2)⁻¹ • increment := by
  have hsignfun : sign = @checkerSign N := funext hsign
  have hsignAvg : average sign = ((N : ℝ) ^ 2)⁻¹ := by
    rw [hsignfun]
    exact average_checkerSign hN
  rw [average_add, average_const, average_smul_const, hsignAvg]

/-- The two conditional phase means can always be decomposed into their mean
and alternating increment. -/
def phaseBase {E : Type*} [AddCommGroup E] [Module ℝ E] (M₀ M₁ : E) : E :=
  (2 : ℝ)⁻¹ • (M₀ + M₁)

def phaseIncrement {E : Type*} [AddCommGroup E] [Module ℝ E] (M₀ M₁ : E) : E :=
  (2 : ℝ)⁻¹ • (M₀ - M₁)

lemma phaseBase_add_sign_increment {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M₀ M₁ : E) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    phaseBase M₀ M₁ + s • phaseIncrement M₀ M₁ =
      if s = 1 then M₀ else M₁ := by
  rcases hs with rfl | rfl
  · simp only [one_smul]
    dsimp [phaseBase, phaseIncrement]
    have h : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    rw [h]
    module
  · simp only [neg_smul, one_smul, if_neg (by norm_num : (-1 : ℝ) ≠ 1)]
    dsimp [phaseBase, phaseIncrement]
    have h : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    rw [h]
    module

/-- The same signed average when a fixed global checkerboard phase `g` is
included. -/
lemma average_checker_scaled_signed {N : ℕ} [NeZero N] (hN : Odd N)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℚ≥0 E]
    (g : ℝ) (base increment : E) :
    average (fun x : Fin N × Fin N => base + (g * checkerSign x) • increment) =
      base + (g * ((N : ℝ) ^ 2)⁻¹) • increment := by
  calc
    average (fun x : Fin N × Fin N => base + (g * checkerSign x) • increment) =
        base + average (fun x : Fin N × Fin N => (g * checkerSign x) • increment) := by
      rw [average_add, average_const]
    _ = base + average (fun x : Fin N × Fin N => g • (checkerSign x • increment)) := by
      apply congrArg (base + ·)
      apply Finset.expect_congr rfl
      intro x hx
      rw [smul_smul]
    _ = base + g • average (fun x : Fin N × Fin N => checkerSign x • increment) := by
      rw [← smul_average]
    _ = base + g • (((N : ℝ) ^ 2)⁻¹ • increment) := by
      rw [average_smul_const, average_checkerSign hN]
    _ = base + (g * ((N : ℝ) ^ 2)⁻¹) • increment := by rw [smul_smul]

/-- Exact conditional-mean identity in `celav`, including the global phase.
The sign `+1` selects `M₀`; consequently the alternating term is positively
proportional to `M₀ - M₁`. -/
lemma average_checker_select_scaled {N : ℕ} [NeZero N] (hN : Odd N)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℚ≥0 E]
    (g : ℝ) (hg : g = 1 ∨ g = -1) (M₀ M₁ : E) :
    average (fun x : Fin N × Fin N => if g * checkerSign x = 1 then M₀ else M₁) =
      (2 : ℝ)⁻¹ • (M₀ + M₁) +
        (g * (2 * (N : ℝ) ^ 2)⁻¹) • (M₀ - M₁) := by
  have hs (x : Fin N × Fin N) : g * checkerSign x = 1 ∨ g * checkerSign x = -1 := by
    rcases hg with rfl | rfl <;>
      rcases checkerSign_eq_one_or_neg_one x with h | h <;> simp [h]
  have hdecomp (x : Fin N × Fin N) :
      (if g * checkerSign x = 1 then M₀ else M₁) =
        phaseBase M₀ M₁ + (g * checkerSign x) • phaseIncrement M₀ M₁ :=
    (phaseBase_add_sign_increment M₀ M₁ _ (hs x)).symm
  calc
    average (fun x : Fin N × Fin N => if g * checkerSign x = 1 then M₀ else M₁) =
        average (fun x : Fin N × Fin N => phaseBase M₀ M₁ +
          (g * checkerSign x) • phaseIncrement M₀ M₁) := by
      apply Finset.expect_congr rfl
      intro x hx
      exact hdecomp x
    _ = phaseBase M₀ M₁ + (g * ((N : ℝ) ^ 2)⁻¹) • phaseIncrement M₀ M₁ :=
      average_checker_scaled_signed hN g _ _
    _ = (2 : ℝ)⁻¹ • (M₀ + M₁) +
        (g * (2 * (N : ℝ) ^ 2)⁻¹) • (M₀ - M₁) := by
      simp only [phaseBase, phaseIncrement, smul_smul]
      congr 2
      rw [mul_inv_rev]
      ring

/-- Squared size of the checkerboard correction.  This is the deterministic
`N⁻⁴` contribution in the mean-square averaging estimate. -/
lemma average_checker_select_scaled_sub_base_norm_sq {N : ℕ} [NeZero N]
    (hN : Odd N) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Module ℚ≥0 E] (g : ℝ) (hg : g = 1 ∨ g = -1) (M₀ M₁ : E) :
    ‖average (fun x : Fin N × Fin N => if g * checkerSign x = 1 then M₀ else M₁) -
        phaseBase M₀ M₁‖ ^ 2 =
      (4 * (N : ℝ) ^ 4)⁻¹ * ‖M₀ - M₁‖ ^ 2 := by
  rw [average_checker_select_scaled hN g hg]
  have hgabs : |g| = 1 := by rcases hg with rfl | rfl <;> simp
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne N))
  change ‖(2 : ℝ)⁻¹ • (M₀ + M₁) + (g * (2 * (N : ℝ) ^ 2)⁻¹) • (M₀ - M₁) -
    (2 : ℝ)⁻¹ • (M₀ + M₁)‖ ^ 2 = _
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, hgabs, one_mul,
    abs_inv, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) ^ 2)]
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  field_simp
  ring

/-- The unshifted formula is the `g = 1` special case. -/
lemma average_checker_select {N : ℕ} [NeZero N] (hN : Odd N)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℚ≥0 E] (M₀ M₁ : E) :
    average (fun x : Fin N × Fin N => if checkerSign x = 1 then M₀ else M₁) =
      (2 : ℝ)⁻¹ • (M₀ + M₁) +
        (2 * (N : ℝ) ^ 2)⁻¹ • (M₀ - M₁) := by
  simpa using average_checker_select_scaled hN 1 (Or.inl rfl) M₀ M₁

end
end CellAveraging
end SquareIce
