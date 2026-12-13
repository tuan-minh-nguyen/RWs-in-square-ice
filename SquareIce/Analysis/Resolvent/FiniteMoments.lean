/-
Quenched displacement moments for the explicit finite-torus jump paths.

The bound |X_t|^2 <= N_t^2 is proved against the actual path law constructed in
`FinitePaths`, not against an unrelated abstract path.
-/
import SquareIce.Analysis.Resolvent.FinitePaths

noncomputable section

open scoped BigOperators
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment

namespace SquareIce.Environment.Torus

@[simp] lemma sqNorm_jumpDisplacement (j : Jump) : sqNorm (jumpDisplacement j) = 1 := by
  rcases j with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [jumpDisplacement, sqNorm]

lemma unit_jumpDisplacement_norm (j : Jump) : ‖euclideanEmbed (jumpDisplacement j)‖ = 1 := by
  have h := sqNorm_jumpDisplacement j
  rw [← euclideanEmbed_norm_sq] at h
  nlinarith [norm_nonneg (euclideanEmbed (jumpDisplacement j))]

lemma norm_euclideanEmbed_pathDisplacement_le (js : List Jump) :
    ‖euclideanEmbed (pathDisplacement js)‖ ≤ (js.length : ℝ) := by
  induction js with
  | nil => simp [pathDisplacement, euclideanEmbed_zero]
  | cons j js ih =>
      rw [pathDisplacement, euclideanEmbed_add, List.length_cons, Nat.cast_add, Nat.cast_one]
      calc
        ‖euclideanEmbed (jumpDisplacement j) + euclideanEmbed (pathDisplacement js)‖ ≤
            ‖euclideanEmbed (jumpDisplacement j)‖ + ‖euclideanEmbed (pathDisplacement js)‖ :=
          norm_add_le _ _
        _ ≤ 1 + (js.length : ℝ) := add_le_add (unit_jumpDisplacement_norm j).le ih
        _ = (js.length : ℝ) + 1 := add_comm _ _

lemma sqNorm_pathDisplacement_le_length (js : List Jump) :
    sqNorm (pathDisplacement js) ≤ (js.length : ℝ) ^ 2 := by
  rw [← euclideanEmbed_norm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).2
    (norm_euclideanEmbed_pathDisplacement_le js)

lemma pathWeight_nonneg (n : ℕ) [NeZero n] (js : List Jump)
    (ω : IceEnvironment n) : 0 ≤ pathWeight n js ω := by
  induction js generalizing ω with
  | nil => simp [pathWeight]
  | cons j js ih =>
      exact mul_nonneg (div_nonneg (jumpRate_nonneg n ω j) (by norm_num))
        (ih (jumpStep n j +ᵥ ω))

/-- Exact second displacement moment under the length-k trajectory law. -/
def pathSecondMoment (n : ℕ) [NeZero n] (k : ℕ) (ω : IceEnvironment n) : ℝ :=
  ∑ π : (Fin k → Jump), pathWeight n (List.ofFn π) ω *
    sqNorm (pathDisplacement (List.ofFn π))

/-- Displacement after k actual nearest-neighbour jumps has squared norm at
most k^2, on average under the explicit path law. -/
theorem pathSecondMoment_le (n : ℕ) [NeZero n] (k : ℕ) (ω : IceEnvironment n) :
    pathSecondMoment n k ω ≤ (k : ℝ) ^ 2 := by
  calc
    pathSecondMoment n k ω ≤ ∑ π : (Fin k → Jump),
        pathWeight n (List.ofFn π) ω * (k : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro π _
      have hsq : sqNorm (pathDisplacement (List.ofFn π)) ≤ (k : ℝ) ^ 2 := by
        simpa using sqNorm_pathDisplacement_le_length (List.ofFn π)
      exact mul_le_mul_of_nonneg_left hsq (pathWeight_nonneg n _ ω)
    _ = (∑ π : (Fin k → Jump), pathWeight n (List.ofFn π) ω) * (k : ℝ) ^ 2 := by
      rw [Finset.sum_mul]
    _ = (k : ℝ) ^ 2 := by rw [sum_pathWeight, one_mul]

/-- The quenched continuous-time second moment, with the random clock mixed
against the explicit finite trajectory law. -/
def quenchedSecondMoment (n : ℕ) [NeZero n] (t : ℝ) (ω : IceEnvironment n) : ℝ :=
  ∑' k : ℕ, rateTwoPoissonWeight t k * pathSecondMoment n k ω

/-- The paper's `(2t)^2+2t` bound now holds for the actual constructed
finite-torus walk at every frozen environment. -/
theorem quenchedSecondMoment_le (n : ℕ) [NeZero n] {t : ℝ} (ht : 0 ≤ t)
    (ω : IceEnvironment n) : quenchedSecondMoment n t ω ≤ (2 * t) ^ 2 + 2 * t := by
  have hterm (k : ℕ) : rateTwoPoissonWeight t k * pathSecondMoment n k ω ≤
      (k : ℝ) ^ 2 * rateTwoPoissonWeight t k := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pathSecondMoment_le n k ω)
      (rateTwoPoissonWeight_nonneg ht k)
  have hnonneg (k : ℕ) : 0 ≤ rateTwoPoissonWeight t k * pathSecondMoment n k ω := by
    apply mul_nonneg (rateTwoPoissonWeight_nonneg ht k)
    apply Finset.sum_nonneg
    intro π _
    exact mul_nonneg (pathWeight_nonneg n _ ω) (sqNorm_nonneg _)
  have hsum : Summable (fun k : ℕ => rateTwoPoissonWeight t k * pathSecondMoment n k ω) :=
    Summable.of_nonneg_of_le hnonneg hterm (summable_nat_sq_mul_rateTwoPoissonWeight t)
  rw [quenchedSecondMoment, ← tsum_nat_sq_mul_rateTwoPoissonWeight t]
  exact Summable.tsum_le_tsum hterm hsum (summable_nat_sq_mul_rateTwoPoissonWeight t)

@[simp] lemma pathPhase_zero (n : ℕ) [NeZero n] (js : List Jump)
    (ω : IceEnvironment n) : pathPhase n (fun _ => 0) js ω = 1 := by
  induction js generalizing ω with
  | nil => rfl
  | cons j js ih =>
      simp [pathPhase, jumpPhase, fourier, ih]

/-- At zero tilt the characteristic path sum is the total mass one. -/
theorem pathCharacteristic_zero_one (n : ℕ) [NeZero n] (k : ℕ)
    (ω : IceEnvironment n) :
    pathCharacteristic n k (fun _ => 0)
      (WithLp.toLp 2 (fun _ : IceEnvironment n => (1 : ℂ))) ω = 1 := by
  simp only [pathCharacteristic, pathPhase_zero, mul_one]
  change ∑ π : (Fin k → Jump), ((pathWeight n (List.ofFn π) ω : ℝ) : ℂ) = 1
  have h := congrArg (fun r : ℝ => (r : ℂ)) (sum_pathWeight n k ω)
  push_cast at h
  exact h

end SquareIce.Environment.Torus
