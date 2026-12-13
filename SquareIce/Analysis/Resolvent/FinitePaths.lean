/-
Explicit finite jump trajectories for the finite-torus square-ice walk.

The path law is not an abstract assumed kernel: a length-k path is a function
`Fin k → Jump`; its probability is the product of the outgoing ice rates/2 at
the successively translated environments.  The phase is the same product used
by the tilted generator.  Renewal induction identifies the path characteristic
with the k-th power of `tiltKernel`.
-/
import SquareIce.Analysis.Resolvent.FinitePoisson

noncomputable section

open scoped BigOperators
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment

namespace SquareIce.Environment.Torus

/-- Probability of an explicit finite jump path, starting at `ω`. -/
def pathWeight (n : ℕ) [NeZero n] : List Jump → IceEnvironment n → ℝ
  | [], _ => 1
  | j :: js, ω => (jumpRate n ω j / 2) * pathWeight n js (jumpStep n j +ᵥ ω)

/-- Product of Fourier phases along an explicit path. -/
def pathPhase (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) :
    List Jump → IceEnvironment n → ℂ
  | [], _ => 1
  | j :: js, ω => jumpPhase p j * pathPhase n p js (jumpStep n j +ᵥ ω)

/-- Final environment after following an explicit path. -/
def pathFinalEnvironment (n : ℕ) [NeZero n] :
    List Jump → IceEnvironment n → IceEnvironment n
  | [], ω => ω
  | j :: js, ω => pathFinalEnvironment n js (jumpStep n j +ᵥ ω)

/-- Integer-lattice increment of one oriented coordinate jump.  Unlike the
environment translation this retains winding information on the universal
cover. -/
def jumpDisplacement (j : Jump) : ℤ × ℤ :=
  let e : ℤ × ℤ := if j.1 = 0 then (1, 0) else (0, 1)
  if j.2 then e else -e

/-- Total displacement of a path on the universal cover. -/
def pathDisplacement : List Jump → ℤ × ℤ
  | [] => 0
  | j :: js => jumpDisplacement j + pathDisplacement js

/-- Fourier phase attached to an integer displacement. -/
def displacementPhase (p : Fin 2 → ℝ) (x : ℤ × ℤ) : ℂ :=
  fourier (p 0 * x.1 + p 1 * x.2)

lemma displacementPhase_add (p : Fin 2 → ℝ) (x y : ℤ × ℤ) :
    displacementPhase p (x + y) = displacementPhase p x * displacementPhase p y := by
  simp only [displacementPhase, fourier, Prod.fst_add, Prod.snd_add, Int.cast_add]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] lemma jumpPhase_eq_displacementPhase (p : Fin 2 → ℝ) (j : Jump) :
    jumpPhase p j = displacementPhase p (jumpDisplacement j) := by
  rcases j with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    simp [jumpPhase, displacementPhase, jumpDisplacement, fourier]

/-- The product of unit-jump phases is the phase of the total displacement.
In particular, paths that end at the same integer point have the same Fourier
factor even if their torus environments differ. -/
theorem pathPhase_eq_displacementPhase (n : ℕ) [NeZero n] (p : Fin 2 → ℝ)
    (js : List Jump) (ω : IceEnvironment n) :
    pathPhase n p js ω = displacementPhase p (pathDisplacement js) := by
  induction js generalizing ω with
  | nil =>
      simp [pathPhase, pathDisplacement, displacementPhase, fourier]
  | cons j js ih =>
      rw [pathPhase, pathDisplacement, jumpPhase_eq_displacementPhase, ih,
        ← displacementPhase_add]

/-- Characteristic observable summed over all paths of exactly k jumps. -/
def pathCharacteristic (n : ℕ) [NeZero n] (k : ℕ) (p : Fin 2 → ℝ)
    (f : Hilbert n) (ω : IceEnvironment n) : ℂ :=
  ∑ π : (Fin k → Jump),
    ((pathWeight n (List.ofFn π) ω : ℝ) : ℂ) * pathPhase n p (List.ofFn π) ω *
      f (pathFinalEnvironment n (List.ofFn π) ω)

/-- The explicit finite trajectory law is normalized for every k and every
initial environment. -/
theorem sum_pathWeight (n : ℕ) [NeZero n] (k : ℕ) (ω : IceEnvironment n) :
    ∑ π : (Fin k → Jump), pathWeight n (List.ofFn π) ω = 1 := by
  induction k generalizing ω with
  | zero => simp [pathWeight]
  | succ k ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Jump)).sum_comp]
      rw [Fintype.sum_prod_type]
      change (∑ j : Jump, ∑ π : (Fin k → Jump),
        pathWeight n (List.ofFn (Fin.cons j π)) ω) = 1
      simp only [List.ofFn_cons, pathWeight]
      calc
        (∑ j : Jump, ∑ π : (Fin k → Jump),
            (jumpRate n ω j / 2) * pathWeight n (List.ofFn π) (jumpStep n j +ᵥ ω)) =
            ∑ j : Jump, (jumpRate n ω j / 2) *
              (∑ π : (Fin k → Jump), pathWeight n (List.ofFn π) (jumpStep n j +ᵥ ω)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
        _ = ∑ j : Jump, jumpRate n ω j / 2 := by simp_rw [ih, mul_one]
        _ = 1 := sum_jumpRate_div_two n ω

/-- **Finite-path renewal identity.**  The mass/phase sum over all explicit
length-k trajectories is precisely the k-th power of the one-step characteristic
kernel. -/
theorem pathCharacteristic_eq_tiltKernel_pow (n : ℕ) [NeZero n]
    (k : ℕ) (p : Fin 2 → ℝ) (f : Hilbert n) (ω : IceEnvironment n) :
    pathCharacteristic n k p f ω = (tiltKernel n p ^ k) f ω := by
  induction k generalizing ω f with
  | zero => simp [pathCharacteristic, pathWeight, pathPhase, pathFinalEnvironment]
  | succ k ih =>
      rw [pathCharacteristic]
      rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Jump)).sum_comp]
      rw [Fintype.sum_prod_type]
      change (∑ j : Jump, ∑ π : (Fin k → Jump),
        ((pathWeight n (List.ofFn (Fin.cons j π)) ω : ℝ) : ℂ) *
          pathPhase n p (List.ofFn (Fin.cons j π)) ω *
          f (pathFinalEnvironment n (List.ofFn (Fin.cons j π)) ω)) = _
      simp only [List.ofFn_cons, pathWeight, pathPhase, pathFinalEnvironment]
      calc
        (∑ j : Jump, ∑ π : (Fin k → Jump),
            ((jumpRate n ω j / 2 * pathWeight n (List.ofFn π) (jumpStep n j +ᵥ ω) : ℝ) : ℂ) *
              (jumpPhase p j * pathPhase n p (List.ofFn π) (jumpStep n j +ᵥ ω)) *
              f (pathFinalEnvironment n (List.ofFn π) (jumpStep n j +ᵥ ω))) =
            ∑ j : Jump, ((jumpRate n ω j / 2 : ℝ) : ℂ) * jumpPhase p j *
              ((tiltKernel n p ^ k) f (jumpStep n j +ᵥ ω)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← ih f (jumpStep n j +ᵥ ω)]
          simp only [pathCharacteristic]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro π _
          push_cast
          ring
        _ = tiltKernel n p ((tiltKernel n p ^ k) f) ω := rfl
        _ = (tiltKernel n p ^ (k + 1)) f ω := by
          rw [pow_succ', mul_apply_eq_comp]

/-- The Poisson time-t observable is exactly the clock mixture of the explicit
finite-trajectory characteristics. -/
theorem quenchedTiltOrbit_eq_clockMixture_pathCharacteristic
    (n : ℕ) [NeZero n] (p : Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (f : Hilbert n) (ω : IceEnvironment n) :
    quenchedTiltOrbit n p t f ω =
      ∑' k : ℕ, rateTwoPoissonWeight t k • pathCharacteristic n k p f ω := by
  have hpow (k : ℕ) : ‖(tiltKernel n p ^ k) f‖ ≤ ‖f‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact (tiltKernel_apply_norm_le n p _).trans ih
  have hmajor : Summable (fun k : ℕ => rateTwoPoissonWeight t k * ‖f‖) :=
    (summable_rateTwoPoissonWeight t).mul_right ‖f‖
  have hnorm (k : ℕ) :
      ‖rateTwoPoissonWeight t k • (tiltKernel n p ^ k) f‖ ≤
        rateTwoPoissonWeight t k * ‖f‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rateTwoPoissonWeight_nonneg ht k)]
    exact mul_le_mul_of_nonneg_left (hpow k) (rateTwoPoissonWeight_nonneg ht k)
  have hsummable : Summable (fun k : ℕ =>
      rateTwoPoissonWeight t k • (tiltKernel n p ^ k) f) :=
    Summable.of_norm_bounded hmajor hnorm
  change (EuclideanSpace.proj (𝕜 := ℂ) ω)
      (∑' k : ℕ, rateTwoPoissonWeight t k • (tiltKernel n p ^ k) f) = _
  rw [(EuclideanSpace.proj (𝕜 := ℂ) ω).map_tsum hsummable]
  apply tsum_congr
  intro k
  change ((rateTwoPoissonWeight t k : ℝ) : ℂ) * ((tiltKernel n p ^ k) f ω) =
    ((rateTwoPoissonWeight t k : ℝ) : ℂ) * pathCharacteristic n k p f ω
  rw [pathCharacteristic_eq_tiltKernel_pow]

end SquareIce.Environment.Torus
