import SquareIce.Analysis.MassiveSecondFamilyB2A1Transference
import SquareIce.Analysis.MassiveMatrixCoefficients
import SquareIce.Analysis.MassiveWalkKernelIdentification

/-!
# The literal `b₂A₁` multiplier as two translated second differences

This module proves the coefficient identity for the literal positive-mass
`b₂A₁/(μ+Λ)` symbol and its elementary `ℓ¹` and all-`Lp` consequences.  It is
not a mass-uniform estimate and it is not the full multiplier theorem.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce
namespace MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin MassiveHeat

set_option maxHeartbeats 800000

/-- Multiplication by `exp (2πix)` lowers the first Fourier index by one. -/
lemma periodicPhase_mul_unitExp_two_pi (n : ℤ) (x : ℝ) :
    periodicPhase n x * Transverse.unitExp (2 * Real.pi * x) =
      periodicPhase (n - 1) x := by
  unfold periodicPhase Transverse.unitExp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The exact first-coordinate character shift for `periodicKernel2`. -/
lemma periodicKernel2_unitExpX_mul (m : ℝ → ℝ → ℂ) (n : TwoIndex) :
    periodicKernel2 (fun x y => Transverse.unitExp (2 * Real.pi * x) * m x y) n =
      periodicKernel2 m (n - ![1, 0]) := by
  rw [periodicKernel2_eq_iterated, periodicKernel2_eq_iterated]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, sub_zero]
  calc
    periodicPhase (n 0) x * (periodicPhase (n 1) y *
        (Transverse.unitExp (2 * Real.pi * x) * m x y)) =
      (periodicPhase (n 0) x * Transverse.unitExp (2 * Real.pi * x)) *
        (periodicPhase (n 1) y * m x y) := by ring
    _ = periodicPhase (n 0 - 1) x * (periodicPhase (n 1) y * m x y) := by
      rw [periodicPhase_mul_unitExp_two_pi]

/-- The exact second-coordinate character shift for `periodicKernel2`. -/
lemma periodicKernel2_unitExpY_mul (m : ℝ → ℝ → ℂ) (n : TwoIndex) :
    periodicKernel2 (fun x y => Transverse.unitExp (2 * Real.pi * y) * m x y) n =
      periodicKernel2 m (n - ![0, 1]) := by
  rw [periodicKernel2_eq_iterated, periodicKernel2_eq_iterated]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, sub_zero, zero_sub]
  have hy := periodicPhase_mul_unitExp_two_pi (n 1) y
  calc
    periodicPhase (n 0) x * (periodicPhase (n 1) y *
        (Transverse.unitExp (2 * Real.pi * y) * m x y)) =
      periodicPhase (n 0) x * ((periodicPhase (n 1) y *
        Transverse.unitExp (2 * Real.pi * y)) * m x y) := by ring
    _ = periodicPhase (n 0) x * (periodicPhase (n 1 - 1) y * m x y) := by rw [hy]

private lemma integrableOn_character_mul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (n : TwoIndex) :
    IntegrableOn
      (fun x : Fin 2 → ℝ =>
        UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) • m (x 0) (x 1))
      {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
  let K : Set (Fin 2 → ℝ) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  have hK : IsCompact K := by
    rw [show K = Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) by
      ext x; simp [K, Fin.forall_fin_two, Pi.le_def]; tauto]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hchar : Continuous (fun x : Fin 2 → ℝ =>
      UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle))) :=
    (UnitAddTorus.mFourier (-n)).continuous.comp
      (continuous_pi fun i : Fin 2 =>
        (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i))
  have hpair : Continuous (fun x : Fin 2 → ℝ => (x 0, x 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have hm' : Continuous (fun x : Fin 2 → ℝ => m (x 0) (x 1)) :=
    (hm.comp hpair).congr fun _ => rfl
  have hcont : Continuous (fun x : Fin 2 → ℝ =>
      UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) • m (x 0) (x 1)) := by
    rw [show (fun x : Fin 2 → ℝ =>
        UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) • m (x 0) (x 1)) =
        (fun x : Fin 2 → ℝ =>
          UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle))) *
        (fun x : Fin 2 → ℝ => m (x 0) (x 1)) by
      funext x
      exact smul_eq_mul _ _]
    exact hchar.mul hm'
  apply (hcont.continuousOn.integrableOn_compact hK).mono_set
  intro x hx
  exact fun i => Set.Ioc_subset_Icc_self (hx i)

/-- Addition of continuous symbols acts pointwise on their period kernels. -/
lemma periodicKernel2_add {m₁ m₂ : ℝ → ℝ → ℂ}
    (h₁ : Continuous (Function.uncurry m₁)) (h₂ : Continuous (Function.uncurry m₂))
    (n : TwoIndex) :
    periodicKernel2 (fun x y => m₁ x y + m₂ x y) n =
      periodicKernel2 m₁ n + periodicKernel2 m₂ n := by
  have hadd : Continuous (Function.uncurry fun x y => m₁ x y + m₂ x y) := by
    rw [show (Function.uncurry fun x y => m₁ x y + m₂ x y) =
      Function.uncurry m₁ + Function.uncurry m₂ by funext p; rfl]
    exact h₁.add h₂
  rw [periodicKernel2_eq_fundamentalSquare_integral hadd,
    periodicKernel2_eq_fundamentalSquare_integral h₁,
    periodicKernel2_eq_fundamentalSquare_integral h₂]
  have hfun : (fun x : Fin 2 → ℝ =>
      UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) •
        (m₁ (x 0) (x 1) + m₂ (x 0) (x 1))) =
      (fun x : Fin 2 → ℝ =>
        UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) • m₁ (x 0) (x 1) +
        UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) • m₂ (x 0) (x 1)) := by
    funext x
    exact smul_add _ _ _
  rw [hfun]
  exact integral_add (integrableOn_character_mul h₁ n) (integrableOn_character_mul h₂ n)

/-- Negation acts pointwise on period kernels, without an integrability gate. -/
lemma periodicKernel2_neg (m : ℝ → ℝ → ℂ) (n : TwoIndex) :
    periodicKernel2 (fun x y => -m x y) n = -periodicKernel2 m n := by
  simpa using periodicKernel2_const_mul (-1 : ℂ) m n

/-- Subtraction of continuous symbols acts pointwise on their period kernels. -/
lemma periodicKernel2_sub {m₁ m₂ : ℝ → ℝ → ℂ}
    (h₁ : Continuous (Function.uncurry m₁)) (h₂ : Continuous (Function.uncurry m₂))
    (n : TwoIndex) :
    periodicKernel2 (fun x y => m₁ x y - m₂ x y) n =
      periodicKernel2 m₁ n - periodicKernel2 m₂ n := by
  rw [show (fun x y => m₁ x y - m₂ x y) = (fun x y => m₁ x y + -m₂ x y) by
    funext x y; rfl]
  have hneg : Continuous (Function.uncurry fun x y => -m₂ x y) := by
    rw [show (Function.uncurry fun x y => -m₂ x y) = -Function.uncurry m₂ by
      funext p; rfl]
    exact h₂.neg
  rw [periodicKernel2_add h₁ hneg, periodicKernel2_neg]
  rfl

private lemma continuous_unitExpX :
    Continuous (Function.uncurry fun x _ : ℝ => Transverse.unitExp (2 * Real.pi * x)) :=
  (contDiff_unitExp.comp (by fun_prop)).continuous.congr fun _ => rfl

private lemma continuous_unitExpY :
    Continuous (Function.uncurry fun _ y : ℝ => Transverse.unitExp (2 * Real.pi * y)) :=
  (contDiff_unitExp.comp (by fun_prop)).continuous.congr fun _ => rfl

private lemma continuous_unitExpX_mul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) :
    Continuous (Function.uncurry fun x y => Transverse.unitExp (2 * Real.pi * x) * m x y) :=
  (continuous_unitExpX.mul hm).congr fun _ => rfl

private lemma continuous_unitExpY_mul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) :
    Continuous (Function.uncurry fun x y => Transverse.unitExp (2 * Real.pi * y) * m x y) :=
  (continuous_unitExpY.mul hm).congr fun _ => rfl

private lemma continuous_xplus_mul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) :
    Continuous (Function.uncurry fun x y =>
      (Transverse.unitExp (2 * Real.pi * x) + 1) * m x y) := by
  rw [show (Function.uncurry fun x y =>
      (Transverse.unitExp (2 * Real.pi * x) + 1) * m x y) =
      (Function.uncurry fun x y => Transverse.unitExp (2 * Real.pi * x) * m x y) +
        Function.uncurry m by
    funext p
    dsimp [Function.uncurry]
    ring]
  exact (continuous_unitExpX_mul hm).add hm

private lemma continuous_yminus_mul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) :
    Continuous (Function.uncurry fun x y =>
      (Transverse.unitExp (2 * Real.pi * y) - 1) * m x y) := by
  rw [show (Function.uncurry fun x y =>
      (Transverse.unitExp (2 * Real.pi * y) - 1) * m x y) =
      (Function.uncurry fun x y => Transverse.unitExp (2 * Real.pi * y) * m x y) -
        Function.uncurry m by
    funext p
    dsimp [Function.uncurry]
    ring]
  exact (continuous_unitExpY_mul hm).sub hm

/-- The kernel of `(exp(2πix)+1)m` is the sum of a backward shift and `m`. -/
lemma periodicKernel2_xplus_mul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (n : TwoIndex) :
    periodicKernel2 (fun x y =>
      (Transverse.unitExp (2 * Real.pi * x) + 1) * m x y) n =
      periodicKernel2 m (n - ![1, 0]) + periodicKernel2 m n := by
  rw [show (fun x y => (Transverse.unitExp (2 * Real.pi * x) + 1) * m x y) =
      (fun x y => Transverse.unitExp (2 * Real.pi * x) * m x y + m x y) by
    funext x y; ring]
  rw [periodicKernel2_add (continuous_unitExpX_mul hm) hm,
    periodicKernel2_unitExpX_mul]

/-- The kernel of `(exp(2πiy)-1)m` is the backward first difference. -/
lemma periodicKernel2_yminus_mul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (n : TwoIndex) :
    periodicKernel2 (fun x y =>
      (Transverse.unitExp (2 * Real.pi * y) - 1) * m x y) n =
      periodicKernel2 m (n - ![0, 1]) - periodicKernel2 m n := by
  rw [show (fun x y => (Transverse.unitExp (2 * Real.pi * y) - 1) * m x y) =
      (fun x y => Transverse.unitExp (2 * Real.pi * y) * m x y - m x y) by
    funext x y; ring]
  rw [periodicKernel2_sub (continuous_unitExpY_mul hm) hm,
    periodicKernel2_unitExpY_mul]

/-- The literal symbol is the `(Eₓ+1)(Eᵧ-1)^2` multiple of the walk symbol. -/
lemma periodicB2A1_eq_literal_factorization (μ x y : ℝ) :
    periodicB2A1 μ x y =
      (Transverse.unitExp (2 * Real.pi * x) + 1) *
        ((Transverse.unitExp (2 * Real.pi * y) - 1) *
          ((Transverse.unitExp (2 * Real.pi * y) - 1) *
            massiveWalkPeriodicSymbol μ x y)) := by
  have hden : (massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) : ℂ) =
      (massiveWalkPeriodicDenominator μ x y : ℂ) := by
    unfold massiveDenominator massiveLambda massiveWalkPeriodicDenominator
    push_cast
    ring
  unfold periodicB2A1 firstFamilyB2A1 Transverse.A1
  rw [hden]
  unfold massiveWalkPeriodicSymbol
  ring

/-- Exact six-coefficient expansion of the literal `b₂A₁` period kernel.
The subtractions in the Fourier indices are forced by `periodicPhase`. -/
theorem periodicKernel2_periodicB2A1_eq_expansion {μ : ℝ} (hμ : 0 < μ)
    (n : TwoIndex) :
    periodicKernel2 (periodicB2A1 μ) n =
      (periodicKernel2 (massiveWalkPeriodicSymbol μ)
          (n - ![1, 0] - ![0, 1] - ![0, 1]) -
        2 * periodicKernel2 (massiveWalkPeriodicSymbol μ) (n - ![1, 0] - ![0, 1]) +
        periodicKernel2 (massiveWalkPeriodicSymbol μ) (n - ![1, 0])) +
      (periodicKernel2 (massiveWalkPeriodicSymbol μ) (n - ![0, 1] - ![0, 1]) -
        2 * periodicKernel2 (massiveWalkPeriodicSymbol μ) (n - ![0, 1]) +
        periodicKernel2 (massiveWalkPeriodicSymbol μ) n) := by
  let m₁ : ℝ → ℝ → ℂ := fun x y =>
    (Transverse.unitExp (2 * Real.pi * y) - 1) * massiveWalkPeriodicSymbol μ x y
  let m₂ : ℝ → ℝ → ℂ := fun x y =>
    (Transverse.unitExp (2 * Real.pi * y) - 1) * m₁ x y
  have hg : Continuous (Function.uncurry (massiveWalkPeriodicSymbol μ)) :=
    (contDiff_massiveWalkPeriodicSymbol hμ).continuous
  have hm₁ : Continuous (Function.uncurry m₁) := continuous_yminus_mul hg
  have hm₂ : Continuous (Function.uncurry m₂) := continuous_yminus_mul hm₁
  have hm₂k (k : TwoIndex) : periodicKernel2 m₂ k =
      periodicKernel2 (massiveWalkPeriodicSymbol μ) (k - ![0, 1] - ![0, 1]) -
        2 * periodicKernel2 (massiveWalkPeriodicSymbol μ) (k - ![0, 1]) +
        periodicKernel2 (massiveWalkPeriodicSymbol μ) k := by
    change periodicKernel2 (fun x y =>
      (Transverse.unitExp (2 * Real.pi * y) - 1) * m₁ x y) k = _
    rw [periodicKernel2_yminus_mul hm₁]
    change periodicKernel2 (fun x y =>
      (Transverse.unitExp (2 * Real.pi * y) - 1) * massiveWalkPeriodicSymbol μ x y)
        (k - ![0, 1]) -
      periodicKernel2 (fun x y =>
        (Transverse.unitExp (2 * Real.pi * y) - 1) * massiveWalkPeriodicSymbol μ x y) k = _
    rw [periodicKernel2_yminus_mul hg, periodicKernel2_yminus_mul hg]
    ring
  calc
    periodicKernel2 (periodicB2A1 μ) n = periodicKernel2 (fun x y =>
        (Transverse.unitExp (2 * Real.pi * x) + 1) * m₂ x y) n := by
      apply congrArg (fun m : ℝ → ℝ → ℂ => periodicKernel2 m n)
      funext x y
      exact periodicB2A1_eq_literal_factorization μ x y
    _ = periodicKernel2 m₂ (n - ![1, 0]) + periodicKernel2 m₂ n :=
      periodicKernel2_xplus_mul hm₂ n
    _ = _ := by rw [hm₂k, hm₂k]

private lemma finTwoArrowEquiv_sub_vec (n : TwoIndex) (a b : ℤ) :
    (finTwoArrowEquiv ℤ) (n - ![a, b]) = (finTwoArrowEquiv ℤ) n - (a, b) := by
  apply Prod.ext <;>
    simp [finTwoArrowEquiv, piFinTwoEquiv, Matrix.vecHead, Matrix.vecTail]

private lemma fourierIndex_ex_ey_ey (n : TwoIndex) :
    n - ![1, 0] - ![0, 1] - ![0, 1] = n - ![1, 2] := by
  ext i
  fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring

private lemma fourierIndex_ex_ey (n : TwoIndex) :
    n - ![1, 0] - ![0, 1] = n - ![1, 1] := by
  ext i
  fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring

private lemma fourierIndex_ey_ey (n : TwoIndex) :
    n - ![0, 1] - ![0, 1] = n - ![0, 2] := by
  ext i
  fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The exact real Green-coefficient expansion on the square lattice. -/
theorem smoothPeriodicKernel2Lattice_periodicB2A1_eq_expansion
    {μ : ℝ} (hμ : 0 < μ) (z : InfiniteVolume.Lattice) :
    smoothPeriodicKernel2Lattice (periodicB2A1 μ) z =
      ((massiveWalkKernel μ (z - (1, 2)) : ℂ) -
        2 * (massiveWalkKernel μ (z - (1, 1)) : ℂ) +
        (massiveWalkKernel μ (z - (1, 0)) : ℂ)) +
      ((massiveWalkKernel μ (z - (0, 2)) : ℂ) -
        2 * (massiveWalkKernel μ (z - (0, 1)) : ℂ) +
        (massiveWalkKernel μ z : ℂ)) := by
  unfold smoothPeriodicKernel2Lattice
  rw [periodicKernel2_periodicB2A1_eq_expansion hμ]
  rw [fourierIndex_ex_ey_ey, fourierIndex_ex_ey, fourierIndex_ey_ey]
  simp only [ComplexJacobiAnger.periodicKernel2_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ,
    finTwoArrowEquiv_sub_vec, Equiv.apply_symm_apply]

/-- The literal kernel as two unit translates of the real north/north second
Green difference.  This is the same `massiveSecondDifferenceCombination` API
whose `ℓ¹` estimate is already verified. -/
def b2A1SecondDifferenceCombination (μ : ℝ) : InfiniteVolume.Lattice → ℂ :=
  massiveSecondDifferenceCombination μ Finset.univ (fun _ : Fin 2 => (1 : ℂ))
    ![(1, 2), (0, 2)] (fun _ => CardinalDirection.north) (fun _ => CardinalDirection.north)

/-- Two-second-difference representation of the literal lattice kernel. -/
theorem smoothPeriodicKernel2Lattice_periodicB2A1_eq_combination
    {μ : ℝ} (hμ : 0 < μ) (z : InfiniteVolume.Lattice) :
    smoothPeriodicKernel2Lattice (periodicB2A1 μ) z =
      b2A1SecondDifferenceCombination μ z := by
  rw [smoothPeriodicKernel2Lattice_periodicB2A1_eq_expansion hμ]
  unfold b2A1SecondDifferenceCombination
  rw [massiveSecondDifferenceCombination_apply hμ]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, one_mul]
  simp_rw [massiveSecondDifferenceKernel_eq_difference hμ]
  unfold difference directionVector
  push_cast
  have h₁ : z - (1, 2) + (0, 1) = z - (1, 1) := by
    apply Prod.ext <;> simp <;> ring
  have h₂ : z - (1, 2) + (0, 1) + (0, 1) = z - (1, 0) := by
    apply Prod.ext <;> simp <;> ring
  have h₃ : z - (0, 2) + (0, 1) = z - (0, 1) := by
    apply Prod.ext <;> simp <;> ring
  have h₄ : z - (0, 2) + (0, 1) + (0, 1) = z := by
    apply Prod.ext <;> simp <;> ring
  rw [h₂, h₁, h₄, h₃]
  ring

/-- Direct two-term form using the real north/north second differences of
`massiveWalkKernel`, coerced coefficientwise to `ℂ`. -/
theorem smoothPeriodicKernel2Lattice_periodicB2A1_eq_secondDifferences
    {μ : ℝ} (hμ : 0 < μ) (z : InfiniteVolume.Lattice) :
    smoothPeriodicKernel2Lattice (periodicB2A1 μ) z =
      complexMassiveWalkKernelSecondDifference μ CardinalDirection.north
          CardinalDirection.north (z - (1, 2)) +
        complexMassiveWalkKernelSecondDifference μ CardinalDirection.north
          CardinalDirection.north (z - (0, 2)) := by
  rw [smoothPeriodicKernel2Lattice_periodicB2A1_eq_combination hμ]
  unfold b2A1SecondDifferenceCombination massiveSecondDifferenceCombination
    finiteCoefficientCombination translatedCoefficient
  simp [Fin.sum_univ_two]

/-- The second-difference combination costs exactly two copies of `32 / μ`. -/
theorem tsum_norm_b2A1SecondDifferenceCombination_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' z, ‖b2A1SecondDifferenceCombination μ z‖) ≤ 64 / μ := by
  calc
    (∑' z, ‖b2A1SecondDifferenceCombination μ z‖) ≤
        (∑ _i ∈ (Finset.univ : Finset (Fin 2)), ‖(1 : ℂ)‖) * (32 * μ⁻¹) :=
      tsum_norm_massiveSecondDifferenceCombination_le hμ Finset.univ
        (fun _ : Fin 2 => (1 : ℂ)) ![(1, 2), (0, 2)]
        (fun _ => CardinalDirection.north) (fun _ => CardinalDirection.north)
    _ = 64 / μ := by
      norm_num [Fin.sum_univ_two, div_eq_mul_inv]
      ring

/-- Mass-dependent `ℓ¹` bound for the literal periodic `b₂A₁` kernel. -/
theorem tsum_norm_periodicKernel2_periodicB2A1_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' n, ‖periodicKernel2 (periodicB2A1 μ) n‖) ≤ 64 / μ := by
  rw [← tsum_norm_smoothPeriodicKernel2Lattice]
  calc
    (∑' z, ‖smoothPeriodicKernel2Lattice (periodicB2A1 μ) z‖) =
        ∑' z, ‖b2A1SecondDifferenceCombination μ z‖ := by
      apply tsum_congr
      intro z
      rw [smoothPeriodicKernel2Lattice_periodicB2A1_eq_combination hμ]
    _ ≤ 64 / μ := tsum_norm_b2A1SecondDifferenceCombination_le hμ

/-- All-`Lp` convolution bound for the literal `b₂A₁/(μ+Λ)` multiplier.
The constant is genuinely mass-dependent; no small-mass uniform bound is
asserted here. -/
theorem norm_convolutionOperator_periodicB2A1_le_sixtyFour_div
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
      (smoothPeriodicKernel2Lattice (periodicB2A1 μ))‖ ≤ 64 / μ :=
  (norm_convolutionOperator_periodicB2A1_le D p hμ).trans
    (tsum_norm_periodicKernel2_periodicB2A1_le hμ)

/-- Application form of the mass-dependent all-`Lp` convolution bound. -/
theorem norm_convolutionOperator_periodicB2A1_apply_le_sixtyFour_div
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ p (InfiniteVolume.PhaseAugmented.law D)) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
      (smoothPeriodicKernel2Lattice (periodicB2A1 μ)) v‖ ≤ (64 / μ) * ‖v‖ :=
  (InfiniteVolume.PhaseAugmented.convolutionOperator D p
    (smoothPeriodicKernel2Lattice (periodicB2A1 μ))).le_of_opNorm_le
      (norm_convolutionOperator_periodicB2A1_le_sixtyFour_div D p hμ) v

end
end MassiveMultiplier
end SquareIce
