import SquareIce.Analysis.Multipliers.MassiveB2A1SecondDifference
import SquareIce.Analysis.Multipliers.Symbols.FirstFamilyB2A2

/-!
# Remaining first-family massive coefficient representations

This module treats the literal period-one symbols `b₁A₁`, `b₁A₂`, and
`b₂A₂`. Each lattice kernel is written as two fixed translates of a real
second difference of `massiveWalkKernel`, with its exact sign. The resulting
`ℓ¹` and phase-augmented convolution estimates have the explicit factor
`64 / μ`; no mass-uniform assertion is made.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce
namespace MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin MassiveHeat

set_option maxHeartbeats 800000

/-- The literal `b₁A₁/(μ+Λ)` symbol in period-one coordinates. -/
def periodicB1A1Coefficient (μ : ℝ) : ℝ → ℝ → ℂ :=
  fun x y => firstMassiveSymbol μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- The literal `b₂A₂/(μ+Λ)` symbol in period-one coordinates. -/
def periodicB2A2Coefficient (μ : ℝ) : ℝ → ℝ → ℂ :=
  fun x y => firstFamilyB2A2 μ (2 * Real.pi * x) (2 * Real.pi * y)

lemma contDiff_periodicB1A1Coefficient {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB1A1Coefficient μ)) := by
  have hexp : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      Transverse.unitExp (2 * Real.pi * p.1)) :=
    contDiff_unitExp.comp (by fun_prop)
  have hexpy : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      Transverse.unitExp (2 * Real.pi * p.2)) :=
    contDiff_unitExp.comp (by fun_prop)
  have hcosx : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      Real.cos (2 * Real.pi * p.1)) := Real.contDiff_cos.comp (by fun_prop)
  have hcosy : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      Real.cos (2 * Real.pi * p.2)) := Real.contDiff_cos.comp (by fun_prop)
  have hden : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      massiveDenominator μ (2 * Real.pi * p.1) (2 * Real.pi * p.2)) := by
    unfold massiveDenominator massiveLambda
    exact contDiff_const.add ((contDiff_const.sub (contDiff_const.mul hcosx)).sub
      (contDiff_const.mul hcosy))
  unfold periodicB1A1Coefficient firstMassiveSymbol massiveNumerator
    gradientComponent Transverse.A1 Function.uncurry
  simp only [div_eq_mul_inv]
  apply ContDiff.mul
  · exact (hexp.sub contDiff_const).mul
      ((hexpy.sub contDiff_const).mul (hexp.add contDiff_const))
  · apply ContDiff.inv
    · exact Complex.ofRealCLM.contDiff.comp hden
    · intro p
      exact Complex.ofReal_ne_zero.mpr
        (massiveDenominator_pos (x := 2 * Real.pi * p.1)
          (y := 2 * Real.pi * p.2) hμ).ne'

lemma periodic_x_periodicB1A1Coefficient (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => periodicB1A1Coefficient μ x y) 1 := by
  intro x
  unfold periodicB1A1Coefficient firstMassiveSymbol massiveNumerator
    gradientComponent Transverse.A1 massiveDenominator massiveLambda
  dsimp only
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
    unitExp_add_two_pi, Real.cos_add_two_pi]

lemma periodic_y_periodicB1A1Coefficient (μ : ℝ) (x : ℝ) :
    Function.Periodic (periodicB1A1Coefficient μ x) 1 := by
  intro y
  unfold periodicB1A1Coefficient firstMassiveSymbol massiveNumerator
    gradientComponent Transverse.A1 massiveDenominator massiveLambda
  rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring,
    unitExp_add_two_pi, Real.cos_add_two_pi]

lemma periodicB2A2Coefficient_eq_neg_swap (μ x y : ℝ) :
    periodicB2A2Coefficient μ x y = -periodicB1A1Coefficient μ y x := by
  exact firstFamilyB2A2_eq_neg_swap μ (2 * Real.pi * x) (2 * Real.pi * y)

lemma contDiff_periodicB2A2Coefficient {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB2A2Coefficient μ)) := by
  have hswap : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      periodicB1A1Coefficient μ p.2 p.1) := by
    have h := (contDiff_periodicB1A1Coefficient hμ).comp
      (contDiff_snd.prodMk contDiff_fst)
    exact h
  have hneg : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      -periodicB1A1Coefficient μ p.2 p.1) := hswap.neg
  rw [show Function.uncurry (periodicB2A2Coefficient μ) =
      (fun p : ℝ × ℝ => periodicB2A2Coefficient μ p.1 p.2) from rfl]
  rw [show (fun p : ℝ × ℝ => periodicB2A2Coefficient μ p.1 p.2) =
      (fun p : ℝ × ℝ => -periodicB1A1Coefficient μ p.2 p.1) from
    funext fun p => periodicB2A2Coefficient_eq_neg_swap μ p.1 p.2]
  exact hneg

lemma periodic_x_periodicB2A2Coefficient (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => periodicB2A2Coefficient μ x y) 1 := by
  intro x
  change periodicB2A2Coefficient μ (x + 1) y = periodicB2A2Coefficient μ x y
  rw [periodicB2A2Coefficient_eq_neg_swap, periodicB2A2Coefficient_eq_neg_swap]
  exact congrArg Neg.neg (periodic_y_periodicB1A1Coefficient μ y x)

lemma periodic_y_periodicB2A2Coefficient (μ : ℝ) (x : ℝ) :
    Function.Periodic (periodicB2A2Coefficient μ x) 1 := by
  intro y
  rw [periodicB2A2Coefficient_eq_neg_swap, periodicB2A2Coefficient_eq_neg_swap]
  exact congrArg Neg.neg (periodic_x_periodicB1A1Coefficient μ x y)

/-- Reindexing a subtracted Fourier vector on the square lattice. -/
lemma coefficientFinTwoArrowEquiv_sub_vec (n : TwoIndex) (a b : ℤ) :
    (finTwoArrowEquiv ℤ) (n - ![a, b]) =
      (finTwoArrowEquiv ℤ) n - (a, b) := by
  apply Prod.ext <;>
    simp [finTwoArrowEquiv, piFinTwoEquiv, Matrix.vecHead, Matrix.vecTail]

lemma coefficientSymm_sub_vec (z : InfiniteVolume.Lattice) (a b : ℤ) :
    (finTwoArrowEquiv ℤ).symm z - ![a, b] =
      (finTwoArrowEquiv ℤ).symm (z - (a, b)) := by
  apply (finTwoArrowEquiv ℤ).injective
  rw [coefficientFinTwoArrowEquiv_sub_vec]
  simp only [Equiv.apply_symm_apply]

private lemma coefficientContinuousUnitExpX :
    Continuous (Function.uncurry fun x _ : ℝ =>
      Transverse.unitExp (2 * Real.pi * x)) :=
  (contDiff_unitExp.comp (by fun_prop)).continuous.congr fun _ => rfl

private lemma coefficientContinuousUnitExpY :
    Continuous (Function.uncurry fun _ y : ℝ =>
      Transverse.unitExp (2 * Real.pi * y)) :=
  (contDiff_unitExp.comp (by fun_prop)).continuous.congr fun _ => rfl

private lemma coefficientContinuousUnitExpXMul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) :
    Continuous (Function.uncurry fun x y =>
      Transverse.unitExp (2 * Real.pi * x) * m x y) :=
  (coefficientContinuousUnitExpX.mul hm).congr fun _ => rfl

private lemma coefficientContinuousUnitExpYMul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) :
    Continuous (Function.uncurry fun x y =>
      Transverse.unitExp (2 * Real.pi * y) * m x y) :=
  (coefficientContinuousUnitExpY.mul hm).congr fun _ => rfl

private lemma coefficientContinuousXPlusMul {m : ℝ → ℝ → ℂ}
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
  exact (coefficientContinuousUnitExpXMul hm).add hm

private lemma coefficientContinuousXMinusMul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) :
    Continuous (Function.uncurry fun x y =>
      (Transverse.unitExp (2 * Real.pi * x) - 1) * m x y) := by
  rw [show (Function.uncurry fun x y =>
      (Transverse.unitExp (2 * Real.pi * x) - 1) * m x y) =
      (Function.uncurry fun x y => Transverse.unitExp (2 * Real.pi * x) * m x y) -
        Function.uncurry m by
    funext p
    dsimp [Function.uncurry]
    ring]
  exact (coefficientContinuousUnitExpXMul hm).sub hm

private lemma coefficientContinuousYMinusMul {m : ℝ → ℝ → ℂ}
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
  exact (coefficientContinuousUnitExpYMul hm).sub hm

private lemma coefficientContinuousYPlusMul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) :
    Continuous (Function.uncurry fun x y =>
      (Transverse.unitExp (2 * Real.pi * y) + 1) * m x y) := by
  rw [show (Function.uncurry fun x y =>
      (Transverse.unitExp (2 * Real.pi * y) + 1) * m x y) =
      (Function.uncurry fun x y => Transverse.unitExp (2 * Real.pi * y) * m x y) +
        Function.uncurry m by
    funext p
    dsimp [Function.uncurry]
    ring]
  exact (coefficientContinuousUnitExpYMul hm).add hm

/-- The kernel of `(exp(2πix)-1)m` is the backward first difference. -/
lemma coefficient_periodicKernel2_xminus_mul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (n : TwoIndex) :
    periodicKernel2 (fun x y =>
      (Transverse.unitExp (2 * Real.pi * x) - 1) * m x y) n =
      periodicKernel2 m (n - ![1, 0]) - periodicKernel2 m n := by
  rw [show (fun x y => (Transverse.unitExp (2 * Real.pi * x) - 1) * m x y) =
      (fun x y => Transverse.unitExp (2 * Real.pi * x) * m x y - m x y) by
    funext x y; ring]
  rw [periodicKernel2_sub (coefficientContinuousUnitExpXMul hm) hm,
    periodicKernel2_unitExpX_mul]

/-- The kernel of `(exp(2πiy)+1)m` is a backward shift plus the kernel. -/
lemma coefficient_periodicKernel2_yplus_mul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (n : TwoIndex) :
    periodicKernel2 (fun x y =>
      (Transverse.unitExp (2 * Real.pi * y) + 1) * m x y) n =
      periodicKernel2 m (n - ![0, 1]) + periodicKernel2 m n := by
  rw [show (fun x y => (Transverse.unitExp (2 * Real.pi * y) + 1) * m x y) =
      (fun x y => Transverse.unitExp (2 * Real.pi * y) * m x y + m x y) by
    funext x y; ring]
  rw [periodicKernel2_add (coefficientContinuousUnitExpYMul hm) hm,
    periodicKernel2_unitExpY_mul]

lemma coefficient_smoothLattice_xplus_mul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (z : InfiniteVolume.Lattice) :
    smoothPeriodicKernel2Lattice (fun x y =>
      (Transverse.unitExp (2 * Real.pi * x) + 1) * m x y) z =
      smoothPeriodicKernel2Lattice m (z - (1, 0)) +
        smoothPeriodicKernel2Lattice m z := by
  unfold smoothPeriodicKernel2Lattice
  rw [periodicKernel2_xplus_mul hm, coefficientSymm_sub_vec]

lemma coefficient_smoothLattice_xminus_mul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (z : InfiniteVolume.Lattice) :
    smoothPeriodicKernel2Lattice (fun x y =>
      (Transverse.unitExp (2 * Real.pi * x) - 1) * m x y) z =
      smoothPeriodicKernel2Lattice m (z - (1, 0)) -
        smoothPeriodicKernel2Lattice m z := by
  unfold smoothPeriodicKernel2Lattice
  rw [coefficient_periodicKernel2_xminus_mul hm, coefficientSymm_sub_vec]

lemma coefficient_smoothLattice_yminus_mul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (z : InfiniteVolume.Lattice) :
    smoothPeriodicKernel2Lattice (fun x y =>
      (Transverse.unitExp (2 * Real.pi * y) - 1) * m x y) z =
      smoothPeriodicKernel2Lattice m (z - (0, 1)) -
        smoothPeriodicKernel2Lattice m z := by
  unfold smoothPeriodicKernel2Lattice
  rw [periodicKernel2_yminus_mul hm, coefficientSymm_sub_vec]

lemma coefficient_smoothLattice_yplus_mul {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (z : InfiniteVolume.Lattice) :
    smoothPeriodicKernel2Lattice (fun x y =>
      (Transverse.unitExp (2 * Real.pi * y) + 1) * m x y) z =
      smoothPeriodicKernel2Lattice m (z - (0, 1)) +
        smoothPeriodicKernel2Lattice m z := by
  unfold smoothPeriodicKernel2Lattice
  rw [coefficient_periodicKernel2_yplus_mul hm, coefficientSymm_sub_vec]

lemma coefficient_smoothLattice_neg (m : ℝ → ℝ → ℂ)
    (z : InfiniteVolume.Lattice) :
    smoothPeriodicKernel2Lattice (fun x y => -m x y) z =
      -smoothPeriodicKernel2Lattice m z := by
  unfold smoothPeriodicKernel2Lattice
  rw [periodicKernel2_neg]

/-- Direct period-one identification with the paper's literal `b₁A₁` symbol. -/
theorem periodicB1A1Coefficient_eq_paper (μ x y : ℝ) :
    periodicB1A1Coefficient μ x y =
      (unitExp (2 * Real.pi * x) - 1) *
        Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y) /
        ((μ + complexGradientSymbol (2 * Real.pi * x) (2 * Real.pi * y) : ℝ) : ℂ) :=
  firstMassiveSymbol_eq_paper μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- Direct period-one identification with the paper's literal `b₁A₂` symbol. -/
theorem periodicB1A2_eq_paper_coefficient (μ x y : ℝ) :
    periodicB1A2 μ x y =
      (unitExp (2 * Real.pi * x) - 1) *
        Transverse.A2 (2 * Real.pi * x) (2 * Real.pi * y) /
        ((μ + complexGradientSymbol (2 * Real.pi * x) (2 * Real.pi * y) : ℝ) : ℂ) :=
  firstFamilyB1A2_eq_paper μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- Direct period-one identification with the paper's literal `b₂A₂` symbol. -/
theorem periodicB2A2Coefficient_eq_paper (μ x y : ℝ) :
    periodicB2A2Coefficient μ x y =
      (unitExp (2 * Real.pi * y) - 1) *
        Transverse.A2 (2 * Real.pi * x) (2 * Real.pi * y) /
        ((μ + complexGradientSymbol (2 * Real.pi * x) (2 * Real.pi * y) : ℝ) : ℂ) :=
  firstFamilyB2A2_eq_paper μ (2 * Real.pi * x) (2 * Real.pi * y)

lemma periodicB1A1Coefficient_eq_factorization (μ x y : ℝ) :
    periodicB1A1Coefficient μ x y =
      (Transverse.unitExp (2 * Real.pi * x) + 1) *
        ((Transverse.unitExp (2 * Real.pi * x) - 1) *
          ((Transverse.unitExp (2 * Real.pi * y) - 1) *
            massiveWalkPeriodicSymbol μ x y)) := by
  have hden : (massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) : ℂ) =
      (massiveWalkPeriodicDenominator μ x y : ℂ) := by
    unfold massiveDenominator massiveLambda massiveWalkPeriodicDenominator
    push_cast
    ring
  unfold periodicB1A1Coefficient firstMassiveSymbol massiveNumerator
    gradientComponent Transverse.A1
  rw [hden]
  unfold massiveWalkPeriodicSymbol
  ring

lemma periodicB1A2_eq_coefficient_factorization (μ x y : ℝ) :
    periodicB1A2 μ x y =
      -((Transverse.unitExp (2 * Real.pi * y) + 1) *
        ((Transverse.unitExp (2 * Real.pi * x) - 1) *
          ((Transverse.unitExp (2 * Real.pi * x) - 1) *
            massiveWalkPeriodicSymbol μ x y))) := by
  have hden : (massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) : ℂ) =
      (massiveWalkPeriodicDenominator μ x y : ℂ) := by
    unfold massiveDenominator massiveLambda massiveWalkPeriodicDenominator
    push_cast
    ring
  unfold periodicB1A2 firstFamilyB1A2 Transverse.A2
  rw [hden]
  unfold massiveWalkPeriodicSymbol
  ring

lemma periodicB2A2Coefficient_eq_factorization (μ x y : ℝ) :
    periodicB2A2Coefficient μ x y =
      -((Transverse.unitExp (2 * Real.pi * y) + 1) *
        ((Transverse.unitExp (2 * Real.pi * x) - 1) *
          ((Transverse.unitExp (2 * Real.pi * y) - 1) *
            massiveWalkPeriodicSymbol μ x y))) := by
  have hden : (massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) : ℂ) =
      (massiveWalkPeriodicDenominator μ x y : ℂ) := by
    unfold massiveDenominator massiveLambda massiveWalkPeriodicDenominator
    push_cast
    ring
  unfold periodicB2A2Coefficient firstFamilyB2A2 Transverse.A2
  rw [hden]
  unfold massiveWalkPeriodicSymbol
  ring

/-- Two translated mixed second differences for the literal `b₁A₁` kernel. -/
theorem smoothPeriodicKernel2Lattice_periodicB1A1Coefficient_eq_secondDifferences
    {μ : ℝ} (hμ : 0 < μ) (z : InfiniteVolume.Lattice) :
    smoothPeriodicKernel2Lattice (periodicB1A1Coefficient μ) z =
      complexMassiveWalkKernelSecondDifference μ CardinalDirection.east
          CardinalDirection.north (z - (2, 1)) +
        complexMassiveWalkKernelSecondDifference μ CardinalDirection.east
          CardinalDirection.north (z - (1, 1)) := by
  let g : ℝ → ℝ → ℂ := massiveWalkPeriodicSymbol μ
  let m₁ : ℝ → ℝ → ℂ := fun x y =>
    (Transverse.unitExp (2 * Real.pi * y) - 1) * g x y
  let m₂ : ℝ → ℝ → ℂ := fun x y =>
    (Transverse.unitExp (2 * Real.pi * x) - 1) * m₁ x y
  have hg : Continuous (Function.uncurry g) :=
    (contDiff_massiveWalkPeriodicSymbol hμ).continuous
  have hm₁ : Continuous (Function.uncurry m₁) := coefficientContinuousYMinusMul hg
  have hm₂ : Continuous (Function.uncurry m₂) := coefficientContinuousXMinusMul hm₁
  rw [show periodicB1A1Coefficient μ = fun x y =>
      (Transverse.unitExp (2 * Real.pi * x) + 1) * m₂ x y from by
    funext x y
    exact periodicB1A1Coefficient_eq_factorization μ x y]
  rw [coefficient_smoothLattice_xplus_mul hm₂]
  simp_rw [show m₂ = fun x y =>
      (Transverse.unitExp (2 * Real.pi * x) - 1) * m₁ x y from rfl,
    coefficient_smoothLattice_xminus_mul hm₁]
  simp_rw [show m₁ = fun x y =>
      (Transverse.unitExp (2 * Real.pi * y) - 1) * g x y from rfl,
    coefficient_smoothLattice_yminus_mul hg]
  simp_rw [show g = massiveWalkPeriodicSymbol μ from rfl,
    ComplexJacobiAnger.smoothPeriodicKernel2Lattice_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ]
  unfold complexMassiveWalkKernelSecondDifference difference directionVector
  push_cast
  have h₁ : z - (2, 1) + (0, 1) + (1, 0) = z - (1, 0) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₂ : z - (2, 1) + (0, 1) = z - (2, 0) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₃ : z - (2, 1) + (1, 0) = z - (1, 1) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₄ : z - (1, 1) + (0, 1) + (1, 0) = z := by
    apply Prod.ext <;> dsimp <;> ring
  have h₅ : z - (1, 1) + (0, 1) = z - (1, 0) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₆ : z - (1, 1) + (1, 0) = z - (0, 1) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₇ : z - (1, 0) - (1, 0) = z - (2, 0) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₈ : z - (2, 0) - (0, 1) = z - (2, 1) := by
    apply Prod.ext <;> dsimp <;> ring
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
  ring

/-- Two negatively signed translated east/east second differences for the
literal `b₁A₂` kernel. -/
theorem smoothPeriodicKernel2Lattice_periodicB1A2_eq_secondDifferences
    {μ : ℝ} (hμ : 0 < μ) (z : InfiniteVolume.Lattice) :
    smoothPeriodicKernel2Lattice (periodicB1A2 μ) z =
      -(complexMassiveWalkKernelSecondDifference μ CardinalDirection.east
          CardinalDirection.east (z - (2, 1)) +
        complexMassiveWalkKernelSecondDifference μ CardinalDirection.east
          CardinalDirection.east (z - (2, 0))) := by
  let g : ℝ → ℝ → ℂ := massiveWalkPeriodicSymbol μ
  let m₁ : ℝ → ℝ → ℂ := fun x y =>
    (Transverse.unitExp (2 * Real.pi * x) - 1) * g x y
  let m₂ : ℝ → ℝ → ℂ := fun x y =>
    (Transverse.unitExp (2 * Real.pi * x) - 1) * m₁ x y
  have hg : Continuous (Function.uncurry g) :=
    (contDiff_massiveWalkPeriodicSymbol hμ).continuous
  have hm₁ : Continuous (Function.uncurry m₁) := coefficientContinuousXMinusMul hg
  have hm₂ : Continuous (Function.uncurry m₂) := coefficientContinuousXMinusMul hm₁
  rw [show periodicB1A2 μ = fun x y =>
      -((Transverse.unitExp (2 * Real.pi * y) + 1) * m₂ x y) from by
    funext x y
    exact periodicB1A2_eq_coefficient_factorization μ x y]
  rw [coefficient_smoothLattice_neg, coefficient_smoothLattice_yplus_mul hm₂]
  simp_rw [show m₂ = fun x y =>
      (Transverse.unitExp (2 * Real.pi * x) - 1) * m₁ x y from rfl,
    coefficient_smoothLattice_xminus_mul hm₁]
  simp_rw [show m₁ = fun x y =>
      (Transverse.unitExp (2 * Real.pi * x) - 1) * g x y from rfl,
    coefficient_smoothLattice_xminus_mul hg]
  simp_rw [show g = massiveWalkPeriodicSymbol μ from rfl,
    ComplexJacobiAnger.smoothPeriodicKernel2Lattice_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ]
  unfold complexMassiveWalkKernelSecondDifference difference directionVector
  push_cast
  have h₁ : z - (2, 1) + (1, 0) + (1, 0) = z - (0, 1) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₂ : z - (2, 1) + (1, 0) = z - (1, 1) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₃ : z - (2, 0) + (1, 0) + (1, 0) = z := by
    apply Prod.ext <;> dsimp <;> ring
  have h₄ : z - (2, 0) + (1, 0) = z - (1, 0) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₅ : z - (0, 1) - (1, 0) - (1, 0) = z - (2, 1) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₆ : z - (0, 1) - (1, 0) = z - (1, 1) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₇ : z - (1, 0) - (1, 0) = z - (2, 0) := by
    apply Prod.ext <;> dsimp <;> ring
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇]
  ring

/-- Two negatively signed translated mixed second differences for the literal
`b₂A₂` kernel. -/
theorem smoothPeriodicKernel2Lattice_periodicB2A2Coefficient_eq_secondDifferences
    {μ : ℝ} (hμ : 0 < μ) (z : InfiniteVolume.Lattice) :
    smoothPeriodicKernel2Lattice (periodicB2A2Coefficient μ) z =
      -(complexMassiveWalkKernelSecondDifference μ CardinalDirection.east
          CardinalDirection.north (z - (1, 2)) +
        complexMassiveWalkKernelSecondDifference μ CardinalDirection.east
          CardinalDirection.north (z - (1, 1))) := by
  let g : ℝ → ℝ → ℂ := massiveWalkPeriodicSymbol μ
  let m₁ : ℝ → ℝ → ℂ := fun x y =>
    (Transverse.unitExp (2 * Real.pi * y) - 1) * g x y
  let m₂ : ℝ → ℝ → ℂ := fun x y =>
    (Transverse.unitExp (2 * Real.pi * x) - 1) * m₁ x y
  have hg : Continuous (Function.uncurry g) :=
    (contDiff_massiveWalkPeriodicSymbol hμ).continuous
  have hm₁ : Continuous (Function.uncurry m₁) := coefficientContinuousYMinusMul hg
  have hm₂ : Continuous (Function.uncurry m₂) := coefficientContinuousXMinusMul hm₁
  rw [show periodicB2A2Coefficient μ = fun x y =>
      -((Transverse.unitExp (2 * Real.pi * y) + 1) * m₂ x y) from by
    funext x y
    exact periodicB2A2Coefficient_eq_factorization μ x y]
  rw [coefficient_smoothLattice_neg, coefficient_smoothLattice_yplus_mul hm₂]
  simp_rw [show m₂ = fun x y =>
      (Transverse.unitExp (2 * Real.pi * x) - 1) * m₁ x y from rfl,
    coefficient_smoothLattice_xminus_mul hm₁]
  simp_rw [show m₁ = fun x y =>
      (Transverse.unitExp (2 * Real.pi * y) - 1) * g x y from rfl,
    coefficient_smoothLattice_yminus_mul hg]
  simp_rw [show g = massiveWalkPeriodicSymbol μ from rfl,
    ComplexJacobiAnger.smoothPeriodicKernel2Lattice_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ]
  unfold complexMassiveWalkKernelSecondDifference difference directionVector
  push_cast
  have h₁ : z - (1, 2) + (0, 1) + (1, 0) = z - (0, 1) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₂ : z - (1, 2) + (0, 1) = z - (1, 1) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₃ : z - (1, 2) + (1, 0) = z - (0, 2) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₄ : z - (1, 1) + (0, 1) + (1, 0) = z := by
    apply Prod.ext <;> dsimp <;> ring
  have h₅ : z - (1, 1) + (0, 1) = z - (1, 0) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₆ : z - (1, 1) + (1, 0) = z - (0, 1) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₇ : z - (0, 1) - (1, 0) - (0, 1) = z - (1, 2) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₈ : z - (0, 1) - (1, 0) = z - (1, 1) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₉ : z - (0, 1) - (0, 1) = z - (0, 2) := by
    apply Prod.ext <;> dsimp <;> ring
  have h₁₀ : z - (1, 0) - (0, 1) = z - (1, 1) := by
    apply Prod.ext <;> dsimp <;> ring
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀]
  ring

/-- The two-term mixed-difference assembly for `b₁A₁`. -/
def b1A1MixedSecondDifferenceCombination (μ : ℝ) : InfiniteVolume.Lattice → ℂ :=
  massiveSecondDifferenceCombination μ Finset.univ (fun _ : Fin 2 => (1 : ℂ))
    ![(2, 1), (1, 1)] (fun _ => CardinalDirection.east)
      (fun _ => CardinalDirection.north)

/-- The two negatively signed east/east-difference terms for `b₁A₂`. -/
def b1A2EastSecondDifferenceCombination (μ : ℝ) : InfiniteVolume.Lattice → ℂ :=
  massiveSecondDifferenceCombination μ Finset.univ (fun _ : Fin 2 => (-1 : ℂ))
    ![(2, 1), (2, 0)] (fun _ => CardinalDirection.east)
      (fun _ => CardinalDirection.east)

/-- The two negatively signed mixed-difference terms for `b₂A₂`. -/
def b2A2MixedSecondDifferenceCombination (μ : ℝ) : InfiniteVolume.Lattice → ℂ :=
  massiveSecondDifferenceCombination μ Finset.univ (fun _ : Fin 2 => (-1 : ℂ))
    ![(1, 2), (1, 1)] (fun _ => CardinalDirection.east)
      (fun _ => CardinalDirection.north)

theorem smoothPeriodicKernel2Lattice_periodicB1A1Coefficient_eq_combination
    {μ : ℝ} (hμ : 0 < μ) (z : InfiniteVolume.Lattice) :
    smoothPeriodicKernel2Lattice (periodicB1A1Coefficient μ) z =
      b1A1MixedSecondDifferenceCombination μ z := by
  rw [smoothPeriodicKernel2Lattice_periodicB1A1Coefficient_eq_secondDifferences hμ]
  unfold b1A1MixedSecondDifferenceCombination massiveSecondDifferenceCombination
    finiteCoefficientCombination translatedCoefficient
  simp [Fin.sum_univ_two]

theorem smoothPeriodicKernel2Lattice_periodicB1A2_eq_combination
    {μ : ℝ} (hμ : 0 < μ) (z : InfiniteVolume.Lattice) :
    smoothPeriodicKernel2Lattice (periodicB1A2 μ) z =
      b1A2EastSecondDifferenceCombination μ z := by
  rw [smoothPeriodicKernel2Lattice_periodicB1A2_eq_secondDifferences hμ]
  unfold b1A2EastSecondDifferenceCombination massiveSecondDifferenceCombination
    finiteCoefficientCombination translatedCoefficient
  simp [Fin.sum_univ_two]

theorem smoothPeriodicKernel2Lattice_periodicB2A2Coefficient_eq_combination
    {μ : ℝ} (hμ : 0 < μ) (z : InfiniteVolume.Lattice) :
    smoothPeriodicKernel2Lattice (periodicB2A2Coefficient μ) z =
      b2A2MixedSecondDifferenceCombination μ z := by
  rw [smoothPeriodicKernel2Lattice_periodicB2A2Coefficient_eq_secondDifferences hμ]
  unfold b2A2MixedSecondDifferenceCombination massiveSecondDifferenceCombination
    finiteCoefficientCombination translatedCoefficient
  simp [Fin.sum_univ_two]

theorem summable_b1A1MixedSecondDifferenceCombination {μ : ℝ} (hμ : 0 < μ) :
    Summable (b1A1MixedSecondDifferenceCombination μ) :=
  summable_massiveSecondDifferenceCombination hμ Finset.univ
    (fun _ : Fin 2 => (1 : ℂ)) ![(2, 1), (1, 1)]
    (fun _ => CardinalDirection.east) (fun _ => CardinalDirection.north)

theorem summable_b1A2EastSecondDifferenceCombination {μ : ℝ} (hμ : 0 < μ) :
    Summable (b1A2EastSecondDifferenceCombination μ) :=
  summable_massiveSecondDifferenceCombination hμ Finset.univ
    (fun _ : Fin 2 => (-1 : ℂ)) ![(2, 1), (2, 0)]
    (fun _ => CardinalDirection.east) (fun _ => CardinalDirection.east)

theorem summable_b2A2MixedSecondDifferenceCombination {μ : ℝ} (hμ : 0 < μ) :
    Summable (b2A2MixedSecondDifferenceCombination μ) :=
  summable_massiveSecondDifferenceCombination hμ Finset.univ
    (fun _ : Fin 2 => (-1 : ℂ)) ![(1, 2), (1, 1)]
    (fun _ => CardinalDirection.east) (fun _ => CardinalDirection.north)

private lemma tsum_norm_twoSecondDifferenceCombination_le {μ : ℝ} (hμ : 0 < μ)
    (c : ℂ) (hc : ‖c‖ = 1) (t₀ t₁ : InfiniteVolume.Lattice)
    (a b : CardinalDirection) :
    (∑' z, ‖massiveSecondDifferenceCombination μ Finset.univ
      (fun _ : Fin 2 => c) ![t₀, t₁] (fun _ => a) (fun _ => b) z‖) ≤ 64 / μ := by
  calc
    (∑' z, ‖massiveSecondDifferenceCombination μ Finset.univ
        (fun _ : Fin 2 => c) ![t₀, t₁] (fun _ => a) (fun _ => b) z‖) ≤
        (∑ _i ∈ (Finset.univ : Finset (Fin 2)), ‖c‖) * (32 * μ⁻¹) :=
      tsum_norm_massiveSecondDifferenceCombination_le hμ Finset.univ
        (fun _ : Fin 2 => c) ![t₀, t₁] (fun _ => a) (fun _ => b)
    _ = 64 / μ := by
      norm_num [Fin.sum_univ_two, hc, div_eq_mul_inv]
      ring

theorem tsum_norm_b1A1MixedSecondDifferenceCombination_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' z, ‖b1A1MixedSecondDifferenceCombination μ z‖) ≤ 64 / μ :=
  tsum_norm_twoSecondDifferenceCombination_le hμ 1 (by norm_num)
    (2, 1) (1, 1) CardinalDirection.east CardinalDirection.north

theorem tsum_norm_b1A2EastSecondDifferenceCombination_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' z, ‖b1A2EastSecondDifferenceCombination μ z‖) ≤ 64 / μ :=
  tsum_norm_twoSecondDifferenceCombination_le hμ (-1) (by norm_num)
    (2, 1) (2, 0) CardinalDirection.east CardinalDirection.east

theorem tsum_norm_b2A2MixedSecondDifferenceCombination_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' z, ‖b2A2MixedSecondDifferenceCombination μ z‖) ≤ 64 / μ :=
  tsum_norm_twoSecondDifferenceCombination_le hμ (-1) (by norm_num)
    (1, 2) (1, 1) CardinalDirection.east CardinalDirection.north

/-- Transfer a lattice-coefficient `ℓ¹` estimate back to Fourier indices. -/
private lemma tsum_norm_periodicKernel2_of_smoothLattice_le
    {m : ℝ → ℝ → ℂ} {K : InfiniteVolume.Lattice → ℂ} {B : ℝ}
    (hEq : ∀ z, smoothPeriodicKernel2Lattice m z = K z)
    (hK : (∑' z, ‖K z‖) ≤ B) :
    (∑' n, ‖periodicKernel2 m n‖) ≤ B := by
  rw [← tsum_norm_smoothPeriodicKernel2Lattice]
  calc
    (∑' z, ‖smoothPeriodicKernel2Lattice m z‖) = ∑' z, ‖K z‖ := by
      apply tsum_congr
      intro z
      rw [hEq]
    _ ≤ B := hK

theorem summable_periodicKernel2_periodicB1A1Coefficient {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (periodicB1A1Coefficient μ)) :=
  summable_periodicKernel2_contDiff (contDiff_periodicB1A1Coefficient hμ)
    (periodic_x_periodicB1A1Coefficient μ) (periodic_y_periodicB1A1Coefficient μ)

theorem summable_periodicKernel2_periodicB2A2Coefficient {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (periodicB2A2Coefficient μ)) :=
  summable_periodicKernel2_contDiff (contDiff_periodicB2A2Coefficient hμ)
    (periodic_x_periodicB2A2Coefficient μ) (periodic_y_periodicB2A2Coefficient μ)

/-- Mass-dependent `ℓ¹` bound for the literal `b₁A₁` periodic kernel. -/
theorem tsum_norm_periodicKernel2_periodicB1A1Coefficient_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' n, ‖periodicKernel2 (periodicB1A1Coefficient μ) n‖) ≤ 64 / μ :=
  tsum_norm_periodicKernel2_of_smoothLattice_le
    (smoothPeriodicKernel2Lattice_periodicB1A1Coefficient_eq_combination hμ)
    (tsum_norm_b1A1MixedSecondDifferenceCombination_le hμ)

/-- Mass-dependent `ℓ¹` bound for the literal `b₁A₂` periodic kernel. -/
theorem tsum_norm_periodicKernel2_periodicB1A2_le_sixtyFour_div {μ : ℝ}
    (hμ : 0 < μ) :
    (∑' n, ‖periodicKernel2 (periodicB1A2 μ) n‖) ≤ 64 / μ :=
  tsum_norm_periodicKernel2_of_smoothLattice_le
    (smoothPeriodicKernel2Lattice_periodicB1A2_eq_combination hμ)
    (tsum_norm_b1A2EastSecondDifferenceCombination_le hμ)

/-- Mass-dependent `ℓ¹` bound for the literal `b₂A₂` periodic kernel. -/
theorem tsum_norm_periodicKernel2_periodicB2A2Coefficient_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' n, ‖periodicKernel2 (periodicB2A2Coefficient μ) n‖) ≤ 64 / μ :=
  tsum_norm_periodicKernel2_of_smoothLattice_le
    (smoothPeriodicKernel2Lattice_periodicB2A2Coefficient_eq_combination hμ)
    (tsum_norm_b2A2MixedSecondDifferenceCombination_le hμ)

/-- All-`Lp` convolution bound for the literal `b₁A₁/(μ+Λ)` multiplier.
The constant depends on the mass exactly as the two second differences do. -/
theorem norm_convolutionOperator_periodicB1A1Coefficient_le_sixtyFour_div
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
      (smoothPeriodicKernel2Lattice (periodicB1A1Coefficient μ))‖ ≤ 64 / μ :=
  (norm_convolutionOperator_smoothPeriodicKernel2_contDiff_le D p
    (contDiff_periodicB1A1Coefficient hμ) (periodic_x_periodicB1A1Coefficient μ)
    (periodic_y_periodicB1A1Coefficient μ)).trans
      (tsum_norm_periodicKernel2_periodicB1A1Coefficient_le hμ)

/-- All-`Lp` convolution bound for the literal `b₁A₂/(μ+Λ)` multiplier. -/
theorem norm_convolutionOperator_periodicB1A2_le_sixtyFour_div
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
      (smoothPeriodicKernel2Lattice (periodicB1A2 μ))‖ ≤ 64 / μ :=
  (norm_convolutionOperator_smoothPeriodicKernel2_contDiff_le D p
    (contDiff_periodicB1A2 hμ) (periodic_x_periodicB1A2 μ)
    (periodic_y_periodicB1A2 μ)).trans
      (tsum_norm_periodicKernel2_periodicB1A2_le_sixtyFour_div hμ)

/-- All-`Lp` convolution bound for the literal `b₂A₂/(μ+Λ)` multiplier. -/
theorem norm_convolutionOperator_periodicB2A2Coefficient_le_sixtyFour_div
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
      (smoothPeriodicKernel2Lattice (periodicB2A2Coefficient μ))‖ ≤ 64 / μ :=
  (norm_convolutionOperator_smoothPeriodicKernel2_contDiff_le D p
    (contDiff_periodicB2A2Coefficient hμ) (periodic_x_periodicB2A2Coefficient μ)
    (periodic_y_periodicB2A2Coefficient μ)).trans
      (tsum_norm_periodicKernel2_periodicB2A2Coefficient_le hμ)

/-- Application form of the `b₁A₁` mass-dependent convolution estimate. -/
theorem norm_convolutionOperator_periodicB1A1Coefficient_apply_le_sixtyFour_div
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ p (InfiniteVolume.PhaseAugmented.law D)) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
      (smoothPeriodicKernel2Lattice (periodicB1A1Coefficient μ)) v‖ ≤
        (64 / μ) * ‖v‖ :=
  (InfiniteVolume.PhaseAugmented.convolutionOperator D p
    (smoothPeriodicKernel2Lattice (periodicB1A1Coefficient μ))).le_of_opNorm_le
      (norm_convolutionOperator_periodicB1A1Coefficient_le_sixtyFour_div D p hμ) v

/-- Application form of the `b₁A₂` mass-dependent convolution estimate. -/
theorem norm_convolutionOperator_periodicB1A2_apply_le_sixtyFour_div
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ p (InfiniteVolume.PhaseAugmented.law D)) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
      (smoothPeriodicKernel2Lattice (periodicB1A2 μ)) v‖ ≤ (64 / μ) * ‖v‖ :=
  (InfiniteVolume.PhaseAugmented.convolutionOperator D p
    (smoothPeriodicKernel2Lattice (periodicB1A2 μ))).le_of_opNorm_le
      (norm_convolutionOperator_periodicB1A2_le_sixtyFour_div D p hμ) v

/-- Application form of the `b₂A₂` mass-dependent convolution estimate. -/
theorem norm_convolutionOperator_periodicB2A2Coefficient_apply_le_sixtyFour_div
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ p (InfiniteVolume.PhaseAugmented.law D)) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
      (smoothPeriodicKernel2Lattice (periodicB2A2Coefficient μ)) v‖ ≤
        (64 / μ) * ‖v‖ :=
  (InfiniteVolume.PhaseAugmented.convolutionOperator D p
    (smoothPeriodicKernel2Lattice (periodicB2A2Coefficient μ))).le_of_opNorm_le
      (norm_convolutionOperator_periodicB2A2Coefficient_le_sixtyFour_div D p hμ) v

end
end MassiveMultiplier
end SquareIce
