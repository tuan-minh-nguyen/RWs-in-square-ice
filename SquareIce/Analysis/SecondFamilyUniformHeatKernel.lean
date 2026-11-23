import SquareIce.Analysis.MassiveWalkKernelIdentification
import SquareIce.Analysis.MassiveSecondFamilyB2A1Transference
import SquareIce.Analysis.MassiveMatrixCoefficients

/-!
# Uniform heat-kernel bounds for the second massive multiplier family

The periodic Fourier character is `exp (-2π i n x)`. Consequently
multiplication by `Transverse.unitExp (2πx)` lowers the corresponding Fourier
index by one. This file makes that sign convention explicit and identifies
the kernels of `A₁/(μ+Λ)` and `A₂/(μ+Λ)` with two translated first differences
of the time-integrated walk kernel. The literal second-family symbols have an
additional factor `√μ`, giving the mass-uniform `ℓ¹` and transferred `Lp`
bounds below.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier.SecondFamilyUniformHeatKernel

open Transverse DiscreteMikhlin
open SquareIce.MassiveHeat
open SquareIce.MassiveHeat.ComplexJacobiAnger
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section

set_option maxHeartbeats 800000

/-- The canonical Fourier-to-lattice equivalence, in pair form. -/
@[simp] lemma finTwoArrowEquiv_apply_eq_pair (n : Fin 2 → ℤ) :
    (finTwoArrowEquiv ℤ) n = (n 0, n 1) := rfl

/-- The positive unit character is the `(-1)` negative Fourier phase. -/
lemma unitExp_two_pi_eq_periodicPhase_neg_one (x : ℝ) :
    Transverse.unitExp (2 * Real.pi * x) = periodicPhase (-1) x := by
  unfold Transverse.unitExp periodicPhase
  congr 1
  push_cast
  ring

/-- Multiplication by `exp (2πix)` lowers the first Fourier index by one. -/
lemma periodicKernel2_mul_unitExp_x (m : ℝ → ℝ → ℂ) (n : Fin 2 → ℤ) :
    periodicKernel2 (fun x y => Transverse.unitExp (2 * Real.pi * x) * m x y) n =
      periodicKernel2 m ![n 0 - 1, n 1] := by
  rw [periodicKernel2_eq_iterated, periodicKernel2_eq_iterated]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [unitExp_two_pi_eq_periodicPhase_neg_one]
  rw [← ComplexJacobiAnger.periodicPhase_mul_periodicPhase_neg (n 0) 1 x]
  ring

/-- Multiplication by `exp (2πiy)` lowers the second Fourier index by one. -/
lemma periodicKernel2_mul_unitExp_y (m : ℝ → ℝ → ℂ) (n : Fin 2 → ℤ) :
    periodicKernel2 (fun x y => Transverse.unitExp (2 * Real.pi * y) * m x y) n =
      periodicKernel2 m ![n 0, n 1 - 1] := by
  rw [periodicKernel2_eq_iterated, periodicKernel2_eq_iterated]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [unitExp_two_pi_eq_periodicPhase_neg_one]
  rw [← ComplexJacobiAnger.periodicPhase_mul_periodicPhase_neg (n 1) 1 y]
  ring

/-- Additivity of the two-dimensional period integral for continuous symbols. -/
lemma periodicKernel2_add_of_continuous {m q : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (hq : Continuous (Function.uncurry q))
    (n : Fin 2 → ℤ) :
    periodicKernel2 (fun x y => m x y + q x y) n =
      periodicKernel2 m n + periodicKernel2 q n := by
  let F : ℝ → ℝ → ℂ := fun x y =>
    periodicPhase (n 0) x * (periodicPhase (n 1) y * m x y)
  let G : ℝ → ℝ → ℂ := fun x y =>
    periodicPhase (n 0) x * (periodicPhase (n 1) y * q x y)
  have hF : Continuous (Function.uncurry F) := by
    exact ((continuous_periodicPhase (n 0)).comp continuous_fst).mul
      (((continuous_periodicPhase (n 1)).comp continuous_snd).mul hm)
  have hG : Continuous (Function.uncurry G) := by
    exact ((continuous_periodicPhase (n 0)).comp continuous_fst).mul
      (((continuous_periodicPhase (n 1)).comp continuous_snd).mul hq)
  have hFin (x : ℝ) : IntervalIntegrable (F x) volume 0 1 :=
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hGin (x : ℝ) : IntervalIntegrable (G x) volume 0 1 :=
    (hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hFout : IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..1, F x y) volume 0 1 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hF 0 1).intervalIntegrable _ _
  have hGout : IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..1, G x y) volume 0 1 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hG 0 1).intervalIntegrable _ _
  rw [periodicKernel2_eq_iterated, periodicKernel2_eq_iterated,
    periodicKernel2_eq_iterated]
  calc
    _ = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F x y + G x y := by
      apply intervalIntegral.integral_congr
      intro x _
      apply intervalIntegral.integral_congr
      intro y _
      dsimp [F, G]
      ring
    _ = ∫ x in (0 : ℝ)..1,
        ((∫ y in (0 : ℝ)..1, F x y) + ∫ y in (0 : ℝ)..1, G x y) := by
      apply intervalIntegral.integral_congr
      intro x _
      exact intervalIntegral.integral_add (hFin x) (hGin x)
    _ = (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F x y) +
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, G x y :=
      intervalIntegral.integral_add hFout hGout
    _ = _ := rfl

/-- Negation commutes with the Fourier coefficient integral. -/
lemma periodicKernel2_neg (m : ℝ → ℝ → ℂ) (n : Fin 2 → ℤ) :
    periodicKernel2 (fun x y => -m x y) n = -periodicKernel2 m n := by
  simpa using (periodicKernel2_const_mul (-1 : ℂ) m n)

/-- Pointwise negation in `uncurry` form. -/
lemma continuous_uncurry_neg {q : ℝ → ℝ → ℂ}
    (hq : Continuous (Function.uncurry q)) :
    Continuous (Function.uncurry (fun x y => -q x y)) := by
  have h : Continuous (fun p : ℝ × ℝ => (-Function.uncurry q) p) := hq.neg
  simpa only [Pi.neg_apply, Function.uncurry_def] using h

/-- Pointwise addition in `uncurry` form. -/
lemma continuous_uncurry_add {m q : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (hq : Continuous (Function.uncurry q)) :
    Continuous (Function.uncurry (fun x y => m x y + q x y)) := by
  have h : Continuous (fun p : ℝ × ℝ =>
      (Function.uncurry m + Function.uncurry q) p) := hm.add hq
  simpa only [Pi.add_apply, Function.uncurry_def] using h

/-- Pointwise subtraction in `uncurry` form. -/
lemma continuous_uncurry_sub {m q : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (hq : Continuous (Function.uncurry q)) :
    Continuous (Function.uncurry (fun x y => m x y - q x y)) := by
  have h : Continuous (fun p : ℝ × ℝ =>
      (Function.uncurry m - Function.uncurry q) p) := hm.sub hq
  simpa only [Pi.sub_apply, Function.uncurry_def] using h

/-- Subtraction of continuous symbols at the level of Fourier coefficients. -/
lemma periodicKernel2_sub_of_continuous {m q : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (hq : Continuous (Function.uncurry q))
    (n : Fin 2 → ℤ) :
    periodicKernel2 (fun x y => m x y - q x y) n =
      periodicKernel2 m n - periodicKernel2 q n := by
  rw [show (fun x y => m x y - q x y) = (fun x y => m x y + (-q x y)) by
    funext x y
    ring]
  have hqneg : Continuous (Function.uncurry (fun x y => -q x y)) :=
    continuous_uncurry_neg hq
  rw [periodicKernel2_add_of_continuous hm hqneg, periodicKernel2_neg]
  ring

/-- Continuity of multiplication by the positive character in the first coordinate. -/
lemma continuous_mul_unitExp_x {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) :
    Continuous (Function.uncurry
      (fun x y => Transverse.unitExp (2 * Real.pi * x) * m x y)) := by
  have hx : Continuous (fun p : ℝ × ℝ => Transverse.unitExp (2 * Real.pi * p.1)) :=
    (contDiff_unitExp.comp (by fun_prop)).continuous
  exact hx.mul hm

/-- Continuity of multiplication by the positive character in the second coordinate. -/
lemma continuous_mul_unitExp_y {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) :
    Continuous (Function.uncurry
      (fun x y => Transverse.unitExp (2 * Real.pi * y) * m x y)) := by
  have hy : Continuous (fun p : ℝ × ℝ => Transverse.unitExp (2 * Real.pi * p.2)) :=
    (contDiff_unitExp.comp (by fun_prop)).continuous
  exact hy.mul hm

/-- Exact four-coefficient formula for multiplication by `A₁`. -/
lemma periodicKernel2_A1_mul_of_continuous {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (n : Fin 2 → ℤ) :
    periodicKernel2 (fun x y =>
      Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y) * m x y) n =
      periodicKernel2 m ![n 0 - 1, n 1 - 1] +
        periodicKernel2 m ![n 0, n 1 - 1] -
        periodicKernel2 m ![n 0 - 1, n 1] - periodicKernel2 m n := by
  let U : ℝ → ℂ := fun x => Transverse.unitExp (2 * Real.pi * x)
  let V : ℝ → ℂ := fun y => Transverse.unitExp (2 * Real.pi * y)
  have hV : Continuous (Function.uncurry (fun x y => V y * m x y)) :=
    continuous_mul_unitExp_y hm
  have hUV : Continuous (Function.uncurry (fun x y => U x * (V y * m x y))) :=
    continuous_mul_unitExp_x hV
  have hU : Continuous (Function.uncurry (fun x y => U x * m x y)) :=
    continuous_mul_unitExp_x hm
  have hadd : Continuous (Function.uncurry
      (fun x y => U x * (V y * m x y) + V y * m x y)) :=
    continuous_uncurry_add hUV hV
  have hleft : Continuous (Function.uncurry
      (fun x y => U x * (V y * m x y) + V y * m x y - U x * m x y)) :=
    continuous_uncurry_sub hadd hU
  rw [show (fun x y => Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y) * m x y) =
      (fun x y => (U x * (V y * m x y) + V y * m x y) - U x * m x y - m x y) by
    funext x y
    dsimp [U, V, Transverse.A1]
    ring]
  rw [periodicKernel2_sub_of_continuous hleft hm,
    periodicKernel2_sub_of_continuous hadd hU,
    periodicKernel2_add_of_continuous hUV hV]
  rw [periodicKernel2_mul_unitExp_x, periodicKernel2_mul_unitExp_y,
    periodicKernel2_mul_unitExp_x, periodicKernel2_mul_unitExp_y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-- Exact four-coefficient formula for multiplication by `A₂`. -/
lemma periodicKernel2_A2_mul_of_continuous {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (n : Fin 2 → ℤ) :
    periodicKernel2 (fun x y =>
      Transverse.A2 (2 * Real.pi * x) (2 * Real.pi * y) * m x y) n =
      -periodicKernel2 m ![n 0 - 1, n 1 - 1] -
        periodicKernel2 m ![n 0 - 1, n 1] +
        periodicKernel2 m ![n 0, n 1 - 1] + periodicKernel2 m n := by
  let U : ℝ → ℂ := fun x => Transverse.unitExp (2 * Real.pi * x)
  let V : ℝ → ℂ := fun y => Transverse.unitExp (2 * Real.pi * y)
  have hV : Continuous (Function.uncurry (fun x y => V y * m x y)) :=
    continuous_mul_unitExp_y hm
  have hUV : Continuous (Function.uncurry (fun x y => U x * (V y * m x y))) :=
    continuous_mul_unitExp_x hV
  have hU : Continuous (Function.uncurry (fun x y => U x * m x y)) :=
    continuous_mul_unitExp_x hm
  have hnegUV : Continuous (Function.uncurry (fun x y => -(U x * (V y * m x y)))) :=
    continuous_uncurry_neg hUV
  have hsub : Continuous (Function.uncurry
      (fun x y => -(U x * (V y * m x y)) - U x * m x y)) :=
    continuous_uncurry_sub hnegUV hU
  have hadd : Continuous (Function.uncurry
      (fun x y => (-(U x * (V y * m x y)) - U x * m x y) + V y * m x y)) :=
    continuous_uncurry_add hsub hV
  rw [show (fun x y => Transverse.A2 (2 * Real.pi * x) (2 * Real.pi * y) * m x y) =
      (fun x y => (-(U x * (V y * m x y)) - U x * m x y) + V y * m x y + m x y) by
    funext x y
    dsimp [U, V, Transverse.A2]
    ring]
  rw [periodicKernel2_add_of_continuous hadd hm,
    periodicKernel2_add_of_continuous hsub hV,
    periodicKernel2_sub_of_continuous hnegUV hU,
    periodicKernel2_neg]
  rw [periodicKernel2_mul_unitExp_x, periodicKernel2_mul_unitExp_y,
    periodicKernel2_mul_unitExp_x, periodicKernel2_mul_unitExp_y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-- The explicit walk denominator is exactly `μ+Λ` in period-one coordinates. -/
lemma massiveWalkPeriodicDenominator_eq_massiveDenominator (μ x y : ℝ) :
    massiveWalkPeriodicDenominator μ x y =
      massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) := by
  unfold massiveWalkPeriodicDenominator massiveDenominator massiveLambda
  ring

/-- `A₁/(μ+Λ)` is `A₁` times the walk resolvent symbol. -/
lemma periodicA1OverDen_eq_A1_mul_massiveWalk (μ x y : ℝ) :
    periodicA1OverDen μ x y =
      Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y) *
        massiveWalkPeriodicSymbol μ x y := by
  unfold periodicA1OverDen massiveWalkPeriodicSymbol
  rw [massiveWalkPeriodicDenominator_eq_massiveDenominator, div_eq_mul_inv]

/-- `A₂/(μ+Λ)` is `A₂` times the walk resolvent symbol. -/
lemma periodicA2OverDen_eq_A2_mul_massiveWalk (μ x y : ℝ) :
    periodicA2OverDen μ x y =
      Transverse.A2 (2 * Real.pi * x) (2 * Real.pi * y) *
        massiveWalkPeriodicSymbol μ x y := by
  unfold periodicA2OverDen massiveWalkPeriodicSymbol
  rw [massiveWalkPeriodicDenominator_eq_massiveDenominator, div_eq_mul_inv]

/-- The unscaled `A₁` kernel is two negatively signed, translated north
first differences of the real massive walk kernel. -/
theorem periodicKernel2_periodicA1OverDen_eq_firstDifferences
    {μ : ℝ} (hμ : 0 < μ) (n : Fin 2 → ℤ) :
    periodicKernel2 (periodicA1OverDen μ) n =
      -((difference (directionVector CardinalDirection.north) (massiveWalkKernel μ)
          ((n 0 - 1, n 1 - 1) : ℤ × ℤ) : ℂ) +
        (difference (directionVector CardinalDirection.north) (massiveWalkKernel μ)
          ((n 0, n 1 - 1) : ℤ × ℤ) : ℂ)) := by
  rw [show periodicA1OverDen μ = (fun x y =>
      Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y) *
        massiveWalkPeriodicSymbol μ x y) by
    funext x y
    exact periodicA1OverDen_eq_A1_mul_massiveWalk μ x y]
  rw [periodicKernel2_A1_mul_of_continuous
    (contDiff_massiveWalkPeriodicSymbol hμ).continuous]
  rw [periodicKernel2_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ,
    periodicKernel2_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ,
    periodicKernel2_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ,
    periodicKernel2_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ]
  simp only [finTwoArrowEquiv_apply_eq_pair, difference, directionVector,
    Prod.mk_add_mk, zero_add, add_zero, sub_eq_add_neg, add_comm]
  push_cast
  ring

/-- The unscaled `A₂` kernel is two translated east first differences of the
real massive walk kernel. -/
theorem periodicKernel2_periodicA2OverDen_eq_firstDifferences
    {μ : ℝ} (hμ : 0 < μ) (n : Fin 2 → ℤ) :
    periodicKernel2 (periodicA2OverDen μ) n =
      (difference (directionVector CardinalDirection.east) (massiveWalkKernel μ)
          ((n 0 - 1, n 1 - 1) : ℤ × ℤ) : ℂ) +
        (difference (directionVector CardinalDirection.east) (massiveWalkKernel μ)
          ((n 0 - 1, n 1) : ℤ × ℤ) : ℂ) := by
  rw [show periodicA2OverDen μ = (fun x y =>
      Transverse.A2 (2 * Real.pi * x) (2 * Real.pi * y) *
        massiveWalkPeriodicSymbol μ x y) by
    funext x y
    exact periodicA2OverDen_eq_A2_mul_massiveWalk μ x y]
  rw [periodicKernel2_A2_mul_of_continuous
    (contDiff_massiveWalkPeriodicSymbol hμ).continuous]
  rw [periodicKernel2_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ,
    periodicKernel2_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ,
    periodicKernel2_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ,
    periodicKernel2_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ]
  simp only [finTwoArrowEquiv_apply_eq_pair, difference, directionVector,
    Prod.mk_add_mk, zero_add, add_zero, sub_eq_add_neg, add_comm]
  push_cast
  ring

/-- The literal `√μ A₁/(μ+Λ)` kernel, with its exact heat-difference formula. -/
theorem periodicKernel2_periodicSecondSymbol1_eq_firstDifferences
    {μ : ℝ} (hμ : 0 < μ) (n : Fin 2 → ℤ) :
    periodicKernel2 (periodicSecondSymbol1 μ) n =
      (Real.sqrt μ : ℂ) *
        -((difference (directionVector CardinalDirection.north) (massiveWalkKernel μ)
            ((n 0 - 1, n 1 - 1) : ℤ × ℤ) : ℂ) +
          (difference (directionVector CardinalDirection.north) (massiveWalkKernel μ)
            ((n 0, n 1 - 1) : ℤ × ℤ) : ℂ)) := by
  rw [periodicKernel2_periodicSecondSymbol1_eq_sqrt_mul,
    periodicKernel2_periodicA1OverDen_eq_firstDifferences hμ]

/-- The literal `√μ A₂/(μ+Λ)` kernel, with its exact heat-difference formula. -/
theorem periodicKernel2_periodicSecondSymbol2_eq_firstDifferences
    {μ : ℝ} (hμ : 0 < μ) (n : Fin 2 → ℤ) :
    periodicKernel2 (periodicSecondSymbol2 μ) n =
      (Real.sqrt μ : ℂ) *
        ((difference (directionVector CardinalDirection.east) (massiveWalkKernel μ)
            ((n 0 - 1, n 1 - 1) : ℤ × ℤ) : ℂ) +
          (difference (directionVector CardinalDirection.east) (massiveWalkKernel μ)
            ((n 0 - 1, n 1) : ℤ × ℤ) : ℂ)) := by
  rw [periodicKernel2_periodicSecondSymbol2_eq_sqrt_mul,
    periodicKernel2_periodicA2OverDen_eq_firstDifferences hμ]

/-- Lattice-indexed form of the `A₁` heat-difference identity. -/
theorem smoothPeriodicKernel2Lattice_periodicA1OverDen_eq_firstDifferences
    {μ : ℝ} (hμ : 0 < μ) (z : ℤ × ℤ) :
    smoothPeriodicKernel2Lattice (periodicA1OverDen μ) z =
      -(translatedCoefficient (1, 1)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.north) z +
        translatedCoefficient (0, 1)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.north) z) := by
  unfold smoothPeriodicKernel2Lattice
  rw [periodicKernel2_periodicA1OverDen_eq_firstDifferences hμ]
  simp [translatedCoefficient, complexMassiveWalkKernelFirstDifference,
    finTwoArrowEquiv_symm_apply, Prod.sub_def]

/-- Lattice-indexed form of the `A₂` heat-difference identity. -/
theorem smoothPeriodicKernel2Lattice_periodicA2OverDen_eq_firstDifferences
    {μ : ℝ} (hμ : 0 < μ) (z : ℤ × ℤ) :
    smoothPeriodicKernel2Lattice (periodicA2OverDen μ) z =
      translatedCoefficient (1, 1)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.east) z +
        translatedCoefficient (1, 0)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.east) z := by
  unfold smoothPeriodicKernel2Lattice
  rw [periodicKernel2_periodicA2OverDen_eq_firstDifferences hμ]
  simp [translatedCoefficient, complexMassiveWalkKernelFirstDifference,
    finTwoArrowEquiv_symm_apply, Prod.sub_def]

/-- Translation invariance and the triangle inequality for a sum of two
translated complex coefficient kernels. -/
lemma tsum_norm_two_translatedCoefficient_le {K : ℤ × ℤ → ℂ} {B : ℝ}
    (hK : Summable K) (hB : (∑' z, ‖K z‖) ≤ B) (t u : ℤ × ℤ) :
    (∑' z, ‖translatedCoefficient t K z + translatedCoefficient u K z‖) ≤
      2 * B := by
  have ht : Summable (translatedCoefficient t K) := summable_translatedCoefficient hK t
  have hu : Summable (translatedCoefficient u K) := summable_translatedCoefficient hK u
  have hleft : Summable (fun z => translatedCoefficient t K z + translatedCoefficient u K z) :=
    ht.add hu
  have hmajor : Summable (fun z =>
      ‖translatedCoefficient t K z‖ + ‖translatedCoefficient u K z‖) := ht.norm.add hu.norm
  calc
    (∑' z, ‖translatedCoefficient t K z + translatedCoefficient u K z‖)
        ≤ ∑' z, (‖translatedCoefficient t K z‖ + ‖translatedCoefficient u K z‖) := by
      apply Summable.tsum_le_tsum
      · intro z
        exact norm_add_le _ _
      · exact hleft.norm
      · exact hmajor
    _ = (∑' z, ‖translatedCoefficient t K z‖) + ∑' z, ‖translatedCoefficient u K z‖ :=
      ht.norm.tsum_add hu.norm
    _ = 2 * ∑' z, ‖K z‖ := by
      rw [tsum_norm_translatedCoefficient, tsum_norm_translatedCoefficient]
      ring
    _ ≤ 2 * B := mul_le_mul_of_nonneg_left hB (by norm_num)

/-- The same two-translation bound when the sum has an overall negative sign. -/
lemma tsum_norm_neg_two_translatedCoefficient_le {K : ℤ × ℤ → ℂ} {B : ℝ}
    (hK : Summable K) (hB : (∑' z, ‖K z‖) ≤ B) (t u : ℤ × ℤ) :
    (∑' z, ‖-(translatedCoefficient t K z + translatedCoefficient u K z)‖) ≤
      2 * B := by
  calc
    (∑' z, ‖-(translatedCoefficient t K z + translatedCoefficient u K z)‖) =
        ∑' z, ‖translatedCoefficient t K z + translatedCoefficient u K z‖ := by
      apply tsum_congr
      intro z
      exact norm_neg _
    _ ≤ 2 * B := tsum_norm_two_translatedCoefficient_le hK hB t u

/-- The complex first-difference kernel has the real heat estimate in norm form. -/
lemma tsum_norm_complexFirstDifference_le {μ : ℝ} (hμ : 0 < μ)
    (a : CardinalDirection) :
    (∑' z, ‖complexMassiveWalkKernelFirstDifference μ a z‖) ≤
      4 * Real.sqrt (Real.pi / μ) := by
  calc
    (∑' z, ‖complexMassiveWalkKernelFirstDifference μ a z‖) =
        ∑' z, |difference (directionVector a) (massiveWalkKernel μ) z| := by
      apply tsum_congr
      intro z
      exact RCLike.norm_ofReal _
    _ ≤ 4 * Real.sqrt (Real.pi / μ) := tsum_abs_massiveWalkKernel_firstDifference_le hμ a

/-- Uniform `μ^(-1/2)` normalization for the unscaled `A₁` kernel. -/
theorem tsum_norm_periodicKernel2_periodicA1OverDen_le
    {μ : ℝ} (hμ : 0 < μ) :
    (∑' n, ‖periodicKernel2 (periodicA1OverDen μ) n‖) ≤
      8 * Real.sqrt (Real.pi / μ) := by
  calc
    (∑' n, ‖periodicKernel2 (periodicA1OverDen μ) n‖) =
        ∑' z, ‖smoothPeriodicKernel2Lattice (periodicA1OverDen μ) z‖ :=
      (tsum_norm_smoothPeriodicKernel2Lattice _).symm
    _ = ∑' z, ‖-(translatedCoefficient (1, 1)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.north) z +
        translatedCoefficient (0, 1)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.north) z)‖ := by
      apply tsum_congr
      intro z
      rw [smoothPeriodicKernel2Lattice_periodicA1OverDen_eq_firstDifferences hμ]
    _ ≤ 2 * (4 * Real.sqrt (Real.pi / μ)) :=
      tsum_norm_neg_two_translatedCoefficient_le
        (summable_complexMassiveWalkKernelFirstDifference hμ CardinalDirection.north)
        (tsum_norm_complexFirstDifference_le hμ CardinalDirection.north) (1, 1) (0, 1)
    _ = 8 * Real.sqrt (Real.pi / μ) := by ring

/-- Uniform `μ^(-1/2)` normalization for the unscaled `A₂` kernel. -/
theorem tsum_norm_periodicKernel2_periodicA2OverDen_le
    {μ : ℝ} (hμ : 0 < μ) :
    (∑' n, ‖periodicKernel2 (periodicA2OverDen μ) n‖) ≤
      8 * Real.sqrt (Real.pi / μ) := by
  calc
    (∑' n, ‖periodicKernel2 (periodicA2OverDen μ) n‖) =
        ∑' z, ‖smoothPeriodicKernel2Lattice (periodicA2OverDen μ) z‖ :=
      (tsum_norm_smoothPeriodicKernel2Lattice _).symm
    _ = ∑' z, ‖translatedCoefficient (1, 1)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.east) z +
        translatedCoefficient (1, 0)
          (complexMassiveWalkKernelFirstDifference μ CardinalDirection.east) z‖ := by
      apply tsum_congr
      intro z
      rw [smoothPeriodicKernel2Lattice_periodicA2OverDen_eq_firstDifferences hμ]
    _ ≤ 2 * (4 * Real.sqrt (Real.pi / μ)) :=
      tsum_norm_two_translatedCoefficient_le
        (summable_complexMassiveWalkKernelFirstDifference hμ CardinalDirection.east)
        (tsum_norm_complexFirstDifference_le hμ CardinalDirection.east) (1, 1) (1, 0)
    _ = 8 * Real.sqrt (Real.pi / μ) := by ring

/-- Exact cancellation of the mass prefactors in the second-family estimate. -/
lemma sqrt_mul_eight_sqrt_pi_div {μ : ℝ} (hμ : 0 < μ) :
    Real.sqrt μ * (8 * Real.sqrt (Real.pi / μ)) = 8 * Real.sqrt Real.pi := by
  rw [Real.sqrt_div Real.pi_nonneg]
  have hsqrt : Real.sqrt μ ≠ 0 := Real.sqrt_ne_zero'.2 hμ
  field_simp

/-- **Mass-uniform `ℓ¹` bound for literal `periodicSecondSymbol1`.** -/
theorem tsum_norm_periodicKernel2_periodicSecondSymbol1_le
    {μ : ℝ} (hμ : 0 < μ) :
    (∑' n, ‖periodicKernel2 (periodicSecondSymbol1 μ) n‖) ≤
      8 * Real.sqrt Real.pi := by
  rw [tsum_norm_periodicKernel2_periodicSecondSymbol1]
  calc
    Real.sqrt μ * (∑' n, ‖periodicKernel2 (periodicA1OverDen μ) n‖)
        ≤ Real.sqrt μ * (8 * Real.sqrt (Real.pi / μ)) :=
      mul_le_mul_of_nonneg_left (tsum_norm_periodicKernel2_periodicA1OverDen_le hμ)
        (Real.sqrt_nonneg _)
    _ = 8 * Real.sqrt Real.pi := sqrt_mul_eight_sqrt_pi_div hμ

/-- **Mass-uniform `ℓ¹` bound for literal `periodicSecondSymbol2`.** -/
theorem tsum_norm_periodicKernel2_periodicSecondSymbol2_le
    {μ : ℝ} (hμ : 0 < μ) :
    (∑' n, ‖periodicKernel2 (periodicSecondSymbol2 μ) n‖) ≤
      8 * Real.sqrt Real.pi := by
  rw [tsum_norm_periodicKernel2_periodicSecondSymbol2]
  calc
    Real.sqrt μ * (∑' n, ‖periodicKernel2 (periodicA2OverDen μ) n‖)
        ≤ Real.sqrt μ * (8 * Real.sqrt (Real.pi / μ)) :=
      mul_le_mul_of_nonneg_left (tsum_norm_periodicKernel2_periodicA2OverDen_le hμ)
        (Real.sqrt_nonneg _)
    _ = 8 * Real.sqrt Real.pi := sqrt_mul_eight_sqrt_pi_div hμ

/-- All-`Lp` transference with the explicit mass-uniform constant for the
literal first second-family multiplier, on the actual phase-augmented model. -/
theorem norm_convolutionOperator_periodicSecondSymbol1_le_eight_sqrt_pi
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
        (MassiveHeat.smoothPeriodicKernel2Lattice (periodicSecondSymbol1 μ))‖ ≤
      8 * Real.sqrt Real.pi :=
  (norm_convolutionOperator_periodicSecondSymbol1_le D p hμ).trans
    (tsum_norm_periodicKernel2_periodicSecondSymbol1_le hμ)

/-- All-`Lp` transference with the explicit mass-uniform constant for the
literal second second-family multiplier, on the actual phase-augmented model. -/
theorem norm_convolutionOperator_periodicSecondSymbol2_le_eight_sqrt_pi
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
        (MassiveHeat.smoothPeriodicKernel2Lattice (periodicSecondSymbol2 μ))‖ ≤
      8 * Real.sqrt Real.pi :=
  (norm_convolutionOperator_periodicSecondSymbol2_le D p hμ).trans
    (tsum_norm_periodicKernel2_periodicSecondSymbol2_le hμ)

end
end SquareIce.MassiveMultiplier.SecondFamilyUniformHeatKernel
