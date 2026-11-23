import Mathlib

/-!
# Deterministic finite-cell regularization

This module isolates the algebraic part of `celreg`.  A kernel averages on a
finite additive group, so translation is exact and there are no boundary
terms.  A *good fiber* consists of a point whose stream is constant at every
point sampled with nonzero kernel weight.  On that event the regularization
residual is exactly zero.  The protective-circuit probability and the
analytic difference estimates used to show that event is likely remain model
inputs; neither is asserted here.
-/

open scoped BigOperators
open Finset

namespace SquareIce
namespace CellRegularization

noncomputable section

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Finite convolution, with the same `x - z` convention on every translate. -/
def kernelAverage (η ψ : G → ℝ) (x : G) : ℝ :=
  ∑ z : G, η z * ψ (x - z)

/-- The event on which a stream is constant on the entire averaging fiber.
Only nonzero kernel weights matter. -/
def GoodFiber (η ψ : G → ℝ) (x : G) : Prop :=
  ∀ z : G, η z ≠ 0 → ψ (x - z) = ψ x

@[simp] lemma kernelAverage_zero (η : G → ℝ) (x : G) :
    kernelAverage η (fun _ => 0) x = 0 := by
  simp [kernelAverage]

lemma kernelAverage_add (η ψ φ : G → ℝ) (x : G) :
    kernelAverage η (fun y => ψ y + φ y) x =
      kernelAverage η ψ x + kernelAverage η φ x := by
  simp only [kernelAverage, mul_add, Finset.sum_add_distrib]

lemma kernelAverage_sub (η ψ φ : G → ℝ) (x : G) :
    kernelAverage η (fun y => ψ y - φ y) x =
      kernelAverage η ψ x - kernelAverage η φ x := by
  simp only [kernelAverage, mul_sub, Finset.sum_sub_distrib]

lemma kernelAverage_smul (η ψ : G → ℝ) (c : ℝ) (x : G) :
    kernelAverage η (fun y => c * ψ y) x = c * kernelAverage η ψ x := by
  unfold kernelAverage
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  ring

@[simp] lemma kernelAverage_const (η : G → ℝ) (hη : ∑ z : G, η z = 1)
    (c : ℝ) (x : G) : kernelAverage η (fun _ => c) x = c := by
  unfold kernelAverage
  rw [← Finset.sum_mul, hη, one_mul]

/-- Constancy on the averaging fiber, not a probabilistic independence
assumption, is exactly what makes the regularization residual vanish. -/
lemma kernelAverage_eq_self_of_goodFiber {η ψ : G → ℝ} {x : G}
    (hη : ∑ z : G, η z = 1) (hx : GoodFiber η ψ x) :
    kernelAverage η ψ x = ψ x := by
  unfold kernelAverage
  calc
    (∑ z : G, η z * ψ (x - z)) = ∑ z : G, η z * ψ x := by
      apply Finset.sum_congr rfl
      intro z hz
      by_cases hzero : η z = 0
      · simp [hzero]
      · rw [hx z hzero]
    _ = ψ x := by rw [← Finset.sum_mul, hη, one_mul]

lemma regularizationResidual_eq_zero_of_goodFiber {η ψ : G → ℝ} {x : G}
    (hη : ∑ z : G, η z = 1) (hx : GoodFiber η ψ x) :
    ψ x - kernelAverage η ψ x = 0 := by
  rw [kernelAverage_eq_self_of_goodFiber hη hx, sub_self]

/-- Kernel averaging preserves the global sum, with no boundary error. -/
lemma sum_kernelAverage (η ψ : G → ℝ) (hη : ∑ z : G, η z = 1) :
    (∑ x : G, kernelAverage η ψ x) = ∑ x : G, ψ x := by
  unfold kernelAverage
  rw [Finset.sum_comm]
  calc
    (∑ x : G, ∑ z : G, η x * ψ (z - x)) =
        ∑ x : G, η x * ∑ z : G, ψ (z - x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mul_sum]
    _ = ∑ x : G, η x * ∑ y : G, ψ y := by
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
    _ = ∑ y : G, ψ y := by rw [← Finset.sum_mul, hη, one_mul]

lemma sum_regularizationResidual (η ψ : G → ℝ) (hη : ∑ z : G, η z = 1) :
    (∑ x : G, (ψ x - kernelAverage η ψ x)) = 0 := by
  rw [Finset.sum_sub_distrib, sum_kernelAverage η ψ hη, sub_self]

/-- Translation of a stream. -/
def translate (a : G) (ψ : G → ℝ) : G → ℝ := fun x => ψ (x + a)

/-- Translation commutes exactly with kernel averaging. -/
lemma kernelAverage_translate (η ψ : G → ℝ) (a x : G) :
    kernelAverage η (translate a ψ) x = translate a (kernelAverage η ψ) x := by
  unfold kernelAverage translate
  apply Finset.sum_congr rfl
  intro z hz
  congr 2
  abel

/-- An additive symmetry of both the kernel and stream descends to their
average.  This is the stationarity/equivariance interface needed for square
symmetries; no particular square-ice law is assumed. -/
lemma kernelAverage_equiv (η ψ : G → ℝ) (e : G ≃+ G)
    (hη : ∀ z, η (e z) = η z) (hψ : ∀ y, ψ (e y) = ψ y) (x : G) :
    kernelAverage η ψ (e x) = kernelAverage η ψ x := by
  unfold kernelAverage
  calc
    (∑ z : G, η z * ψ (e x - z)) =
        ∑ z : G, η (e z) * ψ (e (x - z)) := by
      symm
      apply Fintype.sum_equiv e.toEquiv
      intro z
      simp only [map_sub]
      rfl
    _ = ∑ z : G, η z * ψ (x - z) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [hη, hψ]

/-- Normalization of a finite sampling weight. -/
def normalizeKernel (w : G → ℝ) : G → ℝ :=
  fun z => (∑ y : G, w y)⁻¹ * w z

lemma normalizeKernel_nonneg {w : G → ℝ} (hw : ∀ z, 0 ≤ w z) (z : G) :
    0 ≤ normalizeKernel w z := by
  exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg (fun _ _ => hw _))) (hw z)

lemma sum_normalizeKernel {w : G → ℝ} (hw : (∑ z : G, w z) ≠ 0) :
    ∑ z : G, normalizeKernel w z = 1 := by
  unfold normalizeKernel
  rw [← Finset.mul_sum, inv_mul_cancel₀ hw]

lemma normalizeKernel_eq_zero {w : G → ℝ} {z : G} (hz : w z = 0) :
    normalizeKernel w z = 0 := by
  simp [normalizeKernel, hz]

lemma normalizeKernel_equiv (w : G → ℝ) (e : G ≃+ G)
    (hw : ∀ z, w (e z) = w z) (z : G) :
    normalizeKernel w (e z) = normalizeKernel w z := by
  simp only [normalizeKernel, hw]

/-- A mass-one nonnegative kernel contracts every uniform amplitude bound. -/
lemma abs_kernelAverage_le {η ψ : G → ℝ} {C : ℝ}
    (hη0 : ∀ z, 0 ≤ η z) (hη : ∑ z : G, η z = 1)
    (hψ : ∀ y, |ψ y| ≤ C) (x : G) :
    |kernelAverage η ψ x| ≤ C := by
  calc
    |kernelAverage η ψ x| ≤ ∑ z : G, |η z * ψ (x - z)| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z : G, η z * |ψ (x - z)| := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [abs_mul, abs_of_nonneg (hη0 z)]
    _ ≤ ∑ z : G, η z * C := by
      apply Finset.sum_le_sum
      intro z hz
      exact mul_le_mul_of_nonneg_left (hψ _) (hη0 z)
    _ = C := by rw [← Finset.sum_mul, hη, one_mul]

/-- Away from a good fiber, the regularization residual still has the
elementary two-amplitude bound. -/
lemma abs_regularizationResidual_le {η ψ : G → ℝ} {C : ℝ}
    (hη0 : ∀ z, 0 ≤ η z) (hη : ∑ z : G, η z = 1)
    (hψ : ∀ y, |ψ y| ≤ C) (x : G) :
    |ψ x - kernelAverage η ψ x| ≤ 2 * C := by
  calc
    |ψ x - kernelAverage η ψ x| ≤ |ψ x| + |kernelAverage η ψ x| := abs_sub _ _
    _ ≤ C + C := add_le_add (hψ x) (abs_kernelAverage_le hη0 hη hψ x)
    _ = 2 * C := by ring

/-- If every band has a good fiber, the whole telescoping/finite-band residual
vanishes term by term. -/
lemma sum_regularizationResidual_eq_zero {ι : Type*}
    (s : Finset ι) (η ψ : ι → G → ℝ)
    (hη : ∀ j ∈ s, ∑ z : G, η j z = 1)
    (hgood : ∀ j ∈ s, GoodFiber (η j) (ψ j) x) :
    (∑ j ∈ s, (ψ j x - kernelAverage (η j) (ψ j) x)) = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  exact regularizationResidual_eq_zero_of_goodFiber (hη j hj) (hgood j hj)

/-- Regularization and band summation commute in either order. -/
lemma sum_kernelAverage_comm {ι : Type*} (s : Finset ι) (η ψ : ι → G → ℝ) (x : G) :
    (∑ j ∈ s, kernelAverage (η j) (ψ j) x) =
      ∑ z : G, ∑ j ∈ s, η j z * ψ j (x - z) := by
  unfold kernelAverage
  rw [Finset.sum_comm]

/-- The pointwise band residual is bounded by the sum of the individual
amplitude bounds.  The sharp probability-weighted improvement is deliberately
left to the circuit/failure-tail hypothesis. -/
lemma abs_sum_regularizationResidual_le {ι : Type*}
    (s : Finset ι) (η ψ : ι → G → ℝ) (C : ι → ℝ)
    (hη0 : ∀ j ∈ s, ∀ z, 0 ≤ η j z)
    (hη : ∀ j ∈ s, ∑ z : G, η j z = 1)
    (hψ : ∀ j ∈ s, ∀ y, |ψ j y| ≤ C j) (x : G) :
    |∑ j ∈ s, (ψ j x - kernelAverage (η j) (ψ j) x)| ≤
      ∑ j ∈ s, 2 * C j := by
  calc
    |∑ j ∈ s, (ψ j x - kernelAverage (η j) (ψ j) x)| ≤
        ∑ j ∈ s, |ψ j x - kernelAverage (η j) (ψ j) x| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, 2 * C j := by
      apply Finset.sum_le_sum
      intro j hj
      exact abs_regularizationResidual_le (hη0 j hj) (hη j hj) (hψ j hj) x

/-- Uniform boundedness of the regularized band sum, using only the triangle
inequality and mass-one contraction. -/
lemma abs_sum_kernelAverage_le {ι : Type*}
    (s : Finset ι) (η ψ : ι → G → ℝ) (C : ι → ℝ)
    (hη0 : ∀ j ∈ s, ∀ z, 0 ≤ η j z)
    (hη : ∀ j ∈ s, ∑ z : G, η j z = 1)
    (hψ : ∀ j ∈ s, ∀ y, |ψ j y| ≤ C j) (x : G) :
    |∑ j ∈ s, kernelAverage (η j) (ψ j) x| ≤ ∑ j ∈ s, C j := by
  calc
    |∑ j ∈ s, kernelAverage (η j) (ψ j) x| ≤
        ∑ j ∈ s, |kernelAverage (η j) (ψ j) x| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, C j := by
      apply Finset.sum_le_sum
      intro j hj
      exact abs_kernelAverage_le (hη0 j hj) (hη j hj) (hψ j hj) x

end
end CellRegularization
end SquareIce
