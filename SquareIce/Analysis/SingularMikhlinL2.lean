import SquareIce.Analysis.SingularMikhlin
import Mathlib.MeasureTheory.Function.Holder

/-!
# The singular reciprocal kernel as a bounded operator on `ℓ²(ℤ)`

We supply the genuine Fourier-side `L²` input for the reciprocal kernel from
`SingularMikhlin`.  The operator is multiplication by the literal sawtooth on
the unit circle, conjugated by the Fourier Hilbert basis.  Its matrix entries
are exactly `reciprocalKernel (n - m)`, so the bound is not an `ℓ¹` or Schur
bound (which is impossible for this kernel).

The Hörmander tail estimate remains the existing theorem
`tsum_reciprocalKernel_hoermander`.  A weak-`(1,1)` estimate is *not* proved
here; consequently this file does not claim the Calderón--Zygmund `ℓᵖ`
conclusion.  Mathematical reference: Amri--Kerfaf, arXiv:1901.02924v1,
Theorem 2.8.  All Lean code in this file is original to this formalization.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin

noncomputable section

/-- The affine sawtooth representative viewed on the unit additive circle. -/
def singularMultiplierCircle : AddCircle (1 : ℝ) → ℂ :=
  AddCircle.liftIoc 1 0 sawtoothBase

lemma norm_sawtoothBase_le {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ‖sawtoothBase x‖ ≤ Real.pi := by
  have habs : |1 - 2 * x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  rw [sawtoothBase, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]
  calc
    Real.pi * |1 - 2 * x| ≤ Real.pi * 1 :=
      mul_le_mul_of_nonneg_left habs Real.pi_pos.le
    _ = Real.pi := mul_one _

lemma norm_singularMultiplierCircle_le (x : AddCircle (1 : ℝ)) :
    ‖singularMultiplierCircle x‖ ≤ Real.pi := by
  apply norm_sawtoothBase_le
  exact ⟨((AddCircle.equivIoc 1 0 x).property.1.le),
    by
    have h := (AddCircle.equivIoc 1 0 x).property.2
    norm_num at h ⊢
    exact h⟩

lemma memLp_singularMultiplierCircle_top :
    MemLp singularMultiplierCircle ∞ (@haarAddCircle 1 (Fact.mk (by norm_num))) := by
  apply MemLp.haarAddCircle
  apply MemLp.memLp_liftIoc
  apply memLp_top_of_bound continuous_sawtoothBase.aestronglyMeasurable Real.pi
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with x hx
  apply norm_sawtoothBase_le
  have hx1 := hx.1
  have hx2 := hx.2
  norm_num at hx1 hx2 ⊢
  exact ⟨hx1.le, hx2⟩

/-- The literal sawtooth as an `L∞` vector on the circle. -/
def singularMultiplierLp : Lp ℂ ∞ (@haarAddCircle 1 (Fact.mk (by norm_num))) :=
  memLp_singularMultiplierCircle_top.toLp singularMultiplierCircle

lemma norm_singularMultiplierLp_le : ‖singularMultiplierLp‖ ≤ Real.pi := by
  have hbound : ∀ᵐ x ∂(@haarAddCircle 1 (Fact.mk (by norm_num))),
      ‖singularMultiplierLp x‖ ≤ Real.pi := by
    filter_upwards [memLp_singularMultiplierCircle_top.coeFn_toLp] with x hx
    calc
      ‖singularMultiplierLp x‖ = ‖singularMultiplierCircle x‖ := congrArg norm hx
      _ ≤ Real.pi := norm_singularMultiplierCircle_le x
  simpa using Lp.norm_le_of_ae_bound Real.pi_pos.le hbound

/-- Multiplication by the actual singular sawtooth on circle `L²`. -/
def singularCircleMultiplication :
    Lp ℂ 2 (@haarAddCircle 1 (Fact.mk (by norm_num))) →L[ℂ]
      Lp ℂ 2 (@haarAddCircle 1 (Fact.mk (by norm_num))) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL haarAddCircle ∞ 2 2 singularMultiplierLp

lemma norm_singularCircleMultiplication_apply_le
    (f : Lp ℂ 2 (@haarAddCircle 1 (Fact.mk (by norm_num)))) :
    ‖singularCircleMultiplication f‖ ≤ Real.pi * ‖f‖ := by
  rw [singularCircleMultiplication, ContinuousLinearMap.holderL_apply_apply]
  calc
    ‖ContinuousLinearMap.holder 2 (ContinuousLinearMap.mul ℂ ℂ)
        singularMultiplierLp f‖ ≤
        ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖singularMultiplierLp‖ * ‖f‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * ‖singularMultiplierLp‖ * ‖f‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le _ _
    _ = ‖singularMultiplierLp‖ * ‖f‖ := by ring
    _ ≤ Real.pi * ‖f‖ :=
      mul_le_mul_of_nonneg_right norm_singularMultiplierLp_le (norm_nonneg _)

/-- The Fourier Hilbert basis on the unit circle. -/
def unitFourierBasis : HilbertBasis ℤ ℂ
    (Lp ℂ 2 (@haarAddCircle 1 (Fact.mk (by norm_num)))) := fourierBasis

/-- The Fourier unitary, with its inverse suppressed in the formulas below. -/
local notation "ℱ" => (HilbertBasis.repr unitFourierBasis)

/-- **The reciprocal convolution operator on `ℓ²(ℤ)`.** -/
def reciprocalOperator : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2 :=
  (ℱ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (singularCircleMultiplication.comp
      (ℱ).symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma reciprocalOperator_apply (a : lp (fun _ : ℤ => ℂ) 2) :
    reciprocalOperator a = (ℱ) (singularCircleMultiplication ((ℱ).symm a)) := rfl

lemma norm_reciprocalOperator_apply_le (a : lp (fun _ : ℤ => ℂ) 2) :
    ‖reciprocalOperator a‖ ≤ Real.pi * ‖a‖ := by
  rw [reciprocalOperator_apply, (ℱ).norm_map]
  calc
    ‖singularCircleMultiplication ((ℱ).symm a)‖ ≤ Real.pi * ‖(ℱ).symm a‖ :=
      norm_singularCircleMultiplication_apply_le _
    _ = Real.pi * ‖a‖ := by rw [(ℱ).symm.norm_map]

/-- The Fourier bound supplied by the sawtooth amplitude. -/
theorem norm_reciprocalOperator_le : ‖reciprocalOperator‖ ≤ Real.pi := by
  exact ContinuousLinearMap.opNorm_le_bound _ Real.pi_pos.le
    norm_reciprocalOperator_apply_le

lemma coeFn_singularCircleMultiplication
    (f : Lp ℂ 2 (@haarAddCircle 1 (Fact.mk (by norm_num)))) :
    ⇑(singularCircleMultiplication f) =ᵐ[haarAddCircle]
      fun x => singularMultiplierCircle x * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := (2 : ℝ≥0∞)) singularMultiplierLp f,
    memLp_singularMultiplierCircle_top.coeFn_toLp] with x h hx
  calc
    singularCircleMultiplication f x = singularMultiplierLp x * f x := by
      simpa [singularCircleMultiplication, ContinuousLinearMap.holderL_apply_apply] using h
    _ = singularMultiplierCircle x * f x := congrArg (fun z => z * f x) hx

lemma unitFourierBasis_apply (m : ℤ) : unitFourierBasis m = fourierLp 2 m := by
  exact congrFun coe_fourierBasis m

lemma unitFourierBasis_repr_apply
    (f : Lp ℂ 2 (@haarAddCircle 1 (Fact.mk (by norm_num)))) (n : ℤ) :
    unitFourierBasis.repr f n = fourierCoeff (⇑f) n := by
  exact fourierBasis_repr f n

/-- The exact matrix coefficients: the diagonal is the removable zero value and
all other entries are the genuine reciprocal, not a truncated kernel. -/
theorem reciprocalOperator_single (n m : ℤ) :
    reciprocalOperator (lp.single 2 m (1 : ℂ)) n =
      (reciprocalKernel (n - m) : ℂ) := by
  rw [reciprocalOperator_apply]
  change unitFourierBasis.repr (singularCircleMultiplication
    (unitFourierBasis.repr.symm (lp.single 2 m (1 : ℂ)))) n = _
  rw [unitFourierBasis.repr_symm_single, unitFourierBasis_apply,
    unitFourierBasis_repr_apply]
  have hfun : ⇑(singularCircleMultiplication (fourierLp 2 m)) =ᵐ[haarAddCircle]
      fun x => singularMultiplierCircle x * fourier m x := by
    filter_upwards [coeFn_singularCircleMultiplication (fourierLp 2 m),
      coeFn_fourierLp 2 m] with x h hx
    rw [h, hx]
  calc
    fourierCoeff (⇑(singularCircleMultiplication (fourierLp 2 m))) n =
        fourierCoeff (fun x => singularMultiplierCircle x * fourier m x) n :=
      congrFun (fourierCoeff_congr_ae hfun) n
    _ = fourierCoeff singularMultiplierCircle (n - m) := by
      unfold fourierCoeff
      apply integral_congr_ae
      filter_upwards with x
      simp only [smul_eq_mul]
      rw [show -(n - m) = -n + m by omega, fourier_add]
      ring
    _ = (reciprocalKernel (n - m) : ℂ) := by
      change fourierCoeff (AddCircle.liftIoc 1 0 sawtoothBase) (n - m) = _
      rw [fourierCoeff_liftIoc_eq]
      have h := periodicKernel_singularSawtooth (n - m)
      rw [periodicKernel_singularSawtooth_eq_base] at h
      simpa only [periodicKernel, zero_add] using h

lemma lp_sum_apply {s : Finset ℤ} (f : ℤ → lp (fun _ : ℤ => ℂ) 2) (n : ℤ) :
    (∑ m ∈ s, f m) n = ∑ m ∈ s, f m n := by
  change lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n (∑ m ∈ s, f m) = _
  exact map_sum _ _ _

lemma pi_finset_sum_apply {s : Finset ℤ} (f : ℤ → ℤ → ℂ) (n : ℤ) :
    (∑ m ∈ s, f m) n = ∑ m ∈ s, f m n := by
  exact Finset.sum_apply n s f

/-- A finitely supported input, bundled as an `ℓ²` vector without any
summability assumption on the arbitrary coefficient function. -/
def finiteSupportVector (s : Finset ℤ) (a : ℤ → ℂ) : lp (fun _ : ℤ => ℂ) 2 :=
  ∑ m ∈ s, a m • lp.single 2 m (1 : ℂ)

lemma finiteSupportVector_apply (s : Finset ℤ) (a : ℤ → ℂ) (n : ℤ) :
    finiteSupportVector s a n = if n ∈ s then a n else 0 := by
  classical
  change lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n (finiteSupportVector s a) = _
  unfold finiteSupportVector
  simp [map_sum, lp.evalCLM, lp.single_apply, Pi.single_apply]

/-- The literal finite reciprocal convolution sum. -/
def finiteReciprocalConvolution (s : Finset ℤ) (a : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ m ∈ s, (reciprocalKernel (n - m) : ℂ) * a m

/-- On finite support, the Fourier multiplier is exactly reciprocal convolution. -/
theorem reciprocalOperator_finiteSupportVector (s : Finset ℤ) (a : ℤ → ℂ) (n : ℤ) :
    reciprocalOperator (finiteSupportVector s a) n = finiteReciprocalConvolution s a n := by
  classical
  change lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n
    (reciprocalOperator (finiteSupportVector s a)) = _
  unfold finiteSupportVector finiteReciprocalConvolution
  simp [map_sum, lp.evalCLM, reciprocalOperator_single, mul_comm]

/-- Even keeping the diagonal site in the finite index set does not alter the
sum, since the genuine kernel has value zero there. -/
lemma finiteReciprocalConvolution_eq_erase (s : Finset ℤ) (a : ℤ → ℂ) (n : ℤ) :
    finiteReciprocalConvolution s a n =
      ∑ m ∈ s.erase n, (reciprocalKernel (n - m) : ℂ) * a m := by
  classical
  unfold finiteReciprocalConvolution
  by_cases hn : n ∈ s
  · rw [← Finset.sum_erase_add s
      (fun m => (reciprocalKernel (n - m) : ℂ) * a m) hn]
    simp
  · rw [Finset.erase_eq_of_notMem hn]

lemma norm_finiteSupportVector_sq (s : Finset ℤ) (a : ℤ → ℂ) :
    ‖finiteSupportVector s a‖ ^ 2 = ∑ m ∈ s, ‖a m‖ ^ 2 := by
  calc
    ‖finiteSupportVector s a‖ ^ 2 = ∑' n : ℤ, ‖finiteSupportVector s a n‖ ^ 2 := by
      simpa using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num)
        (finiteSupportVector s a)
    _ = ∑' n : ℤ, (if n ∈ s then ‖a n‖ ^ 2 else 0) := by
      apply tsum_congr
      intro n
      rw [finiteSupportVector_apply]
      split_ifs <;> simp
    _ = ∑ n ∈ s, (if n ∈ s then ‖a n‖ ^ 2 else 0) := by
      apply tsum_eq_sum
      intro n hn
      simp [hn]
    _ = ∑ m ∈ s, ‖a m‖ ^ 2 := by simp

lemma norm_reciprocalOperator_finiteSupportVector_sq (s : Finset ℤ) (a : ℤ → ℂ) :
    ‖reciprocalOperator (finiteSupportVector s a)‖ ^ 2 =
      ∑' n : ℤ, ‖finiteReciprocalConvolution s a n‖ ^ 2 := by
  calc
    ‖reciprocalOperator (finiteSupportVector s a)‖ ^ 2 =
        ∑' n : ℤ, ‖reciprocalOperator (finiteSupportVector s a) n‖ ^ 2 := by
      simpa using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num)
        (reciprocalOperator (finiteSupportVector s a))
    _ = ∑' n : ℤ, ‖finiteReciprocalConvolution s a n‖ ^ 2 := by
      apply tsum_congr
      intro n
      rw [reciprocalOperator_finiteSupportVector]

/-- **Uniform finite-support `ℓ²` bound for the actual singular convolution.**
No absolute summability of `1/n` is used or asserted. -/
theorem tsum_norm_finiteReciprocalConvolution_sq_le (s : Finset ℤ) (a : ℤ → ℂ) :
    (∑' n : ℤ, ‖finiteReciprocalConvolution s a n‖ ^ 2) ≤
      Real.pi ^ 2 * ∑ m ∈ s, ‖a m‖ ^ 2 := by
  calc
    (∑' n : ℤ, ‖finiteReciprocalConvolution s a n‖ ^ 2) =
        ‖reciprocalOperator (finiteSupportVector s a)‖ ^ 2 :=
      (norm_reciprocalOperator_finiteSupportVector_sq s a).symm
    _ ≤ (Real.pi * ‖finiteSupportVector s a‖) ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg Real.pi_pos.le (norm_nonneg _))).mpr
          (norm_reciprocalOperator_apply_le _)
    _ = Real.pi ^ 2 * ∑ m ∈ s, ‖a m‖ ^ 2 := by
      rw [mul_pow, norm_finiteSupportVector_sq]

/-- The same estimate with the diagonal explicitly removed at every output
site.  Thus it is precisely an off-diagonal singular-kernel estimate. -/
theorem tsum_norm_offDiagonalReciprocalConvolution_sq_le (s : Finset ℤ) (a : ℤ → ℂ) :
    (∑' n : ℤ, ‖∑ m ∈ s.erase n, (reciprocalKernel (n - m) : ℂ) * a m‖ ^ 2) ≤
      Real.pi ^ 2 * ∑ m ∈ s, ‖a m‖ ^ 2 := by
  simp_rw [← finiteReciprocalConvolution_eq_erase]
  exact tsum_norm_finiteReciprocalConvolution_sq_le s a

@[simp] theorem reciprocalOperator_single_diagonal (n : ℤ) :
    reciprocalOperator (lp.single 2 n (1 : ℂ)) n = 0 := by
  rw [reciprocalOperator_single]
  simp

theorem reciprocalOperator_single_of_ne {n m : ℤ} (h : n ≠ m) :
    reciprocalOperator (lp.single 2 m (1 : ℂ)) n = ((n - m : ℤ) : ℂ)⁻¹ := by
  rw [reciprocalOperator_single, reciprocalKernel_of_ne_zero (sub_ne_zero.mpr h)]
  simp

/-- The two standard inputs for a subsequent Calderón--Zygmund weak-`(1,1)`
proof: a genuine bounded `L²` realization and the uniform Hörmander tail.
This bundle deliberately has no `ℓᵖ` conclusion. -/
theorem reciprocalKernel_cz_input :
    ‖reciprocalOperator‖ ≤ Real.pi ∧
      (∀ n m : ℤ, reciprocalOperator (lp.single 2 m (1 : ℂ)) n =
        (reciprocalKernel (n - m) : ℂ)) ∧
      (∀ s : ℤ, (∑' r : hoermanderSites s,
        |reciprocalKernel ((r : ℤ) - s) - reciprocalKernel r|) ≤ 4) := by
  exact ⟨norm_reciprocalOperator_le, reciprocalOperator_single,
    tsum_reciprocalKernel_hoermander⟩

#print axioms DiscreteMikhlin.norm_reciprocalOperator_le
#print axioms DiscreteMikhlin.reciprocalOperator_single
#print axioms DiscreteMikhlin.reciprocalOperator_finiteSupportVector
#print axioms DiscreteMikhlin.tsum_norm_finiteReciprocalConvolution_sq_le
#print axioms DiscreteMikhlin.tsum_norm_offDiagonalReciprocalConvolution_sq_le
#print axioms DiscreteMikhlin.reciprocalKernel_cz_input

end

end DiscreteMikhlin
