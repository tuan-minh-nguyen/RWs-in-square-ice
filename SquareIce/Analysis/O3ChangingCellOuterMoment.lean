/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ActualCellCoherentSecondMoment
import SquareIce.Analysis.O3ChangingCellMeanMatrix

/-!
# Normalized outer-cell second moment from native quadratic statistics

The matrix estimates in this file use only the fixed four-dimensional datum
space.  They do not insert a bound depending on the number of cell faces.
The native estimates use the corrected coherent component-sign input and the
literal zero-offset fair-phase cell.  No spatial covariance decay or smallness
of the resulting rough bound is asserted.
-/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.O3ActualCellContractionClient
open SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment
open SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect
open InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1600000

section Matrix

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype ι]

/-- Euclidean operator norm is at most the sum of the absolute matrix entries
in any finite orthonormal basis.  The sum has only `card ι ^ 2` terms. -/
theorem clm_norm_le_sum_abs_entry (b : OrthonormalBasis ι ℝ H)
    (T : H →L[ℝ] H) :
    ‖T‖ ≤ ∑ i : ι, ∑ j : ι, |inner ℝ (b i) (T (b j))| := by
  let e : ι → ι → ℝ := fun i j => inner ℝ (b i) (T (b j))
  have hsum : 0 ≤ ∑ i : ι, ∑ j : ι, |e i j| := by positivity
  apply T.opNorm_le_bound hsum
  intro x
  have hx : x = ∑ j : ι, (b.repr x).ofLp j • b j := (b.sum_repr x).symm
  conv_lhs => rw [hx]
  rw [map_sum]
  simp_rw [map_smul]
  calc
    ‖∑ j : ι, (b.repr x).ofLp j • T (b j)‖ ≤
        ∑ j : ι, ‖(b.repr x).ofLp j • T (b j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : ι, (∑ i : ι, |e i j|) * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _hj
      have hb : T (b j) = ∑ i : ι, e i j • b i := by
        symm
        simpa only [e, OrthonormalBasis.repr_apply_apply] using b.sum_repr (T (b j))
      calc
        ‖(b.repr x).ofLp j • T (b j)‖ =
            |(b.repr x).ofLp j| * ‖T (b j)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |(b.repr x).ofLp j| * ∑ i : ι, |e i j| := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [hb]
          calc
            ‖∑ i : ι, e i j • b i‖ ≤ ∑ i : ι, ‖e i j • b i‖ := norm_sum_le _ _
            _ = ∑ i : ι, |e i j| := by
              apply Finset.sum_congr rfl
              intro i _hi
              rw [norm_smul, Real.norm_eq_abs, b.norm_eq_one, mul_one]
        _ ≤ ‖x‖ * ∑ i : ι, |e i j| := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hc := PiLp.norm_apply_le (b.repr x) j
          simpa only [Real.norm_eq_abs, LinearIsometryEquiv.norm_map] using hc
        _ = (∑ i : ι, |e i j|) * ‖x‖ := by ring
    _ = (∑ i : ι, ∑ j : ι, |e i j|) * ‖x‖ := by
      rw [← Finset.sum_mul, Finset.sum_comm]

/-- Mean-square operator error is controlled by the entry errors, with the
square of the number of basis matrix entries as the explicit constant. -/
theorem integral_clm_norm_sub_id_sq_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (b : OrthonormalBasis ι ℝ H) (A : Ω → H →L[ℝ] H) (W : ℝ)
    (hentryInt : ∀ x : ι × ι, Integrable (fun a =>
      inner ℝ (b x.1) ((A a - ContinuousLinearMap.id ℝ H) (b x.2)) ^ 2) μ)
    (hentry : ∀ x : ι × ι,
      (∫ a, inner ℝ (b x.1)
        ((A a - ContinuousLinearMap.id ℝ H) (b x.2)) ^ 2 ∂μ) ≤ W) :
    (∫ a, ‖A a - ContinuousLinearMap.id ℝ H‖ ^ 2 ∂μ) ≤
      ((Fintype.card (ι × ι) : ℝ) ^ 2) * W := by
  let B : Ω → H →L[ℝ] H := fun a => A a - ContinuousLinearMap.id ℝ H
  let e : Ω → ι × ι → ℝ := fun a x => inner ℝ (b x.1) (B a (b x.2))
  have hpoint (a : Ω) : ‖B a‖ ^ 2 ≤
      (Fintype.card (ι × ι) : ℝ) * ∑ x : ι × ι, (e a x) ^ 2 := by
    have hn := clm_norm_le_sum_abs_entry b (B a)
    have hnon : 0 ≤ ∑ x : ι × ι, |e a x| := by positivity
    have hs := (sq_le_sq₀ (norm_nonneg (B a)) hnon).mpr (by
      simpa only [e, Fintype.sum_prod_type] using hn)
    calc
      ‖B a‖ ^ 2 ≤ (∑ x : ι × ι, |e a x|) ^ 2 := hs
      _ ≤ (Fintype.card (ι × ι) : ℝ) * ∑ x : ι × ι, |e a x| ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ = (Fintype.card (ι × ι) : ℝ) * ∑ x : ι × ι, (e a x) ^ 2 := by
        apply congrArg ((Fintype.card (ι × ι) : ℝ) * ·)
        apply Finset.sum_congr rfl
        intro x _hx
        exact sq_abs (e a x)
  have hiUpper : Integrable (fun a =>
      (Fintype.card (ι × ι) : ℝ) * ∑ x : ι × ι, (e a x) ^ 2) μ := by
    apply Integrable.const_mul
    exact integrable_finsetSum _ (fun x _hx => hentryInt x)
  change (∫ a, ‖B a‖ ^ 2 ∂μ) ≤ _
  calc
    (∫ a, ‖B a‖ ^ 2 ∂μ) ≤
        ∫ a, (Fintype.card (ι × ι) : ℝ) * ∑ x : ι × ι, (e a x) ^ 2 ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun a => sq_nonneg ‖B a‖)
        hiUpper (ae_of_all _ hpoint)
    _ = (Fintype.card (ι × ι) : ℝ) *
        ∑ x : ι × ι, ∫ a, (e a x) ^ 2 ∂μ := by
      rw [integral_const_mul, integral_finsetSum Finset.univ]
      intro x _hx
      exact hentryInt x
    _ ≤ (Fintype.card (ι × ι) : ℝ) * ∑ _x : ι × ι, W := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun x _hx => hentry x
    _ = ((Fintype.card (ι × ι) : ℝ) ^ 2) * W := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- The normalized sum of two orthogonal unit vectors is again unit. -/
theorem norm_invSqrtTwo_smul_add_of_orthogonal {x y : H}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℝ x y = 0) :
    ‖(Real.sqrt 2)⁻¹ • (x + y)‖ = 1 := by
  have hyx : inner ℝ y x = 0 := by rw [real_inner_comm, hxy]
  have hs : ‖x + y‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
      hx, hy, hxy, hyx, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hn : ‖x + y‖ = Real.sqrt 2 := by
    nlinarith [norm_nonneg (x + y), Real.sqrt_nonneg 2]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2),
    hn, inv_mul_cancel₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']

/-- The normalized difference of two orthogonal unit vectors is again unit. -/
theorem norm_invSqrtTwo_smul_sub_of_orthogonal {x y : H}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℝ x y = 0) :
    ‖(Real.sqrt 2)⁻¹ • (x - y)‖ = 1 := by
  have hyx : inner ℝ y x = 0 := by rw [real_inner_comm, hxy]
  have hs : ‖x - y‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
      hx, hy, hxy, hyx, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hn : ‖x - y‖ = Real.sqrt 2 := by
    nlinarith [norm_nonneg (x - y), Real.sqrt_nonneg 2]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2),
    hn, inv_mul_cancel₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']

/-- Off-diagonal matrix entries of a symmetric error operator are half the
difference of its quadratic errors on the normalized sum and difference. -/
theorem inner_basis_sub_id_eq_quadratic_sub_div_two
    (b : OrthonormalBasis ι ℝ H) (A : H →L[ℝ] H)
    (hA : (A : H →ₗ[ℝ] H).IsSymmetric) {i j : ι} (hij : i ≠ j) :
    inner ℝ (b i) ((A - ContinuousLinearMap.id ℝ H) (b j)) =
      (inner ℝ ((Real.sqrt 2)⁻¹ • (b i + b j))
          ((A - ContinuousLinearMap.id ℝ H)
            ((Real.sqrt 2)⁻¹ • (b i + b j))) -
        inner ℝ ((Real.sqrt 2)⁻¹ • (b i - b j))
          ((A - ContinuousLinearMap.id ℝ H)
            ((Real.sqrt 2)⁻¹ • (b i - b j)))) / 2 := by
  have hb : inner ℝ (b i) (b j) = 0 := b.orthonormal.2 hij
  have hb' : inner ℝ (b j) (b i) = 0 := b.orthonormal.2 (Ne.symm hij)
  have hsqrt : Real.sqrt 2 ≠ 0 :=
    (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  simp only [sub_apply, ContinuousLinearMap.id_apply,
    map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    hb, hb', b.norm_eq_one, real_inner_self_eq_norm_sq,
    starRingEnd_apply, star_trivial]
  have hs : inner ℝ (b j) (A (b i)) = inner ℝ (b i) (A (b j)) := by
    calc
      inner ℝ (b j) (A (b i)) = inner ℝ (A (b i)) (b j) := real_inner_comm _ _
      _ = inner ℝ (b i) (A (b j)) := hA _ _
  rw [hs]
  field_simp [hsqrt]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end Matrix

section Statistical

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Centering does not disturb square integrability on a probability space. -/
theorem integrable_sub_integral_sq {f : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun a => f a ^ 2) μ) :
    Integrable (fun a => (f a - ∫ a, f a ∂μ) ^ 2) μ := by
  let m := ∫ a, f a ∂μ
  have heq : (fun a => (f a - m) ^ 2) =
      fun a => f a ^ 2 - (2 * m) * f a + m ^ 2 := by
    funext a
    ring
  change Integrable (fun a => (f a - m) ^ 2) μ
  rw [heq]
  exact (hf2.sub (hf.const_mul (2 * m))).add (integrable_const (m ^ 2))

/-- Exact mean-square decomposition, converted to an upper bound with separate
centred-variance and absolute-mean inputs. -/
theorem integral_sq_le_of_centered_mean {f : Ω → ℝ} {V η : ℝ}
    (hη : 0 ≤ η) (hf : Integrable f μ) (hf2 : Integrable (fun a => f a ^ 2) μ)
    (hcenter : (∫ a, (f a - ∫ a, f a ∂μ) ^ 2 ∂μ) ≤ V)
    (hmean : |∫ a, f a ∂μ| ≤ η) :
    (∫ a, f a ^ 2 ∂μ) ≤ V + η ^ 2 := by
  let m := ∫ a, f a ∂μ
  have hm : Integrable (fun a => (f a - m) ^ 2) μ :=
    integrable_sub_integral_sq μ hf hf2
  have hid := O3ActualCellSecondMomentLeastSquares.integral_sub_sq_eq_add_center_error_of_mean
    μ m 0 hf hm rfl
  have hm2 : m ^ 2 ≤ η ^ 2 := by
    calc
      m ^ 2 = |m| ^ 2 := (sq_abs m).symm
      _ ≤ η ^ 2 := (sq_le_sq₀ (abs_nonneg m) hη).mpr hmean
  change (∫ a, f a ^ 2 ∂μ) ≤ V + η ^ 2
  change (∫ a, (f a - m) ^ 2 ∂μ) ≤ V at hcenter
  change |m| ≤ η at hmean
  simp only [sub_zero, zero_sub, neg_sq] at hid
  rw [hid]
  exact add_le_add hcenter hm2

/-- Every symmetric matrix entry has the same mean-square budget as one unit
quadratic error plus one unit mean error. -/
theorem integral_basis_entry_sq_le_of_unit_statistics
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (A : Ω → H →L[ℝ] H)
    (hA : ∀ a, (A a : H →ₗ[ℝ] H).IsSymmetric)
    {V η : ℝ} (hη : 0 ≤ η)
    (hInt : ∀ x : H, ‖x‖ = 1 →
      Integrable (fun a => inner ℝ x ((A a - ContinuousLinearMap.id ℝ H) x)) μ ∧
      Integrable (fun a =>
        (inner ℝ x ((A a - ContinuousLinearMap.id ℝ H) x)) ^ 2) μ)
    (hcenter : ∀ x : H, ‖x‖ = 1 →
      (∫ a, (inner ℝ x ((A a - ContinuousLinearMap.id ℝ H) x) -
        ∫ a, inner ℝ x ((A a - ContinuousLinearMap.id ℝ H) x) ∂μ) ^ 2 ∂μ) ≤ V)
    (hmean : ∀ x : H, ‖x‖ = 1 →
      |∫ a, inner ℝ x ((A a - ContinuousLinearMap.id ℝ H) x) ∂μ| ≤ η)
    (i j : ι) :
    (∫ a, inner ℝ (b i)
      ((A a - ContinuousLinearMap.id ℝ H) (b j)) ^ 2 ∂μ) ≤ V + η ^ 2 := by
  by_cases hij : i = j
  · subst j
    exact integral_sq_le_of_centered_mean μ hη
      (hInt (b i) (b.norm_eq_one i)).1 (hInt (b i) (b.norm_eq_one i)).2
      (hcenter (b i) (b.norm_eq_one i)) (hmean (b i) (b.norm_eq_one i))
  · let u : H := (Real.sqrt 2)⁻¹ • (b i + b j)
    let v : H := (Real.sqrt 2)⁻¹ • (b i - b j)
    have hb : inner ℝ (b i) (b j) = 0 := b.orthonormal.2 hij
    have hu : ‖u‖ = 1 := norm_invSqrtTwo_smul_add_of_orthogonal
      (b.norm_eq_one i) (b.norm_eq_one j) hb
    have hv : ‖v‖ = 1 := norm_invSqrtTwo_smul_sub_of_orthogonal
      (b.norm_eq_one i) (b.norm_eq_one j) hb
    let f : Ω → ℝ := fun a => inner ℝ (b i)
      ((A a - ContinuousLinearMap.id ℝ H) (b j))
    let fp : Ω → ℝ := fun a => inner ℝ u
      ((A a - ContinuousLinearMap.id ℝ H) u)
    let fm : Ω → ℝ := fun a => inner ℝ v
      ((A a - ContinuousLinearMap.id ℝ H) v)
    have hfeq : f = fun a => (fp a - fm a) / 2 := by
      funext a
      exact inner_basis_sub_id_eq_quadratic_sub_div_two b (A a) (hA a) hij
    have hf : Integrable f μ := by
      rw [hfeq]
      exact ((hInt u hu).1.sub (hInt v hv).1).div_const 2
    have hfp2 : MemLp fp 2 μ :=
      (memLp_two_iff_integrable_sq (hInt u hu).1.aemeasurable.aestronglyMeasurable).2
        (hInt u hu).2
    have hfm2 : MemLp fm 2 μ :=
      (memLp_two_iff_integrable_sq (hInt v hv).1.aemeasurable.aestronglyMeasurable).2
        (hInt v hv).2
    have hprod : Integrable (fun a => fp a * fm a) μ := hfp2.integrable_mul hfm2
    have hf2 : Integrable (fun a => f a ^ 2) μ := by
      rw [hfeq]
      have heq : (fun a => ((fp a - fm a) / 2) ^ 2) = fun a =>
          (fp a ^ 2 - 2 * (fp a * fm a) + fm a ^ 2) / 4 := by
        funext a
        ring
      rw [heq]
      exact (((hInt u hu).2.sub (hprod.const_mul 2)).add (hInt v hv).2).div_const 4
    let mp := ∫ a, fp a ∂μ
    let mm := ∫ a, fm a ∂μ
    have hmeanVal : (∫ a, f a ∂μ) = (mp - mm) / 2 := by
      rw [hfeq, integral_div, integral_sub (hInt u hu).1 (hInt v hv).1]
    have hmeanEntry : |∫ a, f a ∂μ| ≤ η := by
      rw [hmeanVal]
      calc
        |(mp - mm) / 2| ≤ (|mp| + |mm|) / 2 := by
          calc
            |(mp - mm) / 2| = |mp - mm| / |(2 : ℝ)| := abs_div _ _
            _ = |mp - mm| / 2 := by norm_num
            _ ≤ (|mp| + |mm|) / 2 :=
              div_le_div_of_nonneg_right (abs_sub mp mm) (by norm_num)
        _ ≤ η := by
          have hup := hmean u hu
          have hvm := hmean v hv
          change |mp| ≤ η at hup
          change |mm| ≤ η at hvm
          linarith
    have hcenterEntry : (∫ a, (f a - ∫ a, f a ∂μ) ^ 2 ∂μ) ≤ V := by
      have hcp : Integrable (fun a => (fp a - mp) ^ 2) μ :=
        integrable_sub_integral_sq μ (hInt u hu).1 (hInt u hu).2
      have hcm : Integrable (fun a => (fm a - mm) ^ 2) μ :=
        integrable_sub_integral_sq μ (hInt v hv).1 (hInt v hv).2
      have heq : (fun a => (f a - ∫ a, f a ∂μ) ^ 2) = fun a =>
          (((fp a - mp) - (fm a - mm)) / 2) ^ 2 := by
        funext a
        have ha : f a = (fp a - fm a) / 2 := congrFun hfeq a
        rw [ha, hmeanVal]
        ring
      rw [heq]
      have hleft := integrable_sub_integral_sq μ hf hf2
      rw [heq] at hleft
      calc
        (∫ a, (((fp a - mp) - (fm a - mm)) / 2) ^ 2 ∂μ) ≤
            ∫ a, ((fp a - mp) ^ 2 + (fm a - mm) ^ 2) / 2 ∂μ := by
          apply integral_mono hleft ((hcp.add hcm).div_const 2)
          intro a
          change (((fp a - mp) - (fm a - mm)) / 2) ^ 2 ≤
            ((fp a - mp) ^ 2 + (fm a - mm) ^ 2) / 2
          nlinarith [sq_nonneg ((fp a - mp) + (fm a - mm))]
        _ = ((∫ a, (fp a - mp) ^ 2 ∂μ) +
              (∫ a, (fm a - mm) ^ 2 ∂μ)) / 2 := by
          rw [integral_div, integral_add hcp hcm]
        _ ≤ V := by
          have hup := hcenter u hu
          have hvm := hcenter v hv
          change (∫ a, (fp a - mp) ^ 2 ∂μ) ≤ V at hup
          change (∫ a, (fm a - mm) ^ 2 ∂μ) ≤ V at hvm
          linarith
    exact integral_sq_le_of_centered_mean μ hη hf hf2 hcenterEntry hmeanEntry

omit [IsProbabilityMeasure μ] in
/-- Symmetry and the first two unit-datum moments make every matrix entry
square integrable. -/
theorem integrable_basis_entry_sq_of_unit_statistics
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (A : Ω → H →L[ℝ] H)
    (hA : ∀ a, (A a : H →ₗ[ℝ] H).IsSymmetric)
    (hInt : ∀ x : H, ‖x‖ = 1 →
      Integrable (fun a => inner ℝ x ((A a - ContinuousLinearMap.id ℝ H) x)) μ ∧
      Integrable (fun a =>
        (inner ℝ x ((A a - ContinuousLinearMap.id ℝ H) x)) ^ 2) μ)
    (i j : ι) :
    Integrable (fun a => inner ℝ (b i)
      ((A a - ContinuousLinearMap.id ℝ H) (b j)) ^ 2) μ := by
  by_cases hij : i = j
  · subst j
    exact (hInt (b i) (b.norm_eq_one i)).2
  · let u : H := (Real.sqrt 2)⁻¹ • (b i + b j)
    let v : H := (Real.sqrt 2)⁻¹ • (b i - b j)
    have hb : inner ℝ (b i) (b j) = 0 := b.orthonormal.2 hij
    have hu : ‖u‖ = 1 := norm_invSqrtTwo_smul_add_of_orthogonal
      (b.norm_eq_one i) (b.norm_eq_one j) hb
    have hv : ‖v‖ = 1 := norm_invSqrtTwo_smul_sub_of_orthogonal
      (b.norm_eq_one i) (b.norm_eq_one j) hb
    let fp : Ω → ℝ := fun a => inner ℝ u
      ((A a - ContinuousLinearMap.id ℝ H) u)
    let fm : Ω → ℝ := fun a => inner ℝ v
      ((A a - ContinuousLinearMap.id ℝ H) v)
    have hfeq : (fun a => inner ℝ (b i)
        ((A a - ContinuousLinearMap.id ℝ H) (b j))) =
        fun a => (fp a - fm a) / 2 := by
      funext a
      exact inner_basis_sub_id_eq_quadratic_sub_div_two b (A a) (hA a) hij
    rw [show (fun a => inner ℝ (b i)
        ((A a - ContinuousLinearMap.id ℝ H) (b j)) ^ 2) =
        (fun a => ((fp a - fm a) / 2) ^ 2) from
      congrArg (fun g : Ω → ℝ => fun a => (g a) ^ 2) hfeq]
    have hfp2 : MemLp fp 2 μ :=
      (memLp_two_iff_integrable_sq (hInt u hu).1.aemeasurable.aestronglyMeasurable).2
        (hInt u hu).2
    have hfm2 : MemLp fm 2 μ :=
      (memLp_two_iff_integrable_sq (hInt v hv).1.aemeasurable.aestronglyMeasurable).2
        (hInt v hv).2
    have hprod : Integrable (fun a => fp a * fm a) μ := hfp2.integrable_mul hfm2
    have heq : (fun a => ((fp a - fm a) / 2) ^ 2) = fun a =>
        (fp a ^ 2 - 2 * (fp a * fm a) + fm a ^ 2) / 4 := by
      funext a
      ring
    rw [heq]
    exact (((hInt u hu).2.sub (hprod.const_mul 2)).add (hInt v hv).2).div_const 4

/-- The complete unit-quadratic statistical estimate for the operator error. -/
theorem integral_clm_norm_sub_id_sq_le_of_unit_statistics
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (A : Ω → H →L[ℝ] H)
    (hA : ∀ a, (A a : H →ₗ[ℝ] H).IsSymmetric)
    {V η : ℝ} (hη : 0 ≤ η)
    (hInt : ∀ x : H, ‖x‖ = 1 →
      Integrable (fun a => inner ℝ x ((A a - ContinuousLinearMap.id ℝ H) x)) μ ∧
      Integrable (fun a =>
        (inner ℝ x ((A a - ContinuousLinearMap.id ℝ H) x)) ^ 2) μ)
    (hcenter : ∀ x : H, ‖x‖ = 1 →
      (∫ a, (inner ℝ x ((A a - ContinuousLinearMap.id ℝ H) x) -
        ∫ a, inner ℝ x ((A a - ContinuousLinearMap.id ℝ H) x) ∂μ) ^ 2 ∂μ) ≤ V)
    (hmean : ∀ x : H, ‖x‖ = 1 →
      |∫ a, inner ℝ x ((A a - ContinuousLinearMap.id ℝ H) x) ∂μ| ≤ η) :
    (∫ a, ‖A a - ContinuousLinearMap.id ℝ H‖ ^ 2 ∂μ) ≤
      ((Fintype.card (ι × ι) : ℝ) ^ 2) * (V + η ^ 2) := by
  apply integral_clm_norm_sub_id_sq_le μ b A (V + η ^ 2)
  · intro x
    exact integrable_basis_entry_sq_of_unit_statistics μ b A hA hInt x.1 x.2
  · intro x
    exact integral_basis_entry_sq_le_of_unit_statistics μ b A hA hη hInt hcenter hmean x.1 x.2

/-- A raw second-moment budget gives explicit centred and mean errors after
subtracting one.  The additive `2*K+2` term prevents this from being mistaken
for a smallness or covariance-decay assertion. -/
theorem centered_mean_error_of_raw_second_moment {f : Ω → ℝ} {K : ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun a => f a ^ 2) μ)
    (hraw : (∫ a, f a ^ 2 ∂μ) ≤ K) :
    (∫ a, ((f a - 1) - ∫ a, (f a - 1) ∂μ) ^ 2 ∂μ) ≤ 2 * K + 2 ∧
      |∫ a, (f a - 1) ∂μ| ≤ Real.sqrt K + 1 := by
  have he : Integrable (fun a => f a - 1) μ := hf.sub (integrable_const 1)
  have he2 : Integrable (fun a => (f a - 1) ^ 2) μ := by
    have heq : (fun a => (f a - 1) ^ 2) = fun a => f a ^ 2 - 2 * f a + 1 := by
      funext a
      ring
    rw [heq]
    exact (hf2.sub (hf.const_mul 2)).add (integrable_const 1)
  have hrawError : (∫ a, (f a - 1) ^ 2 ∂μ) ≤ 2 * K + 2 := by
    calc
      (∫ a, (f a - 1) ^ 2 ∂μ) ≤ ∫ a, (2 * f a ^ 2 + 2) ∂μ := by
        apply integral_mono he2 ((hf2.const_mul 2).add (integrable_const 2))
        intro a
        change (f a - 1) ^ 2 ≤ 2 * f a ^ 2 + 2
        nlinarith [sq_nonneg (f a + 1)]
      _ = 2 * (∫ a, f a ^ 2 ∂μ) + 2 := by
        rw [integral_add (hf2.const_mul 2) (integrable_const 2),
          integral_const_mul, integral_const]
        simp
      _ ≤ 2 * K + 2 := by linarith
  have hcenterRaw : (∫ a, ((f a - 1) - ∫ a, (f a - 1) ∂μ) ^ 2 ∂μ) ≤
      ∫ a, (f a - 1) ^ 2 ∂μ := by
    let m := ∫ a, (f a - 1) ∂μ
    have hm : Integrable (fun a => ((f a - 1) - m) ^ 2) μ :=
      integrable_sub_integral_sq μ he he2
    have hid := O3ActualCellSecondMomentLeastSquares.integral_sub_sq_eq_add_center_error_of_mean
      μ m 0 he hm rfl
    simp only [sub_zero, zero_sub, neg_sq] at hid
    change (∫ a, ((f a - 1) - m) ^ 2 ∂μ) ≤ _
    nlinarith [integral_nonneg (μ := μ)
      (f := fun a => ((f a - 1) - m) ^ 2) (fun a => sq_nonneg _), sq_nonneg m]
  have hmeanRawSq : (∫ a, f a ∂μ) ^ 2 ≤ ∫ a, f a ^ 2 ∂μ := by
    let m := ∫ a, f a ∂μ
    have hm : Integrable (fun a => (f a - m) ^ 2) μ :=
      integrable_sub_integral_sq μ hf hf2
    have hid := O3ActualCellSecondMomentLeastSquares.integral_sub_sq_eq_add_center_error_of_mean
      μ m 0 hf hm rfl
    simp only [sub_zero, zero_sub, neg_sq] at hid
    change m ^ 2 ≤ _
    nlinarith [integral_nonneg (μ := μ)
      (f := fun a => (f a - m) ^ 2) (fun a => sq_nonneg _)]
  have hmeanRaw : |∫ a, f a ∂μ| ≤ Real.sqrt K := by
    have hsqrt := Real.sqrt_le_sqrt (hmeanRawSq.trans hraw)
    rw [Real.sqrt_sq_eq_abs] at hsqrt
    exact hsqrt
  refine ⟨hcenterRaw.trans hrawError, ?_⟩
  rw [integral_sub hf (integrable_const 1), integral_const]
  simp only [probReal_univ, smul_eq_mul, mul_one]
  calc
    |(∫ a, f a ∂μ) - 1| ≤ |∫ a, f a ∂μ| + |(1 : ℝ)| := abs_sub _ _
    _ ≤ Real.sqrt K + 1 := by simpa using add_le_add_right hmeanRaw 1

end Statistical

section Native

/-- Definitional application formula for the normalized coarse operator. -/
theorem normalizedCellCoarse_apply_outer (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (P : Datum2) :
    normalizedCellCoarse U g ν hν t P =
      datumDiagonalScale t (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U) (datumDiagonalScale t P)) := rfl

/-- Diagonal datum scaling preserves symmetry of the genuine normalized coarse
operator. -/
theorem normalizedCellCoarse_isSymmetric (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    ((normalizedCellCoarse U g ν hν t : Datum2 →L[ℝ] Datum2) :
      Datum2 →ₗ[ℝ] Datum2).IsSymmetric := by
  intro X Y
  have hX : ((normalizedCellCoarse U g ν hν t : Datum2 →L[ℝ] Datum2) :
      Datum2 →ₗ[ℝ] Datum2) X = datumDiagonalScale t (coarseOperator ν hν
        (streamOperator U g) (datumConstant U) (potZero U) (solZero U)
        (datumDiagonalScale t X)) := rfl
  have hY : ((normalizedCellCoarse U g ν hν t : Datum2 →L[ℝ] Datum2) :
      Datum2 →ₗ[ℝ] Datum2) Y = datumDiagonalScale t (coarseOperator ν hν
        (streamOperator U g) (datumConstant U) (potZero U) (solZero U)
        (datumDiagonalScale t Y)) := rfl
  rw [hX, hY]
  calc
    _ = inner ℝ (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U) (datumDiagonalScale t X))
        (datumDiagonalScale t Y) :=
      (inner_datumDiagonalScale_left t (coarseOperator ν hν
        (streamOperator U g) (datumConstant U) (potZero U) (solZero U)
        (datumDiagonalScale t X)) Y).symm
    _ = inner ℝ (datumDiagonalScale t X) (coarseOperator ν hν
        (streamOperator U g) (datumConstant U) (potZero U) (solZero U)
        (datumDiagonalScale t Y)) :=
      FiniteCell.Response.coarseOperator_isSymmetric ν hν
        (streamOperator U g) (datumConstant U) (potZero U) (solZero U)
        (datumDiagonalScale t X) (datumDiagonalScale t Y)
    _ = inner ℝ X (datumDiagonalScale t (coarseOperator ν hν
        (streamOperator U g) (datumConstant U) (potZero U) (solZero U)
        (datumDiagonalScale t Y))) :=
      (inner_datumDiagonalScale_left t X (coarseOperator ν hν
        (streamOperator U g) (datumConstant U) (potZero U) (solZero U)
        (datumDiagonalScale t Y))).symm

/-- The literal fair-phase, zero-offset coarse response has a raw second-moment
bound under the corrected coherent sign input. -/
theorem coherent_exists_nativeAnchoredCoarse_rawSecondMoment_uniform_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) (U : Rect)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Datum2),
      ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹ → ‖WithLp.snd P‖ ^ 2 ≤ s →
      (∫ a, (inner ℝ P (CelisoDuality.cellCoarse U
        (anchoredAugmentedCellFaceData
          (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
          U a) ν (by linarith) P)) ^ 2 ∂law D) ≤
        (18 + 128 * C * L ^ 2) * s ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := coherent_exists_cumulativeOriginalNormalizedValue_even_bound
    D E hradius hcross S 2 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro P hp hq
  have hs0 : 0 < s := by linarith
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  let A := augmentedCellDataFixedMapOfFiniteRange G hrange U 0 0
  have hface (z : Rect.Face U) :
      (∫ a, A.toFun a z ^ 4 ∂law D) ≤ C * (Ncut + 1 : ℝ) ^ 2 := by
    let x : Lattice := cellAnchor U (0 : GridOffset U) 0 +
      ((z.1.val : ℤ), (z.2.val : ℤ))
    dsimp only [A, augmentedCellDataFixedMapOfFiniteRange]
    change (∫ a, ((cumulativeNormalizedPhaseField D hfinite Ncut).toFun
      a.2 a.1 x) ^ 4 ∂law D) ≤ _
    have hi : Integrable (fun a =>
        ((cumulativeNormalizedPhaseField D hfinite Ncut).toFun a.2 a.1 x) ^ 4)
        (law D) := A.integrable_comp (fun g => g z ^ 4)
    rw [integral_prod_symm _ hi]
    calc
      (∫ σ, ∫ ω, ((cumulativeNormalizedPhaseField D hfinite Ncut).toFun
        σ ω x) ^ 4 ∂D.π ∂phaseLaw) ≤
          ∫ _σ : Phase, C * (Ncut + 1 : ℝ) ^ 2 ∂phaseLaw := by
        apply integral_mono (μ := phaseLaw) hi.integral_prod_right
          (integrable_const (C * (Ncut + 1 : ℝ) ^ 2))
        intro σ
        change (∫ ω, ((cumulativeNormalizedPhaseField D hfinite Ncut).toFun
          σ ω x) ^ (2 * 2) ∂D.π) ≤ _
        rw [integral_cumulativePhase_even_eq_original]
        exact hbound Ncut _
      _ = C * (Ncut + 1 : ℝ) ^ 2 := by simp
  have hraw := integral_normalizedCoarse_sq_le
    (law D) U A ν s hν hνs P hp hq hface
  have hraw' : (∫ a, (inner ℝ P (CelisoDuality.cellCoarse U
      (anchoredAugmentedCellFaceData G U a) ν (by linarith) P)) ^ 2 ∂law D) ≤
      18 * s ^ 2 + 128 * (s⁻¹) ^ 2 * (C * (Ncut + 1 : ℝ) ^ 2) := by
    simpa only [A, augmentedCellDataFixedMapOfFiniteRange,
      anchoredAugmentedCellFaceData] using hraw
  have hN2 : (Ncut + 1 : ℝ) ^ 2 ≤ (L * s ^ 2) ^ 2 :=
    (sq_le_sq₀ (by positivity) (mul_nonneg hL (sq_nonneg s))).mpr hscale
  calc
    _ ≤ 18 * s ^ 2 + 128 * (s⁻¹) ^ 2 * (C * (Ncut + 1 : ℝ) ^ 2) := hraw'
    _ ≤ 18 * s ^ 2 + 128 * (s⁻¹) ^ 2 * (C * (L * s ^ 2) ^ 2) := by
      exact add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hN2 hC.le) (by positivity))
    _ = (18 + 128 * C * L ^ 2) * s ^ 2 := by
      field_simp [hs0.ne']

/-- The normalized coarse quadratic is the original cell quadratic at the
diagonally scaled datum. -/
theorem normalizedCellCoarse_quadratic (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) :
    inner ℝ Q (normalizedCellCoarse U g ν hν t Q) =
      inner ℝ (datumDiagonalScale t Q) (CelisoDuality.cellCoarse U g ν hν
        (datumDiagonalScale t Q)) := by
  rw [normalizedCellCoarse_apply_outer]
  exact inner_datumDiagonalScale_left t Q (coarseOperator ν hν
    (streamOperator U g) (datumConstant U) (potZero U) (solZero U)
    (datumDiagonalScale t Q))

/-- Explicit rough budget for the normalized outer error. -/
noncomputable def coherentOuterErrorBudget (C L s : ℝ) : ℝ :=
  let K := (18 + 128 * C * L ^ 2) * s ^ 2
  256 * ((2 * K + 2) + (Real.sqrt K + 1) ^ 2)

/-- A genuine normalized outer-error second-moment estimate on the actual
fair-phase cumulative cell.  This is deliberately a rough bound: its smallness
and the native spatial-mixing estimate needed for the manuscript rate remain
separate obligations. -/
theorem coherent_exists_nativeAnchored_normalizedError_sq_uniform_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) (U : Rect)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (t : ℝ) (hts : t ^ 2 = s⁻¹)
    (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2) :
    ∃ C : ℝ, 0 < C ∧
      (∫ a, ‖normalizedCellCoarse U
        (anchoredAugmentedCellFaceData
          (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
          U a) ν (by linarith) t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤
        coherentOuterErrorBudget C L s := by
  obtain ⟨C, hC, hraw⟩ := coherent_exists_nativeAnchoredCoarse_rawSecondMoment_uniform_bound
    D E hradius hcross S L hL Ncut U ν s hν hνs hscale
  refine ⟨C, hC, ?_⟩
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  let hν0 : 0 < ν := by linarith
  have hs0 : 0 < s := by linarith
  have ht : t ≠ 0 := by
    intro ht0
    subst t
    have hz : (0 : ℝ) = s⁻¹ := by simpa using hts
    exact (inv_ne_zero hs0.ne') hz.symm
  have htinv : (t⁻¹) ^ 2 = s := by simp [inv_pow, hts]
  let K : ℝ := (18 + 128 * C * L ^ 2) * s ^ 2
  let A : Ω → Datum2 →L[ℝ] Datum2 := fun a => normalizedCellCoarse U
    (anchoredAugmentedCellFaceData G U a) ν hν0 t
  have hpiece {Q : Datum2} (hQ : ‖Q‖ = 1) :
      ‖WithLp.fst Q‖ ^ 2 ≤ 1 ∧ ‖WithLp.snd Q‖ ^ 2 ≤ 1 := by
    have hf := WithLp.norm_fst_le (EuclideanSpace ℝ (Fin 2)) Q
    have hq := WithLp.norm_snd_le (EuclideanSpace ℝ (Fin 2)) Q
    rw [hQ] at hf hq
    exact ⟨by simpa using (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hf,
      by simpa using (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hq⟩
  have hrawQ {Q : Datum2} (hQ : ‖Q‖ = 1) :
      (∫ a, (inner ℝ Q (A a Q)) ^ 2 ∂law D) ≤ K := by
    have hp : ‖WithLp.fst (datumDiagonalScale t Q)‖ ^ 2 ≤ s⁻¹ := by
      change ‖t • WithLp.fst Q‖ ^ 2 ≤ s⁻¹
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hts]
      calc
        s⁻¹ * ‖WithLp.fst Q‖ ^ 2 ≤ s⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (hpiece hQ).1 (inv_nonneg.mpr hs0.le)
        _ = s⁻¹ := mul_one _
    have hq : ‖WithLp.snd (datumDiagonalScale t Q)‖ ^ 2 ≤ s := by
      change ‖t⁻¹ • WithLp.snd Q‖ ^ 2 ≤ s
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, htinv]
      calc
        s * ‖WithLp.snd Q‖ ^ 2 ≤ s * 1 :=
          mul_le_mul_of_nonneg_left (hpiece hQ).2 hs0.le
        _ = s := mul_one _
    have hcell := hraw (datumDiagonalScale t Q) hp hq
    simpa only [A, normalizedCellCoarse_quadratic, K] using hcell
  have herrQ {Q : Datum2} (hQ : ‖Q‖ = 1) (a : Ω) :
      inner ℝ Q ((A a - ContinuousLinearMap.id ℝ Datum2) Q) = inner ℝ Q (A a Q) - 1 := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      real_inner_self_eq_norm_sq, hQ, one_pow]
  have hInt {Q : Datum2} (hQ : ‖Q‖ = 1) :
      Integrable (fun a => inner ℝ Q ((A a - ContinuousLinearMap.id ℝ Datum2) Q))
        (law D) ∧
      Integrable (fun a =>
        (inner ℝ Q ((A a - ContinuousLinearMap.id ℝ Datum2) Q)) ^ 2) (law D) := by
    constructor
    · simp_rw [herrQ hQ]
      exact (integrable_anchoredAugmentedCellFaceData_ofFiniteRange D G hrange U
        (fun g => inner ℝ Q (normalizedCellCoarse U g ν hν0 t Q))).sub
          (integrable_const 1)
    · simp_rw [herrQ hQ]
      exact integrable_anchoredAugmentedCellFaceData_ofFiniteRange D G hrange U
        (fun g => (inner ℝ Q (normalizedCellCoarse U g ν hν0 t Q) - 1) ^ 2)
  have hstats {Q : Datum2} (hQ : ‖Q‖ = 1) :=
    centered_mean_error_of_raw_second_moment (law D)
      (f := fun a => inner ℝ Q (A a Q)) (K := K)
      (integrable_anchoredAugmentedCellFaceData_ofFiniteRange D G hrange U
        (fun g => inner ℝ Q (normalizedCellCoarse U g ν hν0 t Q)))
      (integrable_anchoredAugmentedCellFaceData_ofFiniteRange D G hrange U
        (fun g => (inner ℝ Q (normalizedCellCoarse U g ν hν0 t Q)) ^ 2))
      (hrawQ hQ)
  have hcenter : ∀ Q : Datum2, ‖Q‖ = 1 →
      (∫ a, (inner ℝ Q ((A a - ContinuousLinearMap.id ℝ Datum2) Q) -
        ∫ a, inner ℝ Q ((A a - ContinuousLinearMap.id ℝ Datum2) Q) ∂law D) ^ 2
        ∂law D) ≤ 2 * K + 2 := by
    intro Q hQ
    simpa only [herrQ hQ] using (hstats hQ).1
  have hmean : ∀ Q : Datum2, ‖Q‖ = 1 →
      |∫ a, inner ℝ Q ((A a - ContinuousLinearMap.id ℝ Datum2) Q) ∂law D| ≤
        Real.sqrt K + 1 := by
    intro Q hQ
    simpa only [herrQ hQ] using (hstats hQ).2
  have hout := integral_clm_norm_sub_id_sq_le_of_unit_statistics
    (law D) datum2Basis A (fun a => normalizedCellCoarse_isSymmetric U _ ν hν0 t)
    (by positivity : 0 ≤ Real.sqrt K + 1)
    (fun Q hQ => hInt hQ) hcenter hmean
  norm_num at hout
  simpa only [coherentOuterErrorBudget, K, A] using hout

/-- The rough budget is positive whenever its corrected-sign moment constant is
positive and the squared normalization is nonzero. -/
theorem coherentOuterErrorBudget_pos {C L s : ℝ}
    (hC : 0 < C) (hL : 0 ≤ L) (hs : s ≠ 0) : 0 < coherentOuterErrorBudget C L s := by
  unfold coherentOuterErrorBudget
  dsimp only
  have hL2 : 0 ≤ L ^ 2 := by simpa [pow_two] using mul_nonneg hL hL
  have hprod : 0 ≤ 128 * C * L ^ 2 := by positivity
  have hbase : 0 < 18 + 128 * C * L ^ 2 := by nlinarith [hprod]
  have hs2 : 0 < s ^ 2 := by positivity
  have hK : 0 < (18 + 128 * C * L ^ 2) * s ^ 2 := mul_pos hbase hs2
  positivity

/-- Exact nested outer-cell specialization used by the changing-cell recursion.
The rectangle, cutoff, fair law and diagonal normalization are unchanged. -/
theorem coherent_exists_actualCumulative_nestedOuter_error_sq_uniform_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) (Ncut N M k : ℕ)
    (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (t : ℝ) (hts : t ^ 2 = s⁻¹)
    (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2) :
    ∃ C : ℝ, 0 < C ∧
      (∫ a, ‖normalizedCellCoarse (largeSquare N (M * k) hN (Nat.mul_pos hM hk))
        (actualCumulativeNestedCell D (actualOddFiniteField D E hradius)
          Ncut N M k hN hM hk a) ν (by linarith) t -
          ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤
        coherentOuterErrorBudget C L s := by
  obtain ⟨C, hC, h⟩ := coherent_exists_nativeAnchored_normalizedError_sq_uniform_bound
    D E hradius hcross S L hL Ncut
    (largeSquare N (M * k) hN (Nat.mul_pos hM hk)) ν s hν hνs t hts hscale
  refine ⟨C, hC, ?_⟩
  simpa only [actualCumulativeNestedCell] using h

/-- The nested outer premise can be instantiated with the square root of the
explicit rough budget.  No assertion `ε < 1` or manuscript-scale smallness is
made; those still require the missing mixing/comparison estimates. -/
theorem coherent_exists_actualCumulative_nestedOuter_epsilon
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) (Ncut N M k : ℕ)
    (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (t : ℝ) (hts : t ^ 2 = s⁻¹)
    (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      (∫ a, ‖normalizedCellCoarse (largeSquare N (M * k) hN (Nat.mul_pos hM hk))
        (actualCumulativeNestedCell D (actualOddFiniteField D E hradius)
          Ncut N M k hN hM hk a) ν (by linarith) t -
          ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ ε ^ 2 := by
  have hs0 : 0 < s := by linarith
  obtain ⟨C, hC, h⟩ := coherent_exists_actualCumulative_nestedOuter_error_sq_uniform_bound
    D E hradius hcross S L hL Ncut N M k hN hM hk ν s hν hνs t hts hscale
  let B := coherentOuterErrorBudget C L s
  have hB : 0 < B := coherentOuterErrorBudget_pos hC hL hs0.ne'
  refine ⟨C, Real.sqrt B, hC, Real.sqrt_pos.2 hB, ?_⟩
  rw [Real.sq_sqrt hB.le]
  exact h

end Native

end
end SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment
