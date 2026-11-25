import SquareIce.Analysis.ReciprocalSheetUniformRowApproximation
import SquareIce.Analysis.FirstFamilyLpBridge

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Exact sheet-to-raw bridge for truncated reciprocal convolution

The canonical counting-measure `RawLp 2` space is identified isometrically with
`SheetLp`.  Under this identification, the raw convolution by the literal
truncated sheet kernel is exactly the global partial sheet operator.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawBridge

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetGlobalApproximation
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated

noncomputable section

set_option maxHeartbeats 800000

private lemma memLp_sheet (a : SheetLp) : MemLp (a : TwoIndex → ℂ) 2 Measure.count := by
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_of_countable _).aestronglyMeasurable).2
  apply integrable_count_iff.2
  have hs : Summable (fun n : TwoIndex => ‖a n‖ ^ 2) := by
    simpa using (lp.memℓp a).summable
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖a _‖)] using hs

def sheetToRaw (a : SheetLp) : RawLp 2 := (memLp_sheet a).toLp a

@[simp] theorem sheetToRaw_apply (a : SheetLp) (z : TwoIndex) : sheetToRaw a z = a z := by
  exact (Measure.ae_count_iff.mp (memLp_sheet a).coeFn_toLp) z

private lemma sheetToRaw_add (a b : SheetLp) :
    sheetToRaw (a + b) = sheetToRaw a + sheetToRaw b := by
  apply Lp.ext
  filter_upwards with z
  rw [(Measure.ae_count_iff.mp (Lp.coeFn_add (sheetToRaw a) (sheetToRaw b))) z]
  change sheetToRaw (a + b) z = sheetToRaw a z + sheetToRaw b z
  rw [sheetToRaw_apply, sheetToRaw_apply, sheetToRaw_apply]
  exact congrFun (lp.coeFn_add a b) z

private lemma sheetToRaw_smul (c : ℂ) (a : SheetLp) :
    sheetToRaw (c • a) = c • sheetToRaw a := by
  apply Lp.ext
  filter_upwards with z
  rw [(Measure.ae_count_iff.mp (Lp.coeFn_smul c (sheetToRaw a))) z]
  change sheetToRaw (c • a) z = c * sheetToRaw a z
  rw [sheetToRaw_apply, sheetToRaw_apply]
  rfl

theorem norm_sheetToRaw (a : SheetLp) : ‖sheetToRaw a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sheetToRaw, Lp.norm_toLp, ← ENNReal.toReal_pow,
    SquareIce.MassiveMultiplier.eLpNorm_two_count_eq_ofReal_norm_sq,
    ENNReal.toReal_ofReal (sq_nonneg _)]

def sheetRawLinearIsometry : SheetLp →ₗᵢ[ℂ] RawLp 2 where
  toFun := sheetToRaw
  map_add' := sheetToRaw_add
  map_smul' := sheetToRaw_smul
  norm_map' := norm_sheetToRaw

private lemma summable_raw_sq_norm (v : RawLp 2) :
    Summable (fun z : TwoIndex => ‖v z‖ ^ 2) := by
  have hi : Integrable (fun z : TwoIndex => ‖v z‖ ^ 2) Measure.count :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp
      (Lp.memLp v)
  have hs := integrable_count_iff.mp hi
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v _‖)] using hs

/-- The inverse canonical representative, viewed as an ordinary `ℓ²` sheet. -/
def rawToSheet (v : RawLp 2) : SheetLp := by
  refine ⟨(v : TwoIndex → ℂ), (memℓp_gen_iff
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr ?_⟩
  convert summable_raw_sq_norm v using 1 ; norm_num

@[simp] theorem rawToSheet_apply (v : RawLp 2) (z : TwoIndex) : rawToSheet v z = v z := rfl

@[simp] theorem rawToSheet_sheetToRaw (a : SheetLp) : rawToSheet (sheetToRaw a) = a := by
  apply lp.ext
  funext z
  exact sheetToRaw_apply a z

@[simp] theorem sheetToRaw_rawToSheet (v : RawLp 2) : sheetToRaw (rawToSheet v) = v := by
  apply Lp.ext
  filter_upwards with z
  exact sheetToRaw_apply (rawToSheet v) z

/-- The canonical two-sided isometry between sheet `ℓ²` and counting-measure raw `L²`. -/
def sheetRawLinearIsometryEquiv : SheetLp ≃ₗᵢ[ℂ] RawLp 2 where
  toFun := sheetToRaw
  invFun := rawToSheet
  left_inv := rawToSheet_sheetToRaw
  right_inv := sheetToRaw_rawToSheet
  map_add' := sheetToRaw_add
  map_smul' := sheetToRaw_smul
  norm_map' := norm_sheetToRaw

@[simp] theorem sheetRawLinearIsometryEquiv_apply (a : SheetLp) :
    sheetRawLinearIsometryEquiv a = sheetToRaw a := rfl

@[simp] theorem sheetRawLinearIsometryEquiv_symm_apply (v : RawLp 2) :
    sheetRawLinearIsometryEquiv.symm v = rawToSheet v := rfl

private lemma partialGlobal_single (N : ℕ) (n m : TwoIndex) :
    partialGlobalSheetOperator N (lp.single 2 m (1 : ℂ)) n =
      truncatedSheetKernel N (n - m) := by
  rw [partialGlobalSheetOperator_apply]
  have hrow : rowFamilyOfSheet (lp.single 2 m (1 : ℂ)) (n 1) =
      if n 1 = m 1 then lp.single 2 (m 0) (1 : ℂ) else 0 := by
    apply lp.ext
    funext x
    by_cases hn : n 1 = m 1
    · rw [if_pos hn]
      have heq : sheetPoint x (n 1) = m ↔ x = m 0 := by
        constructor
        · intro h
          have h0 := congrFun h 0
          simpa [sheetPoint] using h0
        · intro hx
          subst x
          funext i
          fin_cases i <;> simp [sheetPoint, hn]
      simp [rowFamilyOfSheet_apply, lp.single_apply, Pi.single_apply, heq]
    · rw [if_neg hn]
      have hne : sheetPoint x (n 1) ≠ m := by
        intro h
        have h1 := congrFun h 1
        exact hn (by simpa [sheetPoint] using h1)
      simp [rowFamilyOfSheet_apply, lp.single_apply, hne]
  rw [hrow]
  by_cases hn : n 1 = m 1
  · rw [if_pos hn, partialReciprocalOperator_single]
    simp [truncatedSheetKernel, hn]
  · simp [truncatedSheetKernel, hn, sub_ne_zero.mpr hn]

theorem kernelConvolution_truncatedSheetKernel_eq (N : ℕ) (a : SheetLp)
    (n : TwoIndex) :
    kernelConvolution (truncatedSheetKernel N) (fun m => a m) n =
      partialGlobalSheetOperator N a n := by
  let T := partialGlobalSheetOperator N
  have ha : HasSum (fun m => lp.single 2 m (a m)) a :=
    lp.hasSum_single (by norm_num) a
  have hT : HasSum (fun m => T (lp.single 2 m (a m))) (T a) := ha.map T T.continuous
  have hEval : HasSum
      (fun m => lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T (lp.single 2 m (a m))))
      (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T a)) :=
    hT.map (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n)
      (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n).continuous
  calc
    kernelConvolution (truncatedSheetKernel N) (fun m => a m) n =
        ∑' m, lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n
          (T (lp.single 2 m (a m))) := by
      apply tsum_congr
      intro m
      change truncatedSheetKernel N (n - m) * a m =
        lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T (lp.single 2 m (a m)))
      have hs : lp.single (E := fun _ : TwoIndex => ℂ) 2 m (a m) =
          a m • lp.single (E := fun _ : TwoIndex => ℂ) 2 m (1 : ℂ) := by
        simpa using lp.single_smul (E := fun _ : TwoIndex => ℂ) 2 m (a m) (1 : ℂ)
      rw [hs, map_smul]
      change truncatedSheetKernel N (n - m) * a m =
        a m * partialGlobalSheetOperator N (lp.single 2 m (1 : ℂ)) n
      rw [partialGlobal_single, mul_comm]
    _ = T a n := hEval.tsum_eq

theorem sheetToRaw_partialGlobal (N : ℕ) (a : SheetLp) :
    rawConvolutionOperator 2 (truncatedSheetKernel N) (sheetToRaw a) =
      sheetToRaw (partialGlobalSheetOperator N a) := by
  apply Lp.ext
  filter_upwards [coeFn_rawConvolutionOperator 2 (summable_truncatedSheetKernel N)
    (sheetToRaw a)] with z hz
  rw [hz]
  have hfun : (sheetToRaw a : TwoIndex → ℂ) = (a : TwoIndex → ℂ) := by
    funext x
    exact sheetToRaw_apply a x
  rw [hfun, kernelConvolution_truncatedSheetKernel_eq]
  exact (sheetToRaw_apply _ _).symm

/-- Under the canonical equivalence, raw truncated convolution is the partial sheet operator. -/
theorem sheetRawLinearIsometryEquiv_partialGlobal (N : ℕ) (a : SheetLp) :
    rawConvolutionOperator 2 (truncatedSheetKernel N) (sheetRawLinearIsometryEquiv a) =
      sheetRawLinearIsometryEquiv (partialGlobalSheetOperator N a) :=
  sheetToRaw_partialGlobal N a

/-- The same exact correspondence for an arbitrary raw `L²` input, using the inverse sheet. -/
theorem rawConvolutionOperator_truncatedSheetKernel (N : ℕ) (v : RawLp 2) :
    rawConvolutionOperator 2 (truncatedSheetKernel N) v =
      sheetToRaw (partialGlobalSheetOperator N (rawToSheet v)) := by
  calc
    rawConvolutionOperator 2 (truncatedSheetKernel N) v =
        rawConvolutionOperator 2 (truncatedSheetKernel N) (sheetToRaw (rawToSheet v)) := by
      rw [sheetToRaw_rawToSheet]
    _ = sheetToRaw (partialGlobalSheetOperator N (rawToSheet v)) :=
      sheetToRaw_partialGlobal N (rawToSheet v)

/-- The sheet/raw identification preserves the actual Hilbert inner product. -/
theorem inner_sheetToRaw (a b : SheetLp) :
    inner ℂ (sheetToRaw a) (sheetToRaw b) = inner ℂ a b :=
  sheetRawLinearIsometryEquiv.inner_map_map a b

end

end DiscreteMikhlin.SingularSheetRawBridge
