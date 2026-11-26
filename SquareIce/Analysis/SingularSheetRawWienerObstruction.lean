import SquareIce.Analysis.WienerSummableObstruction
import SquareIce.Analysis.SingularSheetRawStrongApproximation

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The two-index Wiener obstruction for the raw singular sheet

Zero-row restriction and projection transfer the one-dimensional Wiener
obstruction to the actual two-index raw singular-sheet operator.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawWienerObstruction

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetGlobalApproximation
open DiscreteMikhlin.SingularSheetRawBridge
open DiscreteMikhlin.SingularSheetRawStrongApproximation
open DiscreteMikhlin.WienerSummableObstruction
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated

noncomputable section

set_option maxHeartbeats 800000

/-- The restriction of a two-index kernel to its zero horizontal sheet. -/
def zeroRowKernel (K : TwoIndex → ℂ) : ℤ → ℂ := fun x => K (sheetPoint x 0)

@[simp] theorem zeroRowKernel_apply (K : TwoIndex → ℂ) (x : ℤ) :
    zeroRowKernel K x = K (sheetPoint x 0) := rfl

private lemma sheetPoint_zero_injective :
    Function.Injective (fun x : ℤ => sheetPoint x 0) := by
  intro x y hxy
  have h := congrFun hxy 0
  simpa using h

/-- Restriction to the zero row preserves absolute summability. -/
theorem summable_zeroRowKernel {K : TwoIndex → ℂ} (hK : Summable K) :
    Summable (zeroRowKernel K) :=
  hK.comp_injective sheetPoint_zero_injective

/-- Embed one `ℓ²` row into raw `L²`, extended by zero on every other row. -/
def zeroRowEmbedding : RowLp →ₗᵢ[ℂ] RawLp 2 where
  toFun v := sheetToRaw (sheetOfRowFamily (lp.single 2 (0 : ℤ) v))
  map_add' u v := by
    change sheetRawLinearIsometryEquiv
      (sheetRowEquiv (lp.single 2 (0 : ℤ) (u + v))) = _
    rw [lp.single_add, sheetRowEquiv.map_add, sheetRawLinearIsometryEquiv.map_add]
    rfl
  map_smul' c v := by
    change sheetRawLinearIsometryEquiv
      (sheetRowEquiv (lp.single 2 (0 : ℤ) (c • v))) = _
    rw [lp.single_smul, sheetRowEquiv.map_smul, sheetRawLinearIsometryEquiv.map_smul]
    rfl
  norm_map' v := by
    change ‖sheetToRaw (sheetOfRowFamily (lp.single 2 (0 : ℤ) v))‖ = ‖v‖
    rw [norm_sheetToRaw]
    change ‖sheetRowEquiv (lp.single 2 (0 : ℤ) v)‖ = ‖v‖
    rw [sheetRowEquiv.norm_map, lp.norm_single (by norm_num)]

/-- Pointwise formula for the canonical zero-row embedding. -/
theorem zeroRowEmbedding_apply (v : RowLp) (z : TwoIndex) :
    zeroRowEmbedding v z = if z 1 = 0 then v (z 0) else 0 := by
  classical
  change sheetToRaw (sheetOfRowFamily (lp.single 2 (0 : ℤ) v)) z = _
  rw [sheetToRaw_apply, sheetOfRowFamily_apply, lp.single_apply]
  by_cases hz : z 1 = 0 <;> simp [hz]

/-- Contractive extraction of the zero row of a raw `L²` vector. -/
def zeroRowProjection : RawLp 2 →L[ℂ] RowLp :=
  (lp.evalCLM ℂ (fun _ : ℤ => RowLp) 2 (0 : ℤ)).comp
    (sheetRowEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      sheetRawLinearIsometryEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The projection reads the raw representative on the zero sheet. -/
theorem zeroRowProjection_apply (w : RawLp 2) (x : ℤ) :
    zeroRowProjection w x = w (sheetPoint x 0) := rfl

/-- Zero-row projection does not increase norm. -/
theorem norm_zeroRowProjection_le (w : RawLp 2) :
    ‖zeroRowProjection w‖ ≤ ‖w‖ := by
  change ‖rowFamilyOfSheet (rawToSheet w) 0‖ ≤ ‖w‖
  calc
    ‖rowFamilyOfSheet (rawToSheet w) 0‖ ≤ ‖rowFamilyOfSheet (rawToSheet w)‖ :=
      lp.norm_apply_le_norm (by norm_num) _ _
    _ = ‖rawToSheet w‖ := by
      rw [← sheetRowEquiv_symm_apply]
      exact (sheetRowEquiv.symm.norm_map _)
    _ = ‖w‖ := by
      rw [← sheetRawLinearIsometryEquiv_symm_apply]
      exact (sheetRawLinearIsometryEquiv.symm.norm_map _)

/-- A summable one-dimensional Wiener operator has its literal kernel
convolution as pointwise representative on every `ℓ²` input. -/
theorem wienerConvolutionOperator_apply_eq_tsum (K : ℤ → ℂ) (hK : Summable K)
    (v : RowLp) (n : ℤ) :
    wienerConvolutionOperator K hK v n = ∑' m : ℤ, K (n - m) * v m := by
  let T := wienerConvolutionOperator K hK
  have ha : HasSum (fun m : ℤ => lp.single 2 m (v m)) v :=
    lp.hasSum_single (by norm_num) v
  have hT : HasSum (fun m : ℤ => T (lp.single 2 m (v m))) (T v) :=
    ha.map T T.continuous
  have hEval : HasSum
      (fun m : ℤ => lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n
        (T (lp.single 2 m (v m))))
      (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n (T v)) :=
    hT.map (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n)
      (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).continuous
  calc
    T v n = ∑' m : ℤ, lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n
        (T (lp.single 2 m (v m))) := hEval.tsum_eq.symm
    _ = ∑' m : ℤ, K (n - m) * v m := by
      apply tsum_congr
      intro m
      have hs : lp.single (E := fun _ : ℤ => ℂ) 2 m (v m) =
          v m • lp.single 2 m (1 : ℂ) := by
        simpa using lp.single_smul (E := fun _ : ℤ => ℂ) 2 m (v m) (1 : ℂ)
      rw [hs, map_smul]
      change v m * T (lp.single 2 m (1 : ℂ)) n = K (n - m) * v m
      rw [wienerConvolutionOperator_single K hK]
      exact mul_comm _ _

/-- On a zero-row input, zero-row projection of any summable two-index raw
convolution is exactly the one-dimensional Wiener convolution of its
restricted kernel. -/
theorem zeroRowProjection_rawConvolution (K : TwoIndex → ℂ) (hK : Summable K)
    (v : RowLp) :
    zeroRowProjection (rawConvolutionOperator 2 K (zeroRowEmbedding v)) =
      wienerConvolutionOperator (zeroRowKernel K) (summable_zeroRowKernel hK) v := by
  apply lp.ext
  funext x
  rw [zeroRowProjection_apply,
    wienerConvolutionOperator_apply_eq_tsum]
  have hrep := Measure.ae_count_iff.mp
    (coeFn_rawConvolutionOperator 2 hK (zeroRowEmbedding v)) (sheetPoint x 0)
  rw [hrep]
  unfold kernelConvolution
  let i : ℤ → TwoIndex := fun m => sheetPoint m 0
  have hi : Function.Injective i := sheetPoint_zero_injective
  have hzero : Function.support
      (fun m : TwoIndex => K (sheetPoint x 0 - m) * zeroRowEmbedding v m) ⊆ Set.range i := by
    intro m hm
    have hm0 : m 1 = 0 := by
      by_contra hm1
      apply hm
      simp [zeroRowEmbedding_apply, hm1]
    refine ⟨m 0, ?_⟩
    dsimp [i]
    funext j
    fin_cases j <;> simp [hm0]
  have ht := hi.tsum_eq hzero
  rw [← ht]
  apply tsum_congr
  intro y
  have hsub : sheetPoint x 0 - sheetPoint y 0 = sheetPoint (x - y) 0 := by
    funext j
    fin_cases j <;> simp [sheetPoint]
  rw [hsub, zeroRowEmbedding_apply]
  simp [zeroRowKernel, i]

/-- The raw singular sheet preserves the zero-row embedding and acts there by
the genuine one-dimensional reciprocal operator. -/
theorem zeroRowProjection_rawSingular (v : RowLp) :
    zeroRowProjection (rawSingularGlobalSheetOperator (zeroRowEmbedding v)) =
      reciprocalOperator v := by
  apply lp.ext
  funext x
  rw [zeroRowProjection_apply]
  change rawSingularGlobalSheetOperator
    (sheetToRaw (sheetOfRowFamily (lp.single 2 (0 : ℤ) v))) (sheetPoint x 0) = _
  rw [rawSingularGlobalSheetOperator_sheetToRaw]
  rw [sheetToRaw_apply, singularGlobalSheetOperator_apply]
  change reciprocalOperator (rowFamilyOfSheet
    (sheetOfRowFamily (lp.single 2 (0 : ℤ) v)) 0) x = _
  have hrow : rowFamilyOfSheet
      (sheetOfRowFamily (lp.single 2 (0 : ℤ) v)) 0 = v := by
    apply lp.ext
    funext y
    rw [rowFamilyOfSheet_apply, sheetOfRowFamily_apply, lp.single_apply]
    simp
  rw [hrow]

/-- Zero-row projection identifies the two defect operators. -/
theorem zeroRowProjection_raw_defect (K : TwoIndex → ℂ) (hK : Summable K)
    (v : RowLp) :
    zeroRowProjection
      ((rawConvolutionOperator 2 K - rawSingularGlobalSheetOperator)
        (zeroRowEmbedding v)) =
      (wienerConvolutionOperator (zeroRowKernel K) (summable_zeroRowKernel hK) -
        reciprocalOperator) v := by
  simp only [sub_apply, map_sub, zeroRowProjection_rawConvolution K hK,
    zeroRowProjection_rawSingular]

/-- The one-dimensional defect norm is dominated by the full two-index raw
operator defect. -/
theorem norm_wiener_defect_le_raw_defect (K : TwoIndex → ℂ) (hK : Summable K) :
    ‖wienerConvolutionOperator (zeroRowKernel K) (summable_zeroRowKernel hK) -
      reciprocalOperator‖ ≤
    ‖rawConvolutionOperator 2 K - rawSingularGlobalSheetOperator‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [← zeroRowProjection_raw_defect K hK v]
  calc
    ‖zeroRowProjection
        ((rawConvolutionOperator 2 K - rawSingularGlobalSheetOperator)
          (zeroRowEmbedding v))‖ ≤
      ‖(rawConvolutionOperator 2 K - rawSingularGlobalSheetOperator)
        (zeroRowEmbedding v)‖ := norm_zeroRowProjection_le _
    _ ≤ ‖rawConvolutionOperator 2 K - rawSingularGlobalSheetOperator‖ *
        ‖zeroRowEmbedding v‖ :=
      (rawConvolutionOperator 2 K - rawSingularGlobalSheetOperator).le_opNorm _
    _ = ‖rawConvolutionOperator 2 K - rawSingularGlobalSheetOperator‖ * ‖v‖ := by
      rw [zeroRowEmbedding.norm_map]

/-- **Two-index Wiener obstruction.** Every absolutely summable raw kernel is
at distance at least `π` from the actual raw singular-sheet operator. -/
theorem pi_le_norm_rawConvolution_sub_rawSingular {K : TwoIndex → ℂ}
    (hK : Summable K) :
    Real.pi ≤ ‖rawConvolutionOperator 2 K - rawSingularGlobalSheetOperator‖ := by
  calc
    Real.pi ≤ ‖wienerConvolutionOperator (zeroRowKernel K)
        (summable_zeroRowKernel hK) - reciprocalOperator‖ :=
      pi_le_norm_wienerConvolutionOperator_sub_reciprocalOperator
        (summable_zeroRowKernel hK)
    _ ≤ ‖rawConvolutionOperator 2 K - rawSingularGlobalSheetOperator‖ :=
      norm_wiener_defect_le_raw_defect K hK

/-- No sequence of absolutely summable raw kernels approximates the genuine
raw singular-sheet operator in counting-measure `L²` operator norm. -/
theorem not_tendsto_rawConvolutionOperator_rawSingular
    (K : ℕ → TwoIndex → ℂ) (hK : ∀ n, Summable (K n)) :
    ¬ Tendsto (fun n => rawConvolutionOperator 2 (K n)) atTop
      (𝓝 rawSingularGlobalSheetOperator) := by
  intro ht
  have hdiff : Tendsto (fun n =>
      rawConvolutionOperator 2 (K n) - rawSingularGlobalSheetOperator) atTop
      (𝓝 0) := by
    simpa using ht.sub_const rawSingularGlobalSheetOperator
  have hnorm : Tendsto (fun n =>
      ‖rawConvolutionOperator 2 (K n) - rawSingularGlobalSheetOperator‖) atTop
      (𝓝 0) := by simpa using hdiff.norm
  have hle : Real.pi ≤ 0 := by
    apply ge_of_tendsto hnorm
    exact Eventually.of_forall
      (fun n => pi_le_norm_rawConvolution_sub_rawSingular (hK n))
  linarith [Real.pi_pos]

/-- Zero-row projection is a left inverse of zero-row embedding. -/
theorem zeroRowProjection_zeroRowEmbedding (v : RowLp) :
    zeroRowProjection (zeroRowEmbedding v) = v := by
  apply lp.ext
  funext x
  rw [zeroRowProjection_apply, zeroRowEmbedding_apply]
  simp

/-- The rowwise Fourier bound also bounds the conjugated raw singular sheet. -/
theorem norm_rawSingularGlobalSheetOperator_le :
    ‖rawSingularGlobalSheetOperator‖ ≤ Real.pi := by
  apply ContinuousLinearMap.opNorm_le_bound _ Real.pi_pos.le
  intro v
  change ‖sheetToRaw (singularGlobalSheetOperator (rawToSheet v))‖ ≤
    Real.pi * ‖v‖
  rw [norm_sheetToRaw]
  change ‖sheetRowEquiv (lp.mapCLM 2 (fun _ : ℤ => reciprocalOperator)
    Real.pi_pos.le (fun _ => norm_reciprocalOperator_le)
    (sheetRowEquiv.symm (rawToSheet v)))‖ ≤ Real.pi * ‖v‖
  rw [sheetRowEquiv.norm_map]
  calc
    ‖lp.mapCLM 2 (fun _ : ℤ => reciprocalOperator)
        Real.pi_pos.le (fun _ => norm_reciprocalOperator_le)
        (sheetRowEquiv.symm (rawToSheet v))‖ ≤
      Real.pi * ‖sheetRowEquiv.symm (rawToSheet v)‖ :=
      (lp.mapCLM 2 (fun _ : ℤ => reciprocalOperator)
        Real.pi_pos.le (fun _ => norm_reciprocalOperator_le)).le_of_opNorm_le
          (lp.norm_mapCLM_le 2 (fun _ : ℤ => reciprocalOperator)
            Real.pi_pos.le (fun _ => norm_reciprocalOperator_le)) _
    _ = Real.pi * ‖v‖ := by
      rw [sheetRowEquiv.symm.norm_map, ← sheetRawLinearIsometryEquiv_symm_apply,
        sheetRawLinearIsometryEquiv.symm.norm_map]

/-- The raw singular-sheet operator norm is exactly `π`.  The lower half is
the zero-kernel case of the two-index Wiener obstruction. -/
theorem norm_rawSingularGlobalSheetOperator :
    ‖rawSingularGlobalSheetOperator‖ = Real.pi := by
  apply le_antisymm norm_rawSingularGlobalSheetOperator_le
  have h := pi_le_norm_rawConvolution_sub_rawSingular
    (K := (0 : TwoIndex → ℂ)) summable_zero
  have hzero : rawConvolutionOperator 2 (0 : TwoIndex → ℂ) = 0 := by
    unfold rawConvolutionOperator
    simp
  rw [hzero] at h
  simpa using h

end

end DiscreteMikhlin.SingularSheetRawWienerObstruction
