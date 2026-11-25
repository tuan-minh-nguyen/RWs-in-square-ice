import SquareIce.Analysis.SingularSheetRawBridge

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Strong raw approximation through the exact sheet/raw bridge

The sharp two-dimensional raw cutoff is transported to finite-horizontal-
support inputs whose row `ℓ¹` masses are square-summable. The limit is the
continuous operator conjugated from the genuine singular sheet operator by the
canonical sheet/raw isometry. It is not represented as convolution by the
non-summable sheet kernel. This is strong convergence on each supplied input,
not convergence in operator norm and not an arbitrary raw `L²` limit.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawStrongApproximation

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetGlobalApproximation
open DiscreteMikhlin.SingularSheetUniformApproximation
open DiscreteMikhlin.SingularSheetRawBridge
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated

noncomputable section

set_option maxHeartbeats 800000

/-- The raw `L²` representative of a finite-horizontal-support row family. -/
def rawRectangularGlobalSheetInput (s : Finset ℤ) (a : TwoIndex → ℂ)
    (h : Summable (fun y : ℤ => rowL1Mass s a y ^ 2)) : RawLp 2 :=
  sheetToRaw (rectangularGlobalSheetInput s a h)

/-- The actual singular sheet action conjugated to raw `L²` by the canonical
isometry. No convolution series for the non-summable kernel is invoked. -/
noncomputable def rawSingularGlobalSheetOperator : RawLp 2 →L[ℂ] RawLp 2 :=
  sheetRawLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (singularGlobalSheetOperator.comp
      sheetRawLinearIsometryEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem rawSingularGlobalSheetOperator_sheetToRaw (a : SheetLp) :
    rawSingularGlobalSheetOperator (sheetToRaw a) =
      sheetToRaw (singularGlobalSheetOperator a) := by
  change sheetToRaw (singularGlobalSheetOperator (rawToSheet (sheetToRaw a))) = _
  rw [rawToSheet_sheetToRaw]

/-- Exact transport of the bounded-row-energy error estimate to literal raw
convolution by the truncated sheet kernel. -/
theorem norm_rawConvolution_sub_rawSingular_le (N : ℕ) (s : Finset ℤ)
    (a : TwoIndex → ℂ) (h : Summable (fun y : ℤ => rowL1Mass s a y ^ 2)) :
    ‖rawConvolutionOperator 2 (truncatedSheetKernel N)
        (rawRectangularGlobalSheetInput s a h) -
      rawSingularGlobalSheetOperator (rawRectangularGlobalSheetInput s a h)‖ ≤
      Real.sqrt (globalRowL1Energy s a) *
        ‖truncatedSawtoothL2 N - singularSawtoothL2‖ := by
  rw [rawRectangularGlobalSheetInput, sheetToRaw_partialGlobal,
    rawSingularGlobalSheetOperator_sheetToRaw]
  have hsub := sheetRawLinearIsometry.map_sub
    (partialGlobalSheetOperator N (rectangularGlobalSheetInput s a h))
    (singularGlobalSheetOperator (rectangularGlobalSheetInput s a h))
  change sheetToRaw (_ - _) = sheetToRaw _ - sheetToRaw _ at hsub
  rw [← hsub, norm_sheetToRaw]
  exact norm_partialGlobalSheet_sub_singular_le N s a h

/-- The same raw error bound is uniform over any indexed family with a
common bound on its global row energy. -/
theorem norm_rawConvolution_sub_rawSingular_le_of_energy_le
    {ι : Type*} (s : ι → Finset ℤ) (a : ι → TwoIndex → ℂ)
    (h : ∀ i, Summable (fun y : ℤ => rowL1Mass (s i) (a i) y ^ 2))
    (E : ℝ) (hE : ∀ i, globalRowL1Energy (s i) (a i) ≤ E) (N : ℕ) (i : ι) :
    ‖rawConvolutionOperator 2 (truncatedSheetKernel N)
        (rawRectangularGlobalSheetInput (s i) (a i) (h i)) -
      rawSingularGlobalSheetOperator (rawRectangularGlobalSheetInput (s i) (a i) (h i))‖ ≤
      Real.sqrt E * ‖truncatedSawtoothL2 N - singularSawtoothL2‖ := by
  exact (norm_rawConvolution_sub_rawSingular_le N (s i) (a i) (h i)).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hE i)) (norm_nonneg _))

/-- Pairwise raw-cutoff control at common bounded row energy. This is an
input-family estimate, not operator-norm Cauchy convergence. -/
theorem norm_rawConvolution_sub_rawConvolution_le_of_energy_le
    {ι : Type*} (s : ι → Finset ℤ) (a : ι → TwoIndex → ℂ)
    (h : ∀ i, Summable (fun y : ℤ => rowL1Mass (s i) (a i) y ^ 2))
    (E : ℝ) (hE : ∀ i, globalRowL1Energy (s i) (a i) ≤ E)
    (M N : ℕ) (i : ι) :
    ‖rawConvolutionOperator 2 (truncatedSheetKernel M)
        (rawRectangularGlobalSheetInput (s i) (a i) (h i)) -
      rawConvolutionOperator 2 (truncatedSheetKernel N)
        (rawRectangularGlobalSheetInput (s i) (a i) (h i))‖ ≤
      Real.sqrt E * (‖truncatedSawtoothL2 M - singularSawtoothL2‖ +
        ‖truncatedSawtoothL2 N - singularSawtoothL2‖) := by
  let x := rawRectangularGlobalSheetInput (s i) (a i) (h i)
  let T := rawSingularGlobalSheetOperator x
  change ‖rawConvolutionOperator 2 (truncatedSheetKernel M) x -
    rawConvolutionOperator 2 (truncatedSheetKernel N) x‖ ≤ _
  calc
    ‖rawConvolutionOperator 2 (truncatedSheetKernel M) x -
        rawConvolutionOperator 2 (truncatedSheetKernel N) x‖ =
      ‖(rawConvolutionOperator 2 (truncatedSheetKernel M) x - T) -
        (rawConvolutionOperator 2 (truncatedSheetKernel N) x - T)‖ := by
          congr 1
          abel
    _ ≤ ‖rawConvolutionOperator 2 (truncatedSheetKernel M) x - T‖ +
        ‖rawConvolutionOperator 2 (truncatedSheetKernel N) x - T‖ := norm_sub_le _ _
    _ ≤ Real.sqrt E * ‖truncatedSawtoothL2 M - singularSawtoothL2‖ +
        Real.sqrt E * ‖truncatedSawtoothL2 N - singularSawtoothL2‖ :=
      add_le_add
        (norm_rawConvolution_sub_rawSingular_le_of_energy_le s a h E hE M i)
        (norm_rawConvolution_sub_rawSingular_le_of_energy_le s a h E hE N i)
    _ = Real.sqrt E * (‖truncatedSawtoothL2 M - singularSawtoothL2‖ +
        ‖truncatedSawtoothL2 N - singularSawtoothL2‖) := by ring

/-- **Strong raw approximation on each bounded-row-energy rectangular input.**
The convergence is in genuine counting-measure raw `L²`. -/
theorem tendsto_rawConvolution_rectangularGlobalSheetInput (s : Finset ℤ)
    (a : TwoIndex → ℂ) (h : Summable (fun y : ℤ => rowL1Mass s a y ^ 2)) :
    Tendsto (fun N => rawConvolutionOperator 2 (truncatedSheetKernel N)
      (rawRectangularGlobalSheetInput s a h)) atTop
      (𝓝 (rawSingularGlobalSheetOperator (rawRectangularGlobalSheetInput s a h))) := by
  rw [rawRectangularGlobalSheetInput, rawSingularGlobalSheetOperator_sheetToRaw]
  have hsheet := tendsto_partialGlobalSheet_rectangular s a h
  have hcont := sheetRawLinearIsometryEquiv.toContinuousLinearEquiv.continuous.tendsto
    (singularGlobalSheetOperator (rectangularGlobalSheetInput s a h))
  have hmapped := hcont.comp hsheet
  apply hmapped.congr'
  filter_upwards with N
  exact (sheetToRaw_partialGlobal N (rectangularGlobalSheetInput s a h)).symm

/-- The raw singular value on a supplied rectangular input is an ordinary
finite horizontal sum. This is not a two-dimensional non-summable kernel
series. -/
theorem rawSingularGlobalSheetOperator_apply_rectangular (s : Finset ℤ)
    (a : TwoIndex → ℂ) (h : Summable (fun y : ℤ => rowL1Mass s a y ^ 2))
    (z : TwoIndex) :
    rawSingularGlobalSheetOperator (rawRectangularGlobalSheetInput s a h) z =
      ∑ x ∈ s, (reciprocalKernel (z 0 - x) : ℂ) * a (sheetPoint x (z 1)) := by
  rw [rawRectangularGlobalSheetInput, rawSingularGlobalSheetOperator_sheetToRaw,
    sheetToRaw_apply, singularGlobalSheetOperator_apply, rectangularGlobalSheetInput]
  change reciprocalOperator (sheetRowEquiv.symm
    (sheetRowEquiv (rectangularRowFamily s a h)) (z 1)) (z 0) = _
  rw [sheetRowEquiv.symm_apply_apply]
  exact reciprocalOperator_finiteSupportVector s
    (fun x => a (sheetPoint x (z 1))) (z 0)

end

end DiscreteMikhlin.SingularSheetRawStrongApproximation
