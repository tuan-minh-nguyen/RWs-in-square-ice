import SquareIce.Analysis.RegularFejerRawApproximation
import SquareIce.InfiniteVolume.PhaseNormClosureTransference

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Operator approximation by regular one-frequency Fejér kernels

A one-frequency kernel is embedded on the first coordinate axis of `TwoIndex`.
The embedding preserves summability and the `ℓ¹` norm exactly.  Consequently
the regular Fejér kernel error controls the genuine raw convolution operator
norm, and then the existing phase-series operator norm on the same supplied
stationary model.  The limiting kernel is summable throughout this module.
No assertion is made about the nonsummable reciprocal kernel or its sawtooth.
-/

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Set

namespace SquareIce.Analysis.RegularFejerOperator

open SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference
open SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedL2
open SquareIce.InfiniteVolume.PhaseAugmented.NormClosureTransference
open SquareIce.Analysis.RegularFejer

noncomputable section

/-- Pair form of the first-coordinate axis embedding of a one-frequency
kernel.  The second fibre is the literal zero fibre, not a periodization. -/
def firstAxisPairKernel (K : ℤ → ℂ) : ℤ × ℤ → ℂ :=
  fun z => if z.2 = 0 then K z.1 else 0

/-- The one-frequency kernel supported on `{(n,0)}` in the native `TwoIndex`
carrier, transported by the canonical pair equivalence. -/
def firstAxisKernel (K : ℤ → ℂ) : TwoIndex → ℂ :=
  firstAxisPairKernel K ∘ finTwoArrowEquiv ℤ

/-- Coordinate formula for the first-axis embedding. -/
theorem firstAxisKernel_apply (K : ℤ → ℂ) (n : TwoIndex) :
    firstAxisKernel K n = if n 1 = 0 then K (n 0) else 0 := rfl

private lemma tsum_norm_firstAxisPairKernel_fibre (K : ℤ → ℂ) (x : ℤ) :
    (∑' y : ℤ, ‖firstAxisPairKernel K (x, y)‖) = ‖K x‖ := by
  calc
    (∑' y : ℤ, ‖firstAxisPairKernel K (x, y)‖) =
        ∑' y : ℤ, if y = 0 then ‖K x‖ else 0 := by
      apply tsum_congr
      intro y
      by_cases hy : y = 0 <;> simp [firstAxisPairKernel, hy]
    _ = ‖K x‖ := by simp

private lemma summable_firstAxisPairKernel {K : ℤ → ℂ} (hK : Summable K) :
    Summable (firstAxisPairKernel K) := by
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  constructor
  · intro x
    apply summable_of_ne_finset_zero (s := {0})
    intro y hy
    simp only [Finset.mem_singleton] at hy
    simp [firstAxisPairKernel, hy]
  · have heq : (fun x : ℤ => ∑' y : ℤ, ‖firstAxisPairKernel K (x, y)‖) =
        (fun x => ‖K x‖) := by
      funext x
      exact tsum_norm_firstAxisPairKernel_fibre K x
    rw [heq]
    exact hK.norm

/-- Summability is preserved exactly by the axis embedding. -/
theorem summable_firstAxisKernel {K : ℤ → ℂ} (hK : Summable K) :
    Summable (firstAxisKernel K) := by
  exact (finTwoArrowEquiv ℤ).summable_iff.mpr (summable_firstAxisPairKernel hK)

private lemma tsum_norm_firstAxisPairKernel {K : ℤ → ℂ} (hK : Summable K) :
    (∑' z : ℤ × ℤ, ‖firstAxisPairKernel K z‖) = ∑' n : ℤ, ‖K n‖ := by
  calc
    (∑' z : ℤ × ℤ, ‖firstAxisPairKernel K z‖) =
        ∑' x : ℤ, ∑' y : ℤ, ‖firstAxisPairKernel K (x, y)‖ :=
      (summable_firstAxisPairKernel hK).norm.tsum_prod
    _ = ∑' n : ℤ, ‖K n‖ := by
      apply tsum_congr
      intro x
      exact tsum_norm_firstAxisPairKernel_fibre K x

/-- The complete two-index `ℓ¹` mass on the first axis is exactly the original
one-frequency mass; no extra fibre factor occurs. -/
theorem tsum_norm_firstAxisKernel {K : ℤ → ℂ} (hK : Summable K) :
    (∑' z : TwoIndex, ‖firstAxisKernel K z‖) = ∑' n : ℤ, ‖K n‖ := by
  calc
    (∑' z : TwoIndex, ‖firstAxisKernel K z‖) =
        ∑' w : ℤ × ℤ, ‖firstAxisPairKernel K w‖ :=
      (finTwoArrowEquiv ℤ).tsum_eq (fun w => ‖firstAxisPairKernel K w‖)
    _ = ∑' n : ℤ, ‖K n‖ := tsum_norm_firstAxisPairKernel hK

private lemma firstAxisKernel_sub (K L : ℤ → ℂ) :
    firstAxisKernel K - firstAxisKernel L = firstAxisKernel (K - L) := by
  funext n
  by_cases hn : n 1 = 0 <;> simp [firstAxisKernel_apply, hn]

private lemma rawConvolutionOperator_sub' (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K L : TwoIndex → ℂ} (hK : Summable K) (hL : Summable L) :
    rawConvolutionOperator p (K - L) =
      rawConvolutionOperator p K - rawConvolutionOperator p L := by
  unfold rawConvolutionOperator
  rw [← (summable_rawConvolutionOperator_terms p hK).tsum_sub
    (summable_rawConvolutionOperator_terms p hL)]
  apply tsum_congr
  intro z
  exact sub_smul (K z) (L z) _

/-- Exact raw operator-norm control by the one-frequency coefficient error. -/
theorem norm_rawConvolutionOperator_firstAxis_sub_le
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {K L : ℤ → ℂ}
    (hK : Summable K) (hL : Summable L) :
    ‖rawConvolutionOperator p (firstAxisKernel K) -
      rawConvolutionOperator p (firstAxisKernel L)‖ ≤
        ∑' n : ℤ, ‖K n - L n‖ := by
  rw [← rawConvolutionOperator_sub' p (summable_firstAxisKernel hK)
    (summable_firstAxisKernel hL), firstAxisKernel_sub]
  exact (norm_rawConvolutionOperator_le p (summable_firstAxisKernel (hK.sub hL))).trans_eq
    (tsum_norm_firstAxisKernel (hK.sub hL))

/-- The second-derivative Fejér majorant bounds the actual raw convolution
operator norm on every counting-measure `Lᵖ`, for `1 ≤ p`. -/
theorem norm_rawConvolutionOperator_regularFejer_firstAxis_sub_le
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {m m₁ m₂ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) (N : ℕ) :
    ‖rawConvolutionOperator p (firstAxisKernel (regularFejerKernel m N)) -
      rawConvolutionOperator p (firstAxisKernel (DiscreteMikhlin.periodicKernel m))‖ ≤
        secondDerivativeL1Error (regularFejerSymbol m₂ N) m₂ * quadraticTail := by
  have hK : Summable (DiscreteMikhlin.periodicKernel m) :=
    DiscreteMikhlin.summable_periodicKernel hm hm₁ hder hder₁ hm₂
  exact (norm_rawConvolutionOperator_firstAxis_sub_le p
    (summable_regularFejerKernel m N) hK).trans
      (tsum_norm_regularFejerKernel_sub_le hm hm₁ hder hder₁ hm₂ N)

/-- The regular Fejér raw convolution operators converge in genuine operator
norm to the raw convolution by the summable limiting periodic kernel. -/
theorem tendsto_rawConvolutionOperator_regularFejer_firstAxis
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {m m₁ m₂ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) :
    Tendsto (fun N : ℕ =>
      rawConvolutionOperator p (firstAxisKernel (regularFejerKernel m N))) atTop
      (𝓝 (rawConvolutionOperator p
        (firstAxisKernel (DiscreteMikhlin.periodicKernel m)))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun N => norm_nonneg _)
    (norm_rawConvolutionOperator_regularFejer_firstAxis_sub_le
      p hm hm₁ hder hder₁ hm₂)
  have hD := (tendsto_secondDerivativeL1Error_regularFejerSymbol
    hm₁ hder₁ hm₂).mul_const quadraticTail
  simpa using hD

private lemma phaseSeriesLpOperator_sub' (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {K L : TwoIndex → ℂ}
    (hK : Summable K) (hL : Summable L) :
    phaseSeriesLpOperator D p (K - L) =
      phaseSeriesLpOperator D p K - phaseSeriesLpOperator D p L := by
  unfold phaseSeriesLpOperator
  rw [← (summable_phaseLp_terms D p hK).tsum_sub
    (summable_phaseLp_terms D p hL)]
  apply tsum_congr
  intro z
  exact sub_smul (rawReflect K z) (rawReflect L z) _

private lemma norm_phaseSeriesLpOperator_firstAxis_sub_le_raw
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : p ≠ 0) {K L : ℤ → ℂ} (hK : Summable K) (hL : Summable L) :
    ‖phaseSeriesLpOperator D p (firstAxisKernel K) -
      phaseSeriesLpOperator D p (firstAxisKernel L)‖ ≤
        ∑' n : ℤ, ‖K n - L n‖ := by
  have hraw : ‖phaseSeriesLpOperator D p (firstAxisKernel K) -
      phaseSeriesLpOperator D p (firstAxisKernel L)‖ ≤
      ‖rawConvolutionOperator (p : ℝ≥0∞) (firstAxisKernel K) -
        rawConvolutionOperator (p : ℝ≥0∞) (firstAxisKernel L)‖ := by
    rw [← phaseSeriesLpOperator_sub' D p (summable_firstAxisKernel hK)
      (summable_firstAxisKernel hL),
      ← rawConvolutionOperator_sub' (p : ℝ≥0∞) (summable_firstAxisKernel hK)
        (summable_firstAxisKernel hL)]
    exact norm_phaseSeriesLpOperator_le_rawConvolutionOperator D p hp
      ((summable_firstAxisKernel hK).sub (summable_firstAxisKernel hL))
  exact hraw.trans (norm_rawConvolutionOperator_firstAxis_sub_le
    (p : ℝ≥0∞) hK hL)

/-- The same explicit coefficient majorant controls the norm of the actual
phase-series operator on the supplied stationary model. -/
theorem norm_phaseSeriesLpOperator_regularFejer_firstAxis_sub_le
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : p ≠ 0) {m m₁ m₂ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) (N : ℕ) :
    ‖phaseSeriesLpOperator D p (firstAxisKernel (regularFejerKernel m N)) -
      phaseSeriesLpOperator D p
        (firstAxisKernel (DiscreteMikhlin.periodicKernel m))‖ ≤
      secondDerivativeL1Error (regularFejerSymbol m₂ N) m₂ * quadraticTail := by
  have hK : Summable (DiscreteMikhlin.periodicKernel m) :=
    DiscreteMikhlin.summable_periodicKernel hm hm₁ hder hder₁ hm₂
  exact (norm_phaseSeriesLpOperator_firstAxis_sub_le_raw D p hp
    (summable_regularFejerKernel m N) hK).trans
      (tsum_norm_regularFejerKernel_sub_le hm hm₁ hder hder₁ hm₂ N)

/-- Operator-norm convergence for the actual phase-series action.  Its limit is
explicitly the phase-series operator of the same axis-embedded limiting kernel. -/
theorem tendsto_phaseSeriesLpOperator_regularFejer_firstAxis
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : p ≠ 0) {m m₁ m₂ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) :
    Tendsto (fun N : ℕ =>
      phaseSeriesLpOperator D p (firstAxisKernel (regularFejerKernel m N))) atTop
      (𝓝 (phaseSeriesLpOperator D p
        (firstAxisKernel (DiscreteMikhlin.periodicKernel m)))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun N => norm_nonneg _)
    (norm_phaseSeriesLpOperator_regularFejer_firstAxis_sub_le
      D p hp hm hm₁ hder hder₁ hm₂)
  have hD := (tendsto_secondDerivativeL1Error_regularFejerSymbol
    hm₁ hder₁ hm₂).mul_const quadraticTail
  simpa using hD

end

end SquareIce.Analysis.RegularFejerOperator
