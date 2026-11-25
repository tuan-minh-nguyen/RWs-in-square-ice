import SquareIce.Analysis.RegularFejerOperatorApproximation

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Set

open SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference
open SquareIce.Analysis.RegularFejer
open SquareIce.Analysis.RegularFejerOperator

#check @SquareIce.Analysis.RegularFejerOperator.firstAxisPairKernel
#print axioms SquareIce.Analysis.RegularFejerOperator.firstAxisPairKernel
#check @SquareIce.Analysis.RegularFejerOperator.firstAxisKernel
#print axioms SquareIce.Analysis.RegularFejerOperator.firstAxisKernel
#check @SquareIce.Analysis.RegularFejerOperator.firstAxisKernel_apply
#print axioms SquareIce.Analysis.RegularFejerOperator.firstAxisKernel_apply
#check @SquareIce.Analysis.RegularFejerOperator.summable_firstAxisKernel
#print axioms SquareIce.Analysis.RegularFejerOperator.summable_firstAxisKernel
#check @SquareIce.Analysis.RegularFejerOperator.tsum_norm_firstAxisKernel
#print axioms SquareIce.Analysis.RegularFejerOperator.tsum_norm_firstAxisKernel
#check @SquareIce.Analysis.RegularFejerOperator.norm_rawConvolutionOperator_firstAxis_sub_le
#print axioms SquareIce.Analysis.RegularFejerOperator.norm_rawConvolutionOperator_firstAxis_sub_le
#check @SquareIce.Analysis.RegularFejerOperator.norm_rawConvolutionOperator_regularFejer_firstAxis_sub_le
#print axioms SquareIce.Analysis.RegularFejerOperator.norm_rawConvolutionOperator_regularFejer_firstAxis_sub_le
#check @SquareIce.Analysis.RegularFejerOperator.tendsto_rawConvolutionOperator_regularFejer_firstAxis
#print axioms SquareIce.Analysis.RegularFejerOperator.tendsto_rawConvolutionOperator_regularFejer_firstAxis
#check @SquareIce.Analysis.RegularFejerOperator.norm_phaseSeriesLpOperator_regularFejer_firstAxis_sub_le
#print axioms SquareIce.Analysis.RegularFejerOperator.norm_phaseSeriesLpOperator_regularFejer_firstAxis_sub_le
#check @SquareIce.Analysis.RegularFejerOperator.tendsto_phaseSeriesLpOperator_regularFejer_firstAxis
#print axioms SquareIce.Analysis.RegularFejerOperator.tendsto_phaseSeriesLpOperator_regularFejer_firstAxis

/-- The embedding genuinely uses the zero second fibre and preserves the full
one-dimensional norm, rather than merely bounding a finite cutoff. -/
example {K : ℤ → ℂ} (hK : Summable K) (n : TwoIndex) :
    firstAxisKernel K n = (if n 1 = 0 then K (n 0) else 0) ∧
    Summable (firstAxisKernel K) ∧
    (∑' z : TwoIndex, ‖firstAxisKernel K z‖) = ∑' k : ℤ, ‖K k‖ := by
  exact ⟨firstAxisKernel_apply K n, summable_firstAxisKernel hK,
    tsum_norm_firstAxisKernel hK⟩

/-- Full direct client: the raw and actual phase-series errors and their exact
operator-norm limits use every stated regularity and model hypothesis. -/
example (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : p ≠ 0) {m m₁ m₂ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) :
    (∀ N : ℕ,
      ‖rawConvolutionOperator (p : ℝ≥0∞) (firstAxisKernel (regularFejerKernel m N)) -
        rawConvolutionOperator (p : ℝ≥0∞)
          (firstAxisKernel (DiscreteMikhlin.periodicKernel m))‖ ≤
        secondDerivativeL1Error (regularFejerSymbol m₂ N) m₂ * quadraticTail) ∧
    Tendsto (fun N : ℕ => rawConvolutionOperator (p : ℝ≥0∞)
      (firstAxisKernel (regularFejerKernel m N))) atTop
      (𝓝 (rawConvolutionOperator (p : ℝ≥0∞)
        (firstAxisKernel (DiscreteMikhlin.periodicKernel m)))) ∧
    (∀ N : ℕ,
      ‖phaseSeriesLpOperator D p (firstAxisKernel (regularFejerKernel m N)) -
        phaseSeriesLpOperator D p
          (firstAxisKernel (DiscreteMikhlin.periodicKernel m))‖ ≤
        secondDerivativeL1Error (regularFejerSymbol m₂ N) m₂ * quadraticTail) ∧
    Tendsto (fun N : ℕ =>
      phaseSeriesLpOperator D p (firstAxisKernel (regularFejerKernel m N))) atTop
      (𝓝 (phaseSeriesLpOperator D p
        (firstAxisKernel (DiscreteMikhlin.periodicKernel m)))) := by
  exact ⟨norm_rawConvolutionOperator_regularFejer_firstAxis_sub_le
      (p : ℝ≥0∞) hm hm₁ hder hder₁ hm₂,
    tendsto_rawConvolutionOperator_regularFejer_firstAxis
      (p : ℝ≥0∞) hm hm₁ hder hder₁ hm₂,
    norm_phaseSeriesLpOperator_regularFejer_firstAxis_sub_le
      D p hp hm hm₁ hder hder₁ hm₂,
    tendsto_phaseSeriesLpOperator_regularFejer_firstAxis
      D p hp hm hm₁ hder hder₁ hm₂⟩
