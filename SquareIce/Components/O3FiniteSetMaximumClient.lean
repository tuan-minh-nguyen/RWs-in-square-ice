import SquareIce.Components.O3FiniteSetMaximum

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

namespace SquareIce.ComponentBandBridge.O3FiniteSetMaximum.Client

open SquareIce Components InfiniteVolume Environment
open SquareIce.TorusLimit
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open ActualNormalizedArbitraryBandMoments
open ActualNormalizedSourceEnergy ActualNormalizedHigherBandMoments
open CompatibleO1
open SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

open SquareIce.ComponentBandBridge.O3FiniteSetMaximum

set_option pp.fullNames true
set_option pp.explicit true

#check (@finiteSetMaxSq :
  {α ι : Type*} → (V : Finset ι) → V.Nonempty →
    (X : ι → α → ℝ) → α → ℝ)

#check (@finiteSetMaxSq_nonneg :
  ∀ {α ι : Type*} (V : Finset ι) (hV : V.Nonempty)
    (X : ι → α → ℝ) (ω : α),
    0 ≤ finiteSetMaxSq V hV X ω)

#check (@finiteSetMaxSq_pow_le_sum :
  ∀ {α ι : Type*} (V : Finset ι) (hV : V.Nonempty)
    (X : ι → α → ℝ) (ω : α) (k : ℕ),
    finiteSetMaxSq V hV X ω ^ k ≤ ∑ x ∈ V, X x ω ^ (2*k))

#check (@integral_finiteSetMaxSq_pow_le :
  ∀ {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (V : Finset ι) (hV : V.Nonempty) (X : ι → α → ℝ),
    (∀ x ∈ V, Measurable (X x)) →
    (∀ x ∈ V, ∀ p : ℕ, Integrable (fun ω => X x ω ^ (2*p)) μ) →
    ∀ {k p : ℕ}, k ≤ p → ∀ {A K : ℝ}, 0 ≤ A → 0 < K →
    (V.card : ℝ) ≤ 4^p →
    (∀ x ∈ V, (∫ ω, X x ω ^ (2*p) ∂μ) ≤ A*K^p) →
    (∫ ω, finiteSetMaxSq V hV X ω ^ k ∂μ) ≤ (1+A)*(4*K)^k)

#check (@exists_finiteSetMomentOrder :
  ∀ {ι : Type*} (V : Finset ι) (k : ℕ), 1 ≤ k →
    ∃ p : ℕ, k ≤ p ∧ 1 ≤ p ∧ (V.card : ℝ) ≤ 4^p ∧
      (p : ℝ) ≤ (k : ℝ)+1+Real.logb 2 (2+(V.card : ℝ)))

#check (@exists_intervalFiniteSetMaxSq_pow_bound :
  ∀ (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (_hcross : ActualSameScaleCrossingInterface D E)
    (_S : E3PhysicalComponentSignInput D),
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (R L : ℝ), 1 ≤ R → ∀ (V : Finset Lattice) (hV : V.Nonempty),
      (∫ ω, finiteSetMaxSq V hV
        (fun x => normalizedBandBetween R L
          (intervalCylinder D (actualOddFiniteField D E hradius) R L x) x)
        ω ^ k ∂D.π) ≤
        A*(B*(BandMoments.bandJ R L : ℝ))^k*
          ((k : ℝ)+1+Real.logb 2 (2+(V.card : ℝ)))^(2*k))

#check (@bandJ_le_natural_log_width :
  ∀ {R L : ℝ}, 1 ≤ R → R ≤ L →
    (BandMoments.bandJ R L : ℝ) ≤
      (3+(Real.log 2)⁻¹)*(1+Real.log (L/R)))

end
end SquareIce.ComponentBandBridge.O3FiniteSetMaximum.Client
