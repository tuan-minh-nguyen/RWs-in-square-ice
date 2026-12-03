import SquareIce.Analysis.O2NativeCelwideRegularizationBudget

/-!
# Direct native consumer of the actual regularization/error budgets

This is the explicit-kernel consumer of
`O2NativeCelwideLogAssemblyClient`.  The only remaining statistical input is
the unaveraged fixed-ratio shell lower bound.  The squared defect and the
combined Dirichlet/regularization budget are proved here, not assumed.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2NativeCelwideRegularizationBudgetClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open SquareIce.Analysis.O2NativeCelwideSpectral
open SquareIce.Analysis.O2NativeCelwideVariance
open SquareIce.Analysis.O2NativeCelwideLogAssembly
open SquareIce.Analysis.O2NativeCelwideLogAssemblyClient
open SquareIce.Analysis.O2NativeCelwideRegularizationBudget
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2DyadicSummation
open SquareIce.Analysis.NonperiodicWalkEnergy

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Direct explicit-averaging consumer.  The regularization-radius condition
is only the normalization prerequisite for the prescribed explicit weights.
Neither `δ` nor the combined error estimate is a premise. -/
theorem exists_native_fixedRatio_transverse_linear_explicit_client
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (a n m : ℕ) (hnm : n ≤ m) (hβ : 10 < E.beta)
    (hr : ∀ k ∈ Finset.Ico n m, 1 ≤ averagingRadius a k)
    (c : ℝ) (hc : 0 < c)
    (hshell : ∀ j < (m - n) / 7, c ≤
      ‖∑ k ∈ fixedRatioBlock n j,
        dyadicObservable D (actualOddFiniteField D E hradius) k‖ ^ 2) :
    let hfinite := actualOddFiniteField D E hradius
    let U := ∑ k ∈ Finset.Ico n m, dyadicObservable D hfinite k
    let V := regularizedCutoff D hfinite (Finset.Ico n m)
      (explicitSupport a) (explicitWeights a)
    let P := ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentOne D V)‖ ^ 2 +
      ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentTwo D V)‖ ^ 2
    let L := Real.log (dyadicScale m / dyadicScale n)
    let δ := regularizationDefectConstant E.beta
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ K : ℝ, 0 < K ∧ ∃ ν : Measure Torus,
      IsFiniteMeasure ν ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) =
        ⟪V, translateLp D 2 z V⟫_ℂ) ∧
      ‖U - V‖ ^ 2 ≤ δ ∧
      4 * ‖V‖ ^ 2 - (∫ x, lambda x ∂ν) / 2 ≤ P ∧
      (c / Real.log 128 * L - c) - 2 * δ -
        (∫ x, lambda x ∂ν) / 4 ≤ P / 2 ∧
      P / 2 ≤ (2 * K / Real.log 2) * L ∧
      2 * δ + (∫ x, lambda x ∂ν) / 4 ≤
        combinedErrorConstant E.beta K₀ a ∧
      (2 * (c + combinedErrorConstant E.beta K₀ a) ≤
        (c / Real.log 128) * L →
        (c / (2 * Real.log 128)) * L ≤ P / 2) := by
  dsimp only
  let hfinite := actualOddFiniteField D E hradius
  let U := ∑ k ∈ Finset.Ico n m, dyadicObservable D hfinite k
  let V := regularizedCutoff D hfinite (Finset.Ico n m)
    (explicitSupport a) (explicitWeights a)
  let P := ‖(forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentOne D V)‖ ^ 2 +
    ‖(forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentTwo D V)‖ ^ 2
  let L := Real.log (dyadicScale m / dyadicScale n)
  let δ := regularizationDefectConstant E.beta
  let A := (Finset.Ico n m).sup (fun k => ⌊averagingRadius a k⌋₊)
  have hI : ∀ k ∈ Finset.Ico n m, k ≤ m := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    omega
  have hs : ∀ k ∈ Finset.Ico n m, ∀ z ∈ explicitSupport a k,
      lInfinityDist z 0 ≤ A := by
    intro k hk z hz
    apply (lInfinityDist_mem_explicitSupport_le a k z hz).trans
    exact_mod_cast (Finset.le_sup (f := fun k => ⌊averagingRadius a k⌋₊) hk)
  have hη : ∀ k ∈ Finset.Ico n m, ∀ z ∈ explicitSupport a k,
      0 ≤ explicitWeights a k z := by
    intro k hk
    exact explicitWeights_nonneg_of_radius a k (hr k hk)
  have hsum : ∀ k ∈ Finset.Ico n m,
      ∑ z ∈ explicitSupport a k, explicitWeights a k z = 1 := by
    intro k hk
    exact sum_explicitWeights_of_radius a k (hr k hk)
  obtain ⟨K₀, hK₀, hmoment⟩ := exists_native_dyadic_secondMoment_bound
    D E hradius hcross S
  have hclose : ‖U - V‖ ^ 2 ≤ δ := by
    exact unaveraged_regularized_sq_defect_le D E hradius hβ
      (Finset.Ico n m) (explicitSupport a) (explicitWeights a) hη hsum
  obtain ⟨K, hK, ν, hνfin, hchar, hlow, hloglower, hlogupper, habsorb⟩ :=
    exists_native_fixedRatio_transverse_linear_client D E hradius hcross S
      n m m A hnm (explicitSupport a) (explicitWeights a)
      hI hs hη hsum c δ hc hshell hclose
  let _ : IsFiniteMeasure ν := hνfin
  have hdir : (∫ x, lambda x ∂ν) ≤ dirichletBoundConstant K₀ a := by
    exact integral_lambda_regularizedCutoff_le D hfinite a (Finset.Ico n m)
      hr (fun k _hk => hmoment k) ν hchar
  have hbudget : 2 * δ + (∫ x, lambda x ∂ν) / 4 ≤
      combinedErrorConstant E.beta K₀ a := by
    unfold combinedErrorConstant
    linarith
  refine ⟨K₀, hK₀, K, hK, ν, hνfin, hchar, hclose, hlow,
    hloglower, hlogupper, hbudget, ?_⟩
  intro hlarge
  exact habsorb hbudget hlarge

/-- Eventual-radius adapter: only bands at or after the explicit normalization
threshold enter the consumer. -/
theorem exists_native_fixedRatio_transverse_linear_eventual_explicit_client
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (a N₀ n m : ℕ) (hN₀ : ∀ k ≥ N₀, 1 ≤ averagingRadius a k)
    (hn₀ : N₀ ≤ n) (hnm : n ≤ m) (hβ : 10 < E.beta)
    (c : ℝ) (hc : 0 < c)
    (hshell : ∀ j < (m - n) / 7, c ≤
      ‖∑ k ∈ fixedRatioBlock n j,
        dyadicObservable D (actualOddFiniteField D E hradius) k‖ ^ 2) :
    let hfinite := actualOddFiniteField D E hradius
    let U := ∑ k ∈ Finset.Ico n m, dyadicObservable D hfinite k
    let V := regularizedCutoff D hfinite (Finset.Ico n m)
      (explicitSupport a) (explicitWeights a)
    let P := ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentOne D V)‖ ^ 2 +
      ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentTwo D V)‖ ^ 2
    let L := Real.log (dyadicScale m / dyadicScale n)
    let δ := regularizationDefectConstant E.beta
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ K : ℝ, 0 < K ∧ ∃ ν : Measure Torus,
      IsFiniteMeasure ν ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) =
        ⟪V, translateLp D 2 z V⟫_ℂ) ∧
      ‖U - V‖ ^ 2 ≤ δ ∧
      4 * ‖V‖ ^ 2 - (∫ x, lambda x ∂ν) / 2 ≤ P ∧
      (c / Real.log 128 * L - c) - 2 * δ -
        (∫ x, lambda x ∂ν) / 4 ≤ P / 2 ∧
      P / 2 ≤ (2 * K / Real.log 2) * L ∧
      2 * δ + (∫ x, lambda x ∂ν) / 4 ≤
        combinedErrorConstant E.beta K₀ a ∧
      (2 * (c + combinedErrorConstant E.beta K₀ a) ≤
        (c / Real.log 128) * L →
        (c / (2 * Real.log 128)) * L ≤ P / 2) := by
  apply exists_native_fixedRatio_transverse_linear_explicit_client
    D E hradius hcross S a n m hnm hβ _ c hc hshell
  intro k hk
  simp only [Finset.mem_Ico] at hk
  exact hN₀ k (hn₀.trans hk.1)

end

end SquareIce.Analysis.O2NativeCelwideRegularizationBudgetClient
