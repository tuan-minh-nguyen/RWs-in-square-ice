import SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment
import SquareIce.Analysis.O2NativeCelwideRegularizationBudgetClient

set_option autoImplicit false
set_option warningAsError true

/-!
# Downstream client of the positive ratio-128 shell certificate

This file checks the exact explicit regularization consumer with the shell
bound supplied rather than assumed.  It deliberately retains the large-window
implication and the explicit-radius normalization.  It makes no final
`celwide.variance` or main-theorem claim.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment.Client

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
open SquareIce.Analysis.O2NativeCelwideRegularizationBudgetClient
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2DyadicSummation
open SquareIce.Analysis.NonperiodicWalkEnergy
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
open SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment

noncomputable section

/-- Exact downstream consumer: the represented DKKLM input supplies the
unaveraged shell bound and its positive constant `4*c²`. -/
theorem represented_fixedRatio_transverse_linear_explicit_shell_client
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (H : EvenHeightRepresentation) (P : RepresentedUniformDKKLMCircuitInput H D)
    (a n m : ℕ) (hn : 5 ≤ n) (hnm : n ≤ m) (hβ : 10 < E.beta)
    (hr : ∀ k ∈ Finset.Ico n m, 1 ≤ averagingRadius a k) :
    let hfinite := actualOddFiniteField D E hradius
    let U := ∑ k ∈ Finset.Ico n m, dyadicObservable D hfinite k
    let V := regularizedCutoff D hfinite (Finset.Ico n m)
      (explicitSupport a) (explicitWeights a)
    let Ptrans := ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentOne D V)‖ ^ 2 +
      ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentTwo D V)‖ ^ 2
    let L := Real.log (dyadicScale m / dyadicScale n)
    let δ := regularizationDefectConstant E.beta
    let c := 4 * P.mass.toReal ^ 2
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ K : ℝ, 0 < K ∧ ∃ ν : Measure Torus,
      IsFiniteMeasure ν ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) =
        ⟪V, translateLp D 2 z V⟫_ℂ) ∧
      ‖U - V‖ ^ 2 ≤ δ ∧
      4 * ‖V‖ ^ 2 - (∫ x, lambda x ∂ν) / 2 ≤ Ptrans ∧
      (c / Real.log 128 * L - c) - 2 * δ -
        (∫ x, lambda x ∂ν) / 4 ≤ Ptrans / 2 ∧
      Ptrans / 2 ≤ (2 * K / Real.log 2) * L ∧
      2 * δ + (∫ x, lambda x ∂ν) / 4 ≤
        combinedErrorConstant E.beta K₀ a ∧
      (2 * (c + combinedErrorConstant E.beta K₀ a) ≤
        (c / Real.log 128) * L →
        (c / (2 * Real.log 128)) * L ≤ Ptrans / 2) := by
  dsimp only
  let c := 4 * P.mass.toReal ^ 2
  obtain ⟨hc, hshell⟩ := represented_fixedRatio_unaveraged_shell_certificate
    E hradius S H P n ((m - n) / 7) hn
  exact exists_native_fixedRatio_transverse_linear_explicit_client
    D E hradius hcross S a n m hnm hβ hr c hc hshell

#check @represented_fixedRatio_unaveraged_shell_certificate
#check @actual_fixedRatio_unaveraged_shell_certificate
#check @actual_fixedRatio_pos_at_ratio128Scale
#check @exists_native_fixedRatio_transverse_linear_explicit_client
#check @exists_native_fixedRatio_transverse_linear_eventual_explicit_client

end

end SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment.Client
