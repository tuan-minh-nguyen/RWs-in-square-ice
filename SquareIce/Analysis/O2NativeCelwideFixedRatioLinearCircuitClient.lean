import SquareIce.Analysis.O2NativeCelwideFixedRatioLinearClient
import SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment

/-!
# Circuit-fed native fixed-ratio transverse estimates

The represented full-plane DKKLM input and m1's literal unaveraged shell
second-moment certificate feed the constructed-window client.  No shell
probability, second-moment, or large-window hypothesis is added here.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2NativeCelwideFixedRatioLinearCircuitClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2NativeCelwideLogAssembly
open SquareIce.Analysis.O2NativeCelwideRegularizationBudget
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
open SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment
open SquareIce.Analysis.O2NativeCelwideFixedRatioLinearClient

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Concrete represented-law client.  The lower constant is literally
`4*P.mass.toReal^2`; its strict positivity is proved from the represented
full-plane circuit input. -/
theorem represented_fixedRatio_transverse_linear_wide_client
    {D : StationaryModel} {H : EvenHeightRepresentation}
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (P : RepresentedUniformDKKLMCircuitInput H D)
    (a N₀ n : ℕ)
    (hN₀ : ∀ k ≥ N₀, 1 ≤ averagingRadius a k)
    (hn₀ : N₀ ≤ n) (hn : 5 ≤ n) (hβ : 10 < E.beta) :
    ∃ m : ℕ, n ≤ m ∧
      let hfinite := actualOddFiniteField D E hradius
      let V := regularizedCutoff D hfinite (Finset.Ico n m)
        (explicitSupport a) (explicitWeights a)
      let T := ‖(forwardGradient D).range.topologicalClosure.starProjection
          (streamCurrentOne D V)‖ ^ 2 +
        ‖(forwardGradient D).range.topologicalClosure.starProjection
          (streamCurrentTwo D V)‖ ^ 2
      let L := Real.log (dyadicScale m / dyadicScale n)
      ∃ K : ℝ, 0 < K ∧
        ((4 * P.mass.toReal ^ 2) / (2 * Real.log 128)) * L ≤ T / 2 ∧
        T / 2 ≤ (2 * K / Real.log 2) * L := by
  have hc : 0 < 4 * P.mass.toReal ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (represented_mass_toReal_pos P 0))
  apply exists_native_fixedRatio_transverse_linear_wide_client
    D E hradius hcross S a N₀ n hN₀ hn₀ hβ
    (4 * P.mass.toReal ^ 2) hc
  intro m _hm
  exact (represented_fixedRatio_unaveraged_shell_certificate
    E hradius S H P n ((m - n) / 7) hn).2

/-- The actual normalized full-plane law is the normalized specialization of
the represented client, with no ordered-orientation invariance assumption. -/
theorem actual_fixedRatio_transverse_linear_wide_client
    {D : StationaryModel}
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (P : ActualUniformDKKLMCircuitInput D)
    (a N₀ n : ℕ)
    (hN₀ : ∀ k ≥ N₀, 1 ≤ averagingRadius a k)
    (hn₀ : N₀ ≤ n) (hn : 5 ≤ n) (hβ : 10 < E.beta) :
    ∃ m : ℕ, n ≤ m ∧
      let hfinite := actualOddFiniteField D E hradius
      let V := regularizedCutoff D hfinite (Finset.Ico n m)
        (explicitSupport a) (explicitWeights a)
      let T := ‖(forwardGradient D).range.topologicalClosure.starProjection
          (streamCurrentOne D V)‖ ^ 2 +
        ‖(forwardGradient D).range.topologicalClosure.starProjection
          (streamCurrentTwo D V)‖ ^ 2
      let L := Real.log (dyadicScale m / dyadicScale n)
      ∃ K : ℝ, 0 < K ∧
        ((4 * P.mass.toReal ^ 2) / (2 * Real.log 128)) * L ≤ T / 2 ∧
        T / 2 ≤ (2 * K / Real.log 2) * L := by
  exact represented_fixedRatio_transverse_linear_wide_client
    (H := normalizedHeightRepresentation) E hradius hcross S P.toRepresented
    a N₀ n hN₀ hn₀ hn hβ

/-- Fully normalized eventual actual-law client.  The theorem constructs the
averaging-radius threshold itself and combines it with m1's scale threshold
`5`; only the actual full-plane DKKLM input and `10 < E.beta` remain, beyond
the existing native model/coherence interfaces and the averaging parameter. -/
theorem actual_fixedRatio_transverse_linear_wide_eventual_client
    {D : StationaryModel}
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (P : ActualUniformDKKLMCircuitInput D)
    (a : ℕ) (hβ : 10 < E.beta) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ m : ℕ, n ≤ m ∧
      let hfinite := actualOddFiniteField D E hradius
      let V := regularizedCutoff D hfinite (Finset.Ico n m)
        (explicitSupport a) (explicitWeights a)
      let T := ‖(forwardGradient D).range.topologicalClosure.starProjection
          (streamCurrentOne D V)‖ ^ 2 +
        ‖(forwardGradient D).range.topologicalClosure.starProjection
          (streamCurrentTwo D V)‖ ^ 2
      let L := Real.log (dyadicScale m / dyadicScale n)
      ∃ K : ℝ, 0 < K ∧
        ((4 * P.mass.toReal ^ 2) / (2 * Real.log 128)) * L ≤ T / 2 ∧
        T / 2 ≤ (2 * K / Real.log 2) * L := by
  obtain ⟨N₀, hN₀⟩ := eventually_averagingRadius_ge_one a
  refine ⟨max N₀ 5, fun n hn => ?_⟩
  exact actual_fixedRatio_transverse_linear_wide_client
    E hradius hcross S P a N₀ n hN₀
    (le_trans (Nat.le_max_left N₀ 5) hn)
    (le_trans (Nat.le_max_right N₀ 5) hn) hβ

end

end SquareIce.Analysis.O2NativeCelwideFixedRatioLinearCircuitClient
