import SquareIce.Analysis.O2NativeCelwideSpectral

set_option maxHeartbeats 800000

/-! Normalized-datum downstream client for the native wide-scale budgets. -/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2NativeCelwideSpectralClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2HodgeProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2NativeCelwideSpectral
open SquareIce.Analysis.O2RegularizedCutoff

noncomputable section

/-- At a normalized complex datum, the scalar factors in the comparison-field
mass error cancel exactly; no weaker or rescaled consumer is used. -/
example
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (N A : ℕ) (hI : ∀ n ∈ I, n ≤ N)
    (hs : ∀ n ∈ I, ∀ a ∈ s n, lInfinityDist a 0 ≤ A)
    (hη : ∀ n ∈ I, ∀ a ∈ s n, 0 ≤ η n a)
    (hsum : ∀ n ∈ I, ∑ a ∈ s n, η n a = 1)
    {μ : ℝ} (hμ : 0 < μ) (a b : ℂ)
    (hdatum : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ∃ K : ℝ, 0 < K ∧
      let ψ := regularizedCutoff D (actualOddFiniteField D E hradius) I s η
      let Y := streamCurrent D ψ a b
      let B := (forwardGradient D).range.topologicalClosure.starProjection Y
      ‖B - forwardGradient D
          (walkResolvent D 2 μ ((forwardGradient D).adjoint Y))‖ ^ 2 +
        ‖Y - B - curlGradient D
          (walkResolvent D 2 μ ((curlGradient D).adjoint Y))‖ ^ 2 ≤
        32 * μ * (((2 * (2 ^ N + 2 * A) + 1) ^ 2 : ℕ) : ℝ) *
          ((I.card : ℝ) * K) := by
  obtain ⟨K, hKpos, h⟩ :=
    exists_native_regularizedCutoff_projectionErrors D E hradius hcross S I s η N A
      hI hs hη hsum hμ a b
  refine ⟨K, hKpos, ?_⟩
  dsimp only at h ⊢
  rwa [hdatum, mul_one] at h

/-- The normalized client also pins the literal transverse-sandwich theorem;
its lower term is the same nonperiodic Dirichlet-symbol integral. -/
example
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (N A : ℕ) (hI : ∀ n ∈ I, n ≤ N)
    (hs : ∀ n ∈ I, ∀ a ∈ s n, lInfinityDist a 0 ≤ A)
    (hη : ∀ n ∈ I, ∀ a ∈ s n, 0 ≤ η n a)
    (hsum : ∀ n ∈ I, ∑ a ∈ s n, η n a = 1) :=
  exists_native_regularizedCutoff_transverseSandwich D E hradius hcross S I s η N A
    hI hs hη hsum

end

end SquareIce.Analysis.O2NativeCelwideSpectralClient
