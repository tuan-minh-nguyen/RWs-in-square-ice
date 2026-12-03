import SquareIce.Analysis.O2CelwideVariance

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

/-!
# Projection-free angular client of `lem:celwide.variance`

This is the actual scalar client for the later trial-field argument.  It
consumes the fixed-ratio spectral theorem and states the conclusion entirely
as an angular Fourier multiplier integral of the literal manuscript core.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2CelwideVarianceClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.Analysis.O2ActualSpectralExistence
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open SquareIce.Analysis.NonperiodicWalkEnergy
open SquareIce.Analysis.O2NativeCelwideLogAssembly
open SquareIce.Analysis.O2NativeCelwideRegularizationBudget
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
open SquareIce.Analysis.O2CelwideVariance

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Downstream angular form: no orthogonal projection occurs in the target.
The only field is the exact sum `sum_{j=n}^{m-1} bar psi_j`; its covariance is
signed and real, and `V` is exactly half the angular transverse integral. -/
theorem actual_celwide_variance_angular_client
    {D : StationaryModel}
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (P : ActualUniformDKKLMCircuitInput D)
    (a s d : ℕ) (hβ : 10 < E.beta) :
    ∃ K : ℝ, 0 < K ∧ 0 < 2 * K / Real.log 2 ∧
      0 < (4 * P.mass.toReal ^ 2) / (4 * Real.log 128) ∧
      ∃ N₀ : ℕ, ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ n ≥ N₀, ∀ m ≥ n, ∀ q R' ℓ : ℝ,
        2 ≤ q → 0 < R' → 0 < ℓ →
        q ^ s ≤ R' / ℓ → R' / ℓ < 2 * q ^ s →
        ℓ / (2 * q ^ d) ≤ dyadicScale (m + 1) → dyadicScale (m + 1) ≤ ℓ / q ^ d →
        M₀ * Real.log q ≤ Real.log (R' / dyadicScale (n + 1)) →
        let V := manuscriptCore D (actualOddFiniteField D E hradius) a n m
        ∃ ν : Measure Torus, IsFiniteMeasure ν ∧ ν {0} = 0 ∧
          (∀ z : Lattice,
            (∫ θ, angularCharacter z θ ∂Measure.map angularRepresentative ν) =
              ((re ⟪V, translateLp D 2 z V⟫_ℂ : ℝ) : ℂ)) ∧
          ((4 * P.mass.toReal ^ 2) / (4 * Real.log 128)) *
              Real.log (R' / dyadicScale (n + 1)) ≤
            (∫ θ, angularTransverse θ ∂Measure.map angularRepresentative ν) / 2 ∧
            (∫ θ, angularTransverse θ ∂Measure.map angularRepresentative ν) / 2 ≤
              (2 * K / Real.log 2) * Real.log (R' / dyadicScale (n + 1)) := by
  obtain ⟨K, hK, hCK, hc0, N₀, M₀, hM₀, hmain⟩ :=
    actual_celwide_variance_real_client E hradius hcross S P a s d hβ
  refine ⟨K, hK, hCK, hc0, N₀, M₀, hM₀, ?_⟩
  intro n hn m hnm q R' ℓ hq hR' hℓ houterLo houterHi hcoreLo hcoreHi hwide
  dsimp only
  obtain ⟨ν, hνfin, hzero, hchar, _htrace, _hdensity, _hbounds, hlo, hhi⟩ :=
    hmain n hn m hnm q R' ℓ hq hR' hℓ houterLo houterHi hcoreLo hcoreHi hwide
  have hang (z : Lattice) :
      (∫ θ, angularCharacter z θ ∂Measure.map angularRepresentative ν) =
        ((re ⟪manuscriptCore D (actualOddFiniteField D E hradius) a n m,
          translateLp D 2 z
            (manuscriptCore D (actualOddFiniteField D E hradius) a n m)⟫_ℂ : ℝ) : ℂ) :=
    (integral_angularCharacter_map ν z).trans (hchar z)
  refine ⟨ν, hνfin, hzero, hang, ?_, ?_⟩
  · rw [← celwideDeterministicV_eq_angular]
    exact hlo
  · rw [← celwideDeterministicV_eq_angular]
    exact hhi

end

end SquareIce.Analysis.O2CelwideVarianceClient
