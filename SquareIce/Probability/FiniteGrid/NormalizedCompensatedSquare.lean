/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.FiniteGrid.CompensatedSquare

set_option maxHeartbeats 1000000

/-!
# Doob compensation of the actual normalized grid observation

The generic conditional-square theorem is instantiated with the literal real
observation of the corrected continuous square-ice path sampled at `s + n δ`.
Its one-step conditional variance is also expressed using the literal
`realizedCorrectedVectorIncrement`.  All results are for one fixed finite grid;
no mesh limit or continuous-time bracket is constructed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableCandidate

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableConvergence
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

/-- The conditional square of the literal corrected-path increment on one
actual grid step is the conditional increment of the squared real observation.
The formula uses the independent quenched law and the sampled joint natural
filtration; no further hypothesis on the scale `a` or grid parameters is used. -/
theorem condExp_normalizedContinuousWindowGridRealPath_realizedIncrement_sq
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) (n : ℕ) :
    (independentQuenchedLaw ω start)[fun z =>
        (L ((a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start
          (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z i)) ^ 2 |
      correctedGridFiltration F ω start s δ n] =ᵐ[independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[fun z =>
        (normalizedContinuousWindowGridRealPath a L i F ω start s δ (n + 1) z) ^ 2 -
          (normalizedContinuousWindowGridRealPath a L i F ω start s δ n z) ^ 2 |
      correctedGridFiltration F ω start s δ n] := by
  have hstep :
      (fun z => (normalizedContinuousWindowGridRealPath a L i F ω start s δ
          (n + 1) z - normalizedContinuousWindowGridRealPath a L i F ω start s δ n z) ^ 2) =
        (fun z => (L ((a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start
          (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z i)) ^ 2) := by
    funext z
    rw [normalizedContinuousWindowGridRealPath_sub]
  rw [← hstep]
  exact condExp_increment_sq
    (martingale_normalizedContinuousWindowGridRealPath a L i F ω start s δ)
    (memLp_normalizedContinuousWindowGridRealPath_two a L i F ω start s δ) n

/-- On the actual normalized grid real path, the native cumulative conditional
increment-square sum is the Doob predictable part of its square. -/
theorem normalizedContinuousWindowGridRealPredictableVariation_eq_predictablePart
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) (n : ℕ) :
    predictablePart (fun n z =>
        (normalizedContinuousWindowGridRealPath a L i F ω start s δ n z) ^ 2)
      (correctedGridFiltration F ω start s δ) (independentQuenchedLaw ω start) n =ᵐ[
        independentQuenchedLaw ω start]
      normalizedContinuousWindowGridRealPredictableVariation a L i F ω start s δ n :=
  gridVariation_eq_predictablePart
    (martingale_normalizedContinuousWindowGridRealPath a L i F ω start s δ)
    (memLp_normalizedContinuousWindowGridRealPath_two a L i F ω start s δ) n

/-- The squared actual normalized grid observation minus its literal cumulative
conditional quadratic variation is a genuine discrete-time martingale. -/
theorem martingale_normalizedContinuousWindowGridRealPath_sq_sub_predictableVariation
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) :
    Martingale (fun n z =>
        (normalizedContinuousWindowGridRealPath a L i F ω start s δ n z) ^ 2 -
          normalizedContinuousWindowGridRealPredictableVariation
            a L i F ω start s δ n z)
      (correctedGridFiltration F ω start s δ) (independentQuenchedLaw ω start) :=
  martingale_sq_sub_gridPredictableQuadraticVariation
    (martingale_normalizedContinuousWindowGridRealPath a L i F ω start s δ)
    (memLp_normalizedContinuousWindowGridRealPath_two a L i F ω start s δ)

end

end SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableCandidate
