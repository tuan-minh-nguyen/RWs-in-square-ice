/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalFittedCompensatedSquare

set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# Bounded countable optional sampling of the complete compensated square

The defect-preserving compensated square is sampled only at stopping times
whose range is countable. At those times optional sampling follows directly
from its joint-natural martingale property. Consequently the entire family
of stopped values below a fixed horizon is uniformly integrable: each value
is a conditional expectation of the same integrable terminal value.

No càdlàg, progressive, predictable, or right-continuous modification is
asserted for the projected current/unfinished correction. In particular,
this is not optional sampling at arbitrary real-valued stopping times, not
all-time uniform integrability, and not an occupation-only bracket theorem.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalFittedOptionalCountable

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquare

/-- Joint-natural optional times below `T` with countable range. Countability
is part of the carrier, rather than a hidden path-regularity assumption on the
projected defect. -/
def JointCorrectedNaturalCountableBoundedStoppingTime
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) : Type :=
  { τ : QuenchedSpace → WithTop ℝ≥0 //
    IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ ∧
      (∀ z, τ z ≤ (T : WithTop ℝ≥0)) ∧ (Set.range τ).Countable }

/-- Bounded countable optional sampling of the complete compensated square.
The entire current/unfinished projection remains inside `K`. -/
theorem stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_countable
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0))
    (hτcount : (Set.range τ).Countable) :
    stoppedValue (fittedCompensatedSquareProcess i F ω start A) τ =ᵐ[
      independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[
      fittedCompensatedSquareProcess i F ω start A T | hτ.measurableSpace] := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let K := fittedCompensatedSquareProcess i F ω start A
  let _ : IsProbabilityMeasure P := inferInstance
  have hK : Martingale K N P :=
    (martingale_fittedCompensatedSquareProcess i F ω start A hApred hAversion).2.2
  exact hK.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hτT hτcount

/-- Every bounded countable optional value of the complete compensated square
is integrable, by its exact terminal conditional-expectation representation. -/
theorem integrable_stoppedValue_fittedCompensatedSquareProcess_countable
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0))
    (hτcount : (Set.range τ).Countable) :
    Integrable (stoppedValue (fittedCompensatedSquareProcess i F ω start A) τ)
      (independentQuenchedLaw ω start) := by
  exact integrable_condExp.congr
    (stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_countable
      i F ω start A hApred hAversion hτ hτT hτcount).symm

/-- Ordered bounded optional sampling for two countable-range joint stopping
times. Only the later time is required to have the deterministic bound `T`. -/
theorem stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_stoppedValue_countable
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) σ)
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0))
    (hσcount : (Set.range σ).Countable) (hτcount : (Set.range τ).Countable) :
    stoppedValue (fittedCompensatedSquareProcess i F ω start A) σ =ᵐ[
      independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[
      stoppedValue (fittedCompensatedSquareProcess i F ω start A) τ |
        hσ.measurableSpace] := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let K := fittedCompensatedSquareProcess i F ω start A
  let _ : IsProbabilityMeasure P := inferInstance
  have hK : Martingale K N P :=
    (martingale_fittedCompensatedSquareProcess i F ω start A hApred hAversion).2.2
  exact hK.stoppedValue_ae_eq_condExp_of_le_of_countable_range
    hτ hσ hστ hτT hτcount hσcount

/-- The exact bounded-horizon class-DL statement supported without any path
regularity of the projected defect: all countable-range optional values are
UI at exponent one. -/
theorem uniformIntegrable_stoppedValue_fittedCompensatedSquareProcess_countable
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (T : ℝ≥0) :
    UniformIntegrable
      (fun (τ : JointCorrectedNaturalCountableBoundedStoppingTime F ω start T)
        (z : QuenchedSpace) =>
          stoppedValue (fittedCompensatedSquareProcess i F ω start A) τ.1 z)
      1 (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let K := fittedCompensatedSquareProcess i F ω start A
  let _ : IsProbabilityMeasure P := inferInstance
  have hKint : Integrable (K T) P :=
    (martingale_fittedCompensatedSquareProcess i F ω start A hApred hAversion).2.1 T
  have hui : UniformIntegrable
      (fun (τ : JointCorrectedNaturalCountableBoundedStoppingTime F ω start T) =>
        P[K T | τ.2.1.measurableSpace]) 1 P :=
    hKint.uniformIntegrable_condExp (fun τ => τ.2.1.measurableSpace_le)
  exact hui.ae_eq fun τ =>
    (stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_countable
      i F ω start A hApred hAversion τ.2.1 τ.2.2.1 τ.2.2.2).symm

/-- Countable optional sampling preserves the exact uncompensated terminal
mean; no residual term is discarded from either side. -/
theorem integral_stoppedValue_fittedCompensatedSquareProcess_countable
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0))
    (hτcount : (Set.range τ).Countable) :
    (∫ z, stoppedValue (fittedCompensatedSquareProcess i F ω start A) τ z
      ∂independentQuenchedLaw ω start) =
    ∫ z, fittedCompensatedSquareProcess i F ω start A T z
      ∂independentQuenchedLaw ω start := by
  rw [integral_congr_ae
    (stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_countable
      i F ω start A hApred hAversion hτ hτT hτcount)]
  exact integral_condExp hτ.measurableSpace_le

end

end SquareIce.FullPlaneWalk.CorrectedNaturalFittedOptionalCountable
