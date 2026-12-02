import SquareIce.Analysis.SecondFamilyMassZeroScalarStrong
import SquareIce.Analysis.AugmentedCutoffSpectralClient
import SquareIce.TorusLimit.BalancedPlaneE1

set_option warningAsError true

/-!
# Intended-model client of the scaled scalar mass-zero limit

The canonical positive reference-mass sequence is used on the actual balanced
full-plane model and its nonconstant checkerboard-augmented observable.  Both
literal scalar correctors, mass-scaled as in `eq:mul2`, tend strongly to zero
in physical `L²`.  This does not assert that the unscaled correctors converge,
that the strong raw gradient matrix is zero, or that convergence is in operator
norm.
-/

open scoped ENNReal InnerProduct ComplexConjugate Topology
open Filter

namespace SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong.Client

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveMultiplier.MassZeroGlobalStrong
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.TorusLimit

noncomputable section

/-- Both actual scalar `eq:mul2` quantities have zero strong physical `L²`
limit along the canonical mass sequence on the intended full-plane model. -/
theorem balancedPlane_referenceMass_scaledScalarCorrectors
    (E : TorusLimit.E1.BalancedPlaneLimit) :
    Tendsto (fun n => (Real.sqrt (referenceMass n) : ℂ) •
      streamCorrectorOne E.model 2 (referenceMass n) (phaseObservable E.model))
      atTop (𝓝 0) ∧
    Tendsto (fun n => (Real.sqrt (referenceMass n) : ℂ) •
      streamCorrectorTwo E.model 2 (referenceMass n) (phaseObservable E.model))
      atTop (𝓝 0) := by
  exact ⟨tendsto_sqrt_smul_streamCorrectorOne_zero E.model referenceMass
      referenceMass_pos tendsto_referenceMass (phaseObservable E.model),
    tendsto_sqrt_smul_streamCorrectorTwo_zero E.model referenceMass
      referenceMass_pos tendsto_referenceMass (phaseObservable E.model)⟩

/-- The source in the preceding native client is genuinely nonconstant as a
physical `L²` vector, and its norm is one. -/
theorem balancedPlane_client_source_nonzero
    (E : TorusLimit.E1.BalancedPlaneLimit) :
    phaseObservable E.model ≠ 0 ∧ ‖phaseObservable E.model‖ = 1 := by
  exact ⟨phaseObservable_ne_zero E.model, norm_phaseObservable E.model⟩

/-- Every admissible zero-mass sequence gives the same two strong limits on
the intended model's nonzero observable. -/
theorem balancedPlane_massZero_scaledScalarCorrectors
    (E : TorusLimit.E1.BalancedPlaneLimit) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => (Real.sqrt (μ n) : ℂ) •
      streamCorrectorOne E.model 2 (μ n) (phaseObservable E.model)) atTop (𝓝 0) ∧
    Tendsto (fun n => (Real.sqrt (μ n) : ℂ) •
      streamCorrectorTwo E.model 2 (μ n) (phaseObservable E.model)) atTop (𝓝 0) ∧
    phaseObservable E.model ≠ 0 := by
  exact ⟨tendsto_sqrt_smul_streamCorrectorOne_zero E.model μ hμpos hμ _,
    tendsto_sqrt_smul_streamCorrectorTwo_zero E.model μ hμpos hμ _,
    phaseObservable_ne_zero E.model⟩

end

end SquareIce.MassiveMultiplier.MassZeroSecondScalarStrong.Client
