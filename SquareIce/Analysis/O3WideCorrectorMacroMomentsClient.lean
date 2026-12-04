/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3WideCorrectorMacroMoments

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

/-!
# Downstream native macro-`A₄` client

The budget below is the exact orientation-wise bound supplied for the actual
`nativeTrialF` by `native_trial_cellEdgeMaxSq_second_moment`. It is a concrete
input to the macro boundary statistic, not a claim of the final `hscale`.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.Analysis.O3WideCorrectorMacroMomentsClient

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.TorusLimit
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O3CelwideScalarCutoffMoments
open SquareIce.Analysis.O3CelwideScalarTrialClient
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2ActualComparisonAssembly
open SquareIce.Analysis.O3WideCorrectorMacroMoments
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundaryStatistics

noncomputable section

/-- The literal fourth-power `A₄` summand on one native macro trial edge. -/
def nativeMacroA4Summand (a : ℕ) (μ scoef C : ℝ) (I : Finset ℕ)
    (q : Fin 2 → ℝ) {U : Rect} (e : Edge U) : ℝ :=
  (|scoef ^ (-1 / 2 : ℝ) * q (edgeDirection e)| +
    |scoef ^ (-3 / 2 : ℝ)| *
      (((‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
          streamGradientMassUniformConstant 4 +
        (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ / a) * C) *
        Real.sqrt (I.card : ℝ) * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖))) ^ 4

/-- Downstream native `A₄` client: the actual macro trial's global
`cellEdgeMaxSq` second moment is at most the sum of its edge budgets. -/
theorem native_trial_macro_A4_client
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (s : ℕ → Finset Lattice)
      (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      ∀ (U : Rect) (a : ℕ) (_ha : 0 < a) (scoef : ℝ) (q : Fin 2 → ℝ),
        (∫ ω, cellEdgeMaxSq U (nativeTrialF D hfinite I s η U a μ scoef q ω) ^ 2
          ∂law D) ≤ ∑ e : Edge U, nativeMacroA4Summand a μ scoef C I q e := by
  simpa only [nativeMacroA4Summand] using
    native_trial_cellEdgeMaxSq_second_moment D S E hcross hfinite hμ

end

end SquareIce.Analysis.O3WideCorrectorMacroMomentsClient
