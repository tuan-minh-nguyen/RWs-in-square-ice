/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.O1PhysicalCrossingInterface
import SquareIce.TorusLimit.CommonLawMeasurableGeometryTransport

set_option warningAsError true

/-! # The physical crossing interface on the common rectangular limit -/

open scoped BigOperators ENNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Filter Set Classical
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.AEActualBandData
open SquareIce.TorusLimit SquareIce.TorusLimit.O1PhysicalNesting
open SquareIce.OrderedRectangleCrossings
open SquareIce.Analysis.O2NativeCelwideTwoCircuit

namespace SquareIce.TorusLimit.O1PhysicalNesting.CommonPlane

noncomputable section

namespace UnpinnedSource

open SquareIce.UnpinnedDKKLM SquareIce.EnvironmentCompact
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On the actual limiting balanced full-plane law, the same unpinned source
law and native physical geometry realize the AE same-scale interface. -/
theorem commonLimit_aeInterface
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    {μ : Measure Ω} {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S : SourceInput (commonLimitCertificate H U).balancedPlaneLimit.model μ arrows height)
    (hfinite : ∀ i : OddFaceIndex,
      ∀ᵐ ω ∂(commonLimitCertificate H U).balancedPlaneLimit.model.π,
        FiniteComponentAt i.1 ω) :
    O1AECount.AEInterface (commonLimitCertificate H U).balancedPlaneLimit.model
      (toCrossingArmTails S) :=
  aeInterface S hfinite

/-- The resulting moments are on the original measurable physical count, not
on its bounded representative and not on a second environment. -/
theorem commonLimit_momentBound
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    {μ : Measure Ω} {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S : SourceInput (commonLimitCertificate H U).balancedPlaneLimit.model μ arrows height)
    (hfinite : ∀ i : OddFaceIndex,
      ∀ᵐ ω ∂(commonLimitCertificate H U).balancedPlaneLimit.model.π,
        FiniteComponentAt i.1 ω) (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (t : ℝ), 1 ≤ t →
      (∫ ω, (sourceSameScaleCount (normalizedHeight ω) x t : ℝ) ^ p
        ∂(commonLimitCertificate H U).balancedPlaneLimit.model.π) ≤ Cp :=
  O1AECount.exists_uniform_sourceSameScaleCount_momentBound _ _
    (commonLimit_aeInterface H U S hfinite) p

end UnpinnedSource

end
end SquareIce.TorusLimit.O1PhysicalNesting.CommonPlane
