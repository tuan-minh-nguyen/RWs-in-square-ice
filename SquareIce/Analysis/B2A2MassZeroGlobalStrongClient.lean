import SquareIce.Analysis.B2A2MassZeroCanonical
import SquareIce.Analysis.B2A2MassZeroAugmentedActionClient
import SquareIce.TorusLimit.BalancedPlaneE1

set_option warningAsError true

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace Filter
open Classical

namespace SquareIce.MassiveMultiplier.MassZeroGlobalStrong.Client

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Analysis.Herglotz
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.MassiveMultiplier.MassZeroGlobalStrong
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open SquareIce.TorusLimit

noncomputable section

/-- Both canonical mass-zero limits are strong on the same nonconstant
observable of the existing lifted two-torus stationary model. -/
theorem twoTorus_global_massZero_southwest_and_north (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator (finiteVolumeStationaryModel 2) 2
        (streamGradientKernelTwo (μ n) 1) (phaseObservable (finiteVolumeStationaryModel 2)))
      atTop (𝓝 (massZeroSouthwestCanonical (finiteVolumeStationaryModel 2)
        (phaseObservable (finiteVolumeStationaryModel 2)))) ∧
    Tendsto (fun n => convolutionOperator (finiteVolumeStationaryModel 2) 2
        (streamGradientKernelTwo (μ n) 3) (phaseObservable (finiteVolumeStationaryModel 2)))
      atTop (𝓝 (massZeroNorthCanonical (finiteVolumeStationaryModel 2)
        (phaseObservable (finiteVolumeStationaryModel 2)))) := by
  exact ⟨tendsto_massZeroSouthwestCanonical_apply
      (finiteVolumeStationaryModel 2) μ hμpos hμ _,
    tendsto_massZeroNorthCanonical_apply
      (finiteVolumeStationaryModel 2) μ hμpos hμ _⟩

/-- The southwest limit on this real client retains the literal augmented
translation, including its checkerboard-phase update. -/
theorem twoTorus_global_massZero_southwest_translate (z : Lattice) :
    massZeroSouthwestCanonical (finiteVolumeStationaryModel 2)
      (translateLp (finiteVolumeStationaryModel 2) 2 z
        (phaseObservable (finiteVolumeStationaryModel 2))) =
    translateLp (finiteVolumeStationaryModel 2) 2 z
      (massZeroSouthwestCanonical (finiteVolumeStationaryModel 2)
        (phaseObservable (finiteVolumeStationaryModel 2))) := by
  exact massZeroSouthwestCanonical_translate _ z _

/-- The corresponding north covariance on the same real client. -/
theorem twoTorus_global_massZero_north_translate (z : Lattice) :
    massZeroNorthCanonical (finiteVolumeStationaryModel 2)
      (translateLp (finiteVolumeStationaryModel 2) 2 z
        (phaseObservable (finiteVolumeStationaryModel 2))) =
    translateLp (finiteVolumeStationaryModel 2) 2 z
      (massZeroNorthCanonical (finiteVolumeStationaryModel 2)
        (phaseObservable (finiteVolumeStationaryModel 2))) := by
  exact massZeroNorthCanonical_translate _ z _

/-- The same canonical strong limits apply on the intended full-plane balanced
square-ice model.  This is an arbitrary `E1.BalancedPlaneLimit`, not a periodic
surrogate; the observable is the actual nonconstant augmented checkerboard sign. -/
theorem balancedPlane_global_massZero_southwest_and_north
    (E : TorusLimit.E1.BalancedPlaneLimit) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => convolutionOperator E.model 2 (streamGradientKernelTwo (μ n) 1)
        (phaseObservable E.model)) atTop
      (𝓝 (massZeroSouthwestCanonical E.model (phaseObservable E.model))) ∧
    Tendsto (fun n => convolutionOperator E.model 2 (streamGradientKernelTwo (μ n) 3)
        (phaseObservable E.model)) atTop
      (𝓝 (massZeroNorthCanonical E.model (phaseObservable E.model))) ∧
    phaseObservable E.model ≠ 0 := by
  exact ⟨tendsto_massZeroSouthwestCanonical_apply E.model μ hμpos hμ _,
    tendsto_massZeroNorthCanonical_apply E.model μ hμpos hμ _,
    phaseObservable_ne_zero E.model⟩

end

end SquareIce.MassiveMultiplier.MassZeroGlobalStrong.Client
