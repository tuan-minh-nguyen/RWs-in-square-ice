import SquareIce.Analysis.CumulativeNonperiodicCesaro
import SquareIce.TorusLimit.BalancedPlaneE1

set_option pp.fullNames true

/-! A conditional balanced-plane client of the direct nonperiodic box-Cesàro
limit.  The signature deliberately has no `TranslationPeriod` premise. -/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter
open Classical

namespace SquareIce.Analysis.CumulativeNonperiodicCesaroClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativeNonperiodicCesaro
open SquareIce.TorusLimit E1

noncomputable section

/-- On the root conditional balanced-plane carrier, every finite cumulative
cutoff has vanishing direct nonperiodic box-Cesàro zero mode.  The physical E3
and radius-driven finite-component inputs are retained; no period is added. -/
theorem balancedPlane_tendsto_boxCesaroAverage
    (P : BalancedPlaneLimit)
    (A : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model A)
    (S : E3PhysicalComponentSignInput P.model) (N : ℕ) :
    Tendsto (fun n : ℕ => boxCesaroAverage P.model
      (cumulativeObservable P.model (actualOddFiniteField P.model A hradius) N) n)
      atTop (𝓝 0) := by
  exact tendsto_boxCesaroAverage P.model S
    (actualOddFiniteField P.model A hradius) N

end

end SquareIce.Analysis.CumulativeNonperiodicCesaroClient

#print axioms SquareIce.Analysis.CumulativeNonperiodicCesaroClient.balancedPlane_tendsto_boxCesaroAverage
