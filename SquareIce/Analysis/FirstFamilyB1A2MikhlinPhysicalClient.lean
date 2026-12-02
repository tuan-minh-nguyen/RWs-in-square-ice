import SquareIce.Analysis.FirstFamilyB1A2MikhlinPhysical
import SquareIce.Analysis.AugmentedCutoffSpectralClient

/-!
# Nonconstant two-torus client of the Mikhlin corrector block

The source is the fair checkerboard sign on the lifted two-torus stationary
law.  It is nonconstant and has physical `L²` norm exactly one.  The displayed
conclusion therefore tests the genuine two-row B1A2 `PiLp` estimate on a
nonzero augmented observable, rather than on a raw lattice sequence or a zero
input.  It is not a square-ice cell-statistics or QIP conclusion.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin.Client

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.TorusLimit

noncomputable section

/-- The Mikhlin-based B1A2 block bound at unit mass on the actual lifted
two-torus law, evaluated at the nonconstant checkerboard-phase observable. -/
theorem twoTorus_phaseObservable_streamCorrectorTwoB1A2Pair_le_two :
    ‖streamCorrectorTwoB1A2Pair (finiteVolumeStationaryModel 2) 1
      (phaseObservable (finiteVolumeStationaryModel 2))‖ ≤ 2 := by
  have h := norm_streamCorrectorTwoB1A2Pair_le_two
    (finiteVolumeStationaryModel 2) (by norm_num : (0 : ℝ) < 1)
    (phaseObservable (finiteVolumeStationaryModel 2))
  simpa only [norm_phaseObservable, mul_one] using h

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin.Client
