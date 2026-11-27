import SquareIce.InfiniteVolume.FullVectorWeakOneOne
import SquareIce.InfiniteVolume.NewB1A1WeakOneTransferenceClient

/-!
# Nonconstant clients of the full vector weak endpoint

The fair checkerboard sign is a nonconstant unit `L¹` observable.  The four
checks below apply both full vector weak estimates, and then their genuine
massive-corrector representative versions, to that observable on the lifted
finite two-torus law at unit mass.  The finite torus is a test client only; it
is not identified with the intended full-plane Gibbs model.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.FullVectorWeakOneOne.Client

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveMultiplier
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.PhaseAugmented.FullVectorWeakOneOne
open SquareIce.InfiniteVolume.PhaseAugmented.B1A1WeakOneTransference.Client

noncomputable section

/-- Unit-mass first-corrector full-vector client on a nonconstant observable. -/
theorem twoTorus_correctorOneVector_phaseSign_weak_one :
    wnorm (correctorOneWeakVector 1
      SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign) 1
      (law (finiteVolumeStationaryModel 2)) ≤
      (4 * ∑ k, correctorOneWeakRowConstant k) * 1 := by
  have h := (hasWeakType_correctorOne_vector (finiteVolumeStationaryModel 2)
    (μ := 1) (by norm_num) SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign
    (memLp_clientPhaseSign_one (finiteVolumeStationaryModel 2))).2
  rwa [eLpNorm_clientPhaseSign_one] at h

/-- Unit-mass second-corrector full-vector client on the same observable. -/
theorem twoTorus_correctorTwoVector_phaseSign_weak_one :
    wnorm (correctorTwoWeakVector 1
      SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign) 1
      (law (finiteVolumeStationaryModel 2)) ≤
      (4 * ∑ k, correctorTwoWeakRowConstant k) * 1 := by
  have h := (hasWeakType_correctorTwo_vector (finiteVolumeStationaryModel 2)
    (μ := 1) (by norm_num) SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign
    (memLp_clientPhaseSign_one (finiteVolumeStationaryModel 2))).2
  rwa [eLpNorm_clientPhaseSign_one] at h

/-- The first estimate evaluated on a representative of the actual massive
corrector output, not just on the vector kernel syntax. -/
theorem twoTorus_actualCorrectorOneVectorRep_phaseSign_weak_one :
    wnorm (actualCorrectorOneVectorRep (finiteVolumeStationaryModel 2) 1
      ((memLp_clientPhaseSign_one (finiteVolumeStationaryModel 2)).toLp
        SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign)) 1
      (law (finiteVolumeStationaryModel 2)) ≤
      (4 * ∑ k, correctorOneWeakRowConstant k) * 1 := by
  have h := wnorm_actualCorrectorOneVectorRep_le (finiteVolumeStationaryModel 2)
    (μ := 1) (by norm_num)
    (memLp_clientPhaseSign_one (finiteVolumeStationaryModel 2))
  rwa [eLpNorm_clientPhaseSign_one] at h

/-- The second genuine-corrector representative client at unit mass. -/
theorem twoTorus_actualCorrectorTwoVectorRep_phaseSign_weak_one :
    wnorm (actualCorrectorTwoVectorRep (finiteVolumeStationaryModel 2) 1
      ((memLp_clientPhaseSign_one (finiteVolumeStationaryModel 2)).toLp
        SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign)) 1
      (law (finiteVolumeStationaryModel 2)) ≤
      (4 * ∑ k, correctorTwoWeakRowConstant k) * 1 := by
  have h := wnorm_actualCorrectorTwoVectorRep_le (finiteVolumeStationaryModel 2)
    (μ := 1) (by norm_num)
    (memLp_clientPhaseSign_one (finiteVolumeStationaryModel 2))
  rwa [eLpNorm_clientPhaseSign_one] at h

end
end SquareIce.InfiniteVolume.PhaseAugmented.FullVectorWeakOneOne.Client
