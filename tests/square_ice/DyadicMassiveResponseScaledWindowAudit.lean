import SquareIce.Analysis.DyadicMassiveResponseScaledWindow
import SquareIce.Analysis.TwoTorusPhysicalSourceObstruction

open scoped BigOperators Topology

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis SquareIce.FullPlaneWalk

#check @summable_and_tsum_dyadic_massSq_abs_massiveResponse_sub_tail_le
#print axioms summable_and_tsum_dyadic_massSq_abs_massiveResponse_sub_tail_le
#check @dyadic_massSq_abs_massiveResponse_window_sub_le
#print axioms dyadic_massSq_abs_massiveResponse_window_sub_le

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.FullPlaneWalk

open SquareIce InfiniteVolume InfiniteVolume.StationaryModel

#check @summable_and_tsum_dyadic_massSq_abs_massiveResponseTrace_sub_tail_le
#print axioms summable_and_tsum_dyadic_massSq_abs_massiveResponseTrace_sub_tail_le
#check @dyadic_massSq_abs_massiveResponseTrace_window_sub_le
#print axioms dyadic_massSq_abs_massiveResponseTrace_window_sub_le

end SquareIce.FullPlaneWalk

-- Integrated non-vacuous/client examples; mathematical statements are unchanged.

open scoped BigOperators Topology

noncomputable section

open SquareIce SquareIce.FullPlaneWalk
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Environment.Torus SquareIce.TorusLimit
open SquareIce.Analysis.TwoTorusPhysicalSourceObstruction

/-- A nonzero physical source on the identified periodic model has a summable
cutoff tail with the new mass-dependent budget. -/
example : (finiteVolumeStationaryModel 2).phi 0 ≠ 0 ∧
    Summable (fun n : ℕ => (dyadicResponseMass (n + 3)) ^ 2 *
      |(finiteVolumeStationaryModel 2).massiveResponse
          (dyadicResponseMass_pos (n + 3 + 1)) ((finiteVolumeStationaryModel 2).phi 0) -
        (finiteVolumeStationaryModel 2).massiveResponse
          (dyadicResponseMass_pos (n + 3)) ((finiteVolumeStationaryModel 2).phi 0)|) := by
  exact ⟨finiteVolume_two_phi_zero_ne_zero,
    ((finiteVolumeStationaryModel 2).summable_and_tsum_dyadic_massSq_abs_massiveResponse_sub_tail_le
      ((finiteVolumeStationaryModel 2).phi 0) 3).1⟩

/-- The same nonzero source satisfies the exact scaled window defect. -/
example :
    (dyadicResponseMass (2 + 5)) ^ 2 *
      |(finiteVolumeStationaryModel 2).massiveResponse
          (dyadicResponseMass_pos (2 + 5)) ((finiteVolumeStationaryModel 2).phi 0) -
        (finiteVolumeStationaryModel 2).massiveResponse
          (dyadicResponseMass_pos 2) ((finiteVolumeStationaryModel 2).phi 0)| ≤
    2 * dyadicResponseMass (2 + 5) * (1 - (1 / 2 : ℝ) ^ 5) *
      ‖(finiteVolumeStationaryModel 2).phi 0‖ ^ 2 := by
  exact (finiteVolumeStationaryModel 2).dyadic_massSq_abs_massiveResponse_window_sub_le
    ((finiteVolumeStationaryModel 2).phi 0) 2 5

/-- Both axis contributions are retained in the trace tail on that model. -/
example :
    (∑' n : ℕ, (dyadicResponseMass (n + 4)) ^ 2 *
      |massiveResponseTrace (finiteVolumeStationaryModel 2)
          (dyadicResponseMass_pos (n + 4 + 1)) -
        massiveResponseTrace (finiteVolumeStationaryModel 2)
          (dyadicResponseMass_pos (n + 4))|) ≤ 8 * dyadicResponseMass 4 := by
  exact (summable_and_tsum_dyadic_massSq_abs_massiveResponseTrace_sub_tail_le
    (finiteVolumeStationaryModel 2) 4).2

/-- The trace window client also uses all seven dyadic steps at once. -/
example :
    (dyadicResponseMass (1 + 7)) ^ 2 *
      |massiveResponseTrace (finiteVolumeStationaryModel 2)
          (dyadicResponseMass_pos (1 + 7)) -
        massiveResponseTrace (finiteVolumeStationaryModel 2)
          (dyadicResponseMass_pos 1)| ≤
    4 * dyadicResponseMass (1 + 7) * (1 - (1 / 2 : ℝ) ^ 7) := by
  exact dyadic_massSq_abs_massiveResponseTrace_window_sub_le
    (finiteVolumeStationaryModel 2) 1 7
