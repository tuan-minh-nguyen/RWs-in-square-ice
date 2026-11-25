import SquareIce.Analysis.MassiveResponseEndpointWindow
import SquareIce.Analysis.TwoTorusPhysicalSourceObstruction
import SquareIce.Analysis.ReversibleDyadicIntegralLadder

open scoped BigOperators Topology

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis SquareIce.FullPlaneWalk

#check @abs_massiveResponse_mass_sub_le_max
#print axioms abs_massiveResponse_mass_sub_le_max
#check @one_sub_mul_max_massiveResponse_le_mass_sub_bound
#print axioms one_sub_mul_max_massiveResponse_le_mass_sub_bound
#check @massSq_abs_massiveResponse_mass_sub_le_max
#print axioms massSq_abs_massiveResponse_mass_sub_le_max
#check @massSq_abs_massiveResponse_mass_sub_le_of_bounded_ratio
#print axioms massSq_abs_massiveResponse_mass_sub_le_of_bounded_ratio
#check @dyadic_massSq_abs_massiveResponse_window_sub_le_max
#print axioms dyadic_massSq_abs_massiveResponse_window_sub_le_max

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.FullPlaneWalk

open SquareIce InfiniteVolume InfiniteVolume.StationaryModel

#check @massSq_abs_massiveResponseTrace_mass_sub_le_max
#print axioms massSq_abs_massiveResponseTrace_mass_sub_le_max
#check @massSq_abs_massiveResponseTrace_mass_sub_le_of_bounded_ratio
#print axioms massSq_abs_massiveResponseTrace_mass_sub_le_of_bounded_ratio
#check @dyadic_massSq_abs_massiveResponseTrace_window_sub_le_max
#print axioms dyadic_massSq_abs_massiveResponseTrace_window_sub_le_max

end SquareIce.FullPlaneWalk

-- Integrated non-vacuous/example client; mathematical statements are unchanged.

open scoped BigOperators Topology

noncomputable section

open SquareIce SquareIce.FullPlaneWalk
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Environment.Torus SquareIce.TorusLimit
open SquareIce.Analysis.TwoTorusPhysicalSourceObstruction

local notation "D₂" => finiteVolumeStationaryModel 2

private theorem endpoint_one_pos : 0 < (1 : ℝ) := by norm_num
private theorem endpoint_two_pos : 0 < (2 : ℝ) := by norm_num
private theorem endpoint_quarter_pos : 0 < (1 / 4 : ℝ) := by norm_num
private theorem endpoint_quarter_le_one : (1 / 4 : ℝ) ≤ 1 := by norm_num
private theorem endpoint_quarter_mass_lower : (1 / 4 : ℝ) * 2 ≤ 1 := by norm_num
private theorem endpoint_quarter_mass_upper : (1 : ℝ) ≤ 2 := by norm_num

/-- The non-dyadic endpoint estimate applies to a nonzero actual physical
source whose response at the larger mass is strictly positive. -/
example : (D₂).phi 0 ≠ 0 ∧ 0 < (D₂).massiveResponse endpoint_two_pos ((D₂).phi 0) ∧
    |(D₂).massiveResponse endpoint_one_pos ((D₂).phi 0) -
      (D₂).massiveResponse endpoint_two_pos ((D₂).phi 0)| ≤
    (1 - 1 / 4) * max ((D₂).massiveResponse endpoint_two_pos ((D₂).phi 0))
      ((D₂).massiveResponse endpoint_one_pos ((D₂).phi 0)) := by
  exact ⟨finiteVolume_two_phi_zero_ne_zero,
    (D₂).massiveResponse_pos endpoint_two_pos finiteVolume_two_phi_zero_ne_zero,
    (D₂).abs_massiveResponse_mass_sub_le_max endpoint_two_pos endpoint_quarter_pos endpoint_quarter_le_one
      endpoint_quarter_mass_lower endpoint_quarter_mass_upper ((D₂).phi 0)⟩

/-- On that same source, the new right side is dominated by the old
one-endpoint Schur remainder. -/
example :
    (1 - 1 / 4) * max ((D₂).massiveResponse endpoint_two_pos ((D₂).phi 0))
      ((D₂).massiveResponse endpoint_one_pos ((D₂).phi 0)) ≤
    ((1 / 4)⁻¹ - 1) * (D₂).massiveResponse endpoint_two_pos ((D₂).phi 0) := by
  exact (D₂).one_sub_mul_max_massiveResponse_le_mass_sub_bound endpoint_two_pos
    endpoint_quarter_pos endpoint_quarter_le_one endpoint_quarter_mass_lower endpoint_quarter_mass_upper ((D₂).phi 0)

/-- Both arbitrary-mass scaled source forms retain the actual mass squares. -/
example :
    (1 : ℝ) ^ 2 * |(D₂).massiveResponse endpoint_one_pos ((D₂).phi 0) -
      (D₂).massiveResponse endpoint_two_pos ((D₂).phi 0)| ≤
      (1 : ℝ) ^ 2 * ((1 - 1 / 4) *
        max ((D₂).massiveResponse endpoint_two_pos ((D₂).phi 0))
          ((D₂).massiveResponse endpoint_one_pos ((D₂).phi 0))) ∧
    (1 : ℝ) ^ 2 * |(D₂).massiveResponse endpoint_one_pos ((D₂).phi 0) -
      (D₂).massiveResponse endpoint_two_pos ((D₂).phi 0)| ≤
      2 * 1 * (1 - 1 / 4) * ‖(D₂).phi 0‖ ^ 2 := by
  exact ⟨(D₂).massSq_abs_massiveResponse_mass_sub_le_max endpoint_two_pos endpoint_quarter_pos
      endpoint_quarter_le_one endpoint_quarter_mass_lower endpoint_quarter_mass_upper ((D₂).phi 0),
    (D₂).massSq_abs_massiveResponse_mass_sub_le_of_bounded_ratio endpoint_two_pos endpoint_quarter_pos
      endpoint_quarter_le_one endpoint_quarter_mass_lower endpoint_quarter_mass_upper ((D₂).phi 0)⟩

/-- The arbitrary-mass trace client retains two distinct anisotropic maxima. -/
example :
    (1 : ℝ) ^ 2 * |massiveResponseTrace D₂ endpoint_one_pos - massiveResponseTrace D₂ endpoint_two_pos| ≤
      (1 : ℝ) ^ 2 * ((1 - 1 / 4) *
        (max ((D₂).massiveResponse endpoint_two_pos ((D₂).phi 0))
          ((D₂).massiveResponse endpoint_one_pos ((D₂).phi 0)) +
         max ((D₂).massiveResponse endpoint_two_pos ((D₂).phi 1))
          ((D₂).massiveResponse endpoint_one_pos ((D₂).phi 1)))) := by
  exact massSq_abs_massiveResponseTrace_mass_sub_le_max D₂ endpoint_two_pos endpoint_quarter_pos
    endpoint_quarter_le_one endpoint_quarter_mass_lower endpoint_quarter_mass_upper

/-- Its coercive form also keeps the two physical source norms separate. -/
example :
    (1 : ℝ) ^ 2 * |massiveResponseTrace D₂ endpoint_one_pos - massiveResponseTrace D₂ endpoint_two_pos| ≤
      2 * 1 * (1 - 1 / 4) * (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) := by
  exact massSq_abs_massiveResponseTrace_mass_sub_le_of_bounded_ratio D₂ endpoint_two_pos
    endpoint_quarter_pos endpoint_quarter_le_one endpoint_quarter_mass_lower endpoint_quarter_mass_upper

/-- Literal dyadic source window, on the same nonzero source, with all five
steps and `m_n=(1/2)^n` intact. -/
example :
    (dyadicResponseMass (2 + 5)) ^ 2 *
      |(D₂).massiveResponse (dyadicResponseMass_pos (2 + 5)) ((D₂).phi 0) -
        (D₂).massiveResponse (dyadicResponseMass_pos 2) ((D₂).phi 0)| ≤
    (dyadicResponseMass (2 + 5)) ^ 2 * ((1 - (1 / 2 : ℝ) ^ 5) *
      max ((D₂).massiveResponse (dyadicResponseMass_pos 2) ((D₂).phi 0))
        ((D₂).massiveResponse (dyadicResponseMass_pos (2 + 5)) ((D₂).phi 0))) := by
  exact (D₂).dyadic_massSq_abs_massiveResponse_window_sub_le_max ((D₂).phi 0) 2 5

/-- Literal seven-step two-axis window: the additive free term cancels, while
both axis-specific endpoint maxima remain in the bound. -/
example :
    (dyadicResponseMass (1 + 7)) ^ 2 *
      |massiveResponseTrace D₂ (dyadicResponseMass_pos (1 + 7)) -
        massiveResponseTrace D₂ (dyadicResponseMass_pos 1)| ≤
    (dyadicResponseMass (1 + 7)) ^ 2 * ((1 - (1 / 2 : ℝ) ^ 7) *
      (max ((D₂).massiveResponse (dyadicResponseMass_pos 1) ((D₂).phi 0))
        ((D₂).massiveResponse (dyadicResponseMass_pos (1 + 7)) ((D₂).phi 0)) +
       max ((D₂).massiveResponse (dyadicResponseMass_pos 1) ((D₂).phi 1))
        ((D₂).massiveResponse (dyadicResponseMass_pos (1 + 7)) ((D₂).phi 1)))) := by
  exact dyadic_massSq_abs_massiveResponseTrace_window_sub_le_max D₂ 1 7
