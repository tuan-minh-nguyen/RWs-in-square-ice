/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Lower-mass continuity of the actual massive response at positive mass.
-/
import SquareIce.Analysis.MassiveResponseEndpointWindow
import SquareIce.Analysis.ContractiveResolvent

/-!
# Lower-mass continuity of the massive response

The arbitrary bounded-ratio endpoint estimate controls the **unscaled** response
increment after division by the positive lower-mass square. With the ratio
`rho = mu / lambda`, the resulting error tends to zero whenever `mu` approaches
a fixed positive `lambda` from below. No monotonicity, dyadic sequence,
zero-mass limit, or small-mass asymptotic is assumed or asserted.
-/

open Filter Topology
open scoped BigOperators Topology

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.ContractiveResolventAPI
open SquareIce.FullPlaneWalk

variable (D : StationaryModel)

/-- Unscaled non-dyadic increment control from a lower positive mass. This is
the endpoint-max/coercive estimate after choosing the exact mass ratio and
cancelling the positive factor `mu ^ 2`. The physical source norm is retained. -/
theorem abs_massiveResponse_mass_sub_le_of_le {lambda mu : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) (hmass : mu ≤ lambda) (V : D.H) :
    |D.massiveResponse hmu V - D.massiveResponse hlambda V| ≤
      2 * mu⁻¹ * (1 - mu / lambda) * ‖V‖ ^ 2 := by
  have hrho : 0 < mu / lambda := div_pos hmu hlambda
  have hrho1 : mu / lambda ≤ 1 := (div_le_one hlambda).2 hmass
  have hmass_lower : (mu / lambda) * lambda ≤ mu := by
    rw [div_mul_cancel₀ mu hlambda.ne']
  have h := D.massSq_abs_massiveResponse_mass_sub_le_of_bounded_ratio
    hlambda hrho hrho1 hmass_lower hmass V
  dsimp only at h
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hmu)).mp
  calc
    mu ^ 2 * |D.massiveResponse hmu V - D.massiveResponse hlambda V| ≤
        2 * mu * (1 - mu / lambda) * ‖V‖ ^ 2 := h
    _ = mu ^ 2 * (2 * mu⁻¹ * (1 - mu / lambda) * ‖V‖ ^ 2) := by
      field_simp [hmu.ne']

/-- The actual massive response is continuous at every fixed positive mass
along all lower positive masses. The `Iic` filter includes every such approach,
not only a monotone or dyadic sequence. -/
theorem continuousWithinAt_massiveResponse_Iic (alpha : PositiveShift) (V : D.H) :
    ContinuousWithinAt (fun mu : PositiveShift => D.massiveResponse mu.property V)
      (Set.Iic alpha) alpha := by
  apply tendsto_iff_dist_tendsto_zero.2
  have hcoe : Tendsto (fun mu : PositiveShift => (mu : ℝ))
      (𝓝[Set.Iic alpha] alpha) (𝓝 (alpha : ℝ)) :=
    (continuous_subtype_val.tendsto alpha).mono_left nhdsWithin_le_nhds
  have halpha : (alpha : ℝ) ≠ 0 := ne_of_gt alpha.property
  have hinv := hcoe.inv₀ halpha
  have hratio := hcoe.div_const (alpha : ℝ)
  have hfactor : Tendsto
      (fun mu : PositiveShift => 1 - (mu : ℝ) / (alpha : ℝ))
      (𝓝[Set.Iic alpha] alpha) (𝓝 (1 - (alpha : ℝ) / (alpha : ℝ))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
  have hmajorant : Tendsto
      (fun mu : PositiveShift =>
        2 * (mu : ℝ)⁻¹ * (1 - (mu : ℝ) / (alpha : ℝ)) * ‖V‖ ^ 2)
      (𝓝[Set.Iic alpha] alpha) (𝓝 0) := by
    simpa [halpha] using
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hinv).mul hfactor).mul
        (tendsto_const_nhds (x := ‖V‖ ^ 2))
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hmajorant
  filter_upwards [self_mem_nhdsWithin] with mu hmu
  rw [Real.dist_eq]
  exact D.abs_massiveResponse_mass_sub_le_of_le alpha.property mu.property hmu V

/-- Strict lower-mass version of positive-mass response continuity. -/
theorem continuousWithinAt_massiveResponse_Iio (alpha : PositiveShift) (V : D.H) :
    ContinuousWithinAt (fun mu : PositiveShift => D.massiveResponse mu.property V)
      (Set.Iio alpha) alpha :=
  (D.continuousWithinAt_massiveResponse_Iic alpha V).mono (Set.Iio_subset_Iic le_rfl)

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.FullPlaneWalk

open SquareIce InfiniteVolume
open InfiniteVolume.StationaryModel
open SquareIce.Analysis.ContractiveResolventAPI

/-- The two-axis massive-response trace has the same lower-mass continuity at
positive mass. The free additive term and both anisotropic physical sources
are retained in the statement. -/
theorem continuousWithinAt_massiveResponseTrace_Iic
    (D : StationaryModel) (alpha : PositiveShift) :
    ContinuousWithinAt (fun mu : PositiveShift => massiveResponseTrace D mu.property)
      (Set.Iic alpha) alpha := by
  simp only [massiveResponseTrace, Fin.sum_univ_two]
  exact continuousWithinAt_const.add
    ((D.continuousWithinAt_massiveResponse_Iic alpha (D.phi 0)).add
      (D.continuousWithinAt_massiveResponse_Iic alpha (D.phi 1)))

/-- Strict lower-mass version of positive-mass trace continuity. -/
theorem continuousWithinAt_massiveResponseTrace_Iio
    (D : StationaryModel) (alpha : PositiveShift) :
    ContinuousWithinAt (fun mu : PositiveShift => massiveResponseTrace D mu.property)
      (Set.Iio alpha) alpha :=
  (continuousWithinAt_massiveResponseTrace_Iic D alpha).mono (Set.Iio_subset_Iic le_rfl)

end SquareIce.FullPlaneWalk
