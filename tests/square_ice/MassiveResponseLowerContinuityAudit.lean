import SquareIce.Analysis.MassiveResponseLowerContinuity
import SquareIce.Analysis.TwoTorusPhysicalSourceObstruction
import SquareIce.Analysis.ReversibleDyadicIntegralLadder

open Filter Topology
open scoped BigOperators Topology

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis SquareIce.FullPlaneWalk
open SquareIce.Analysis.ContractiveResolventAPI

#check @abs_massiveResponse_mass_sub_le_of_le
#print axioms abs_massiveResponse_mass_sub_le_of_le
#check @continuousWithinAt_massiveResponse_Iic
#print axioms continuousWithinAt_massiveResponse_Iic
#check @continuousWithinAt_massiveResponse_Iio
#print axioms continuousWithinAt_massiveResponse_Iio

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.FullPlaneWalk

open SquareIce InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.Analysis.ContractiveResolventAPI

#check @continuousWithinAt_massiveResponseTrace_Iic
#print axioms continuousWithinAt_massiveResponseTrace_Iic
#check @continuousWithinAt_massiveResponseTrace_Iio
#print axioms continuousWithinAt_massiveResponseTrace_Iio

end SquareIce.FullPlaneWalk
-- Integrated nonzero physical client.

open Filter Topology
open scoped BigOperators Topology

noncomputable section

open SquareIce SquareIce.FullPlaneWalk
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Environment.Torus SquareIce.TorusLimit
open SquareIce.Analysis.ContractiveResolventAPI
open SquareIce.Analysis.TwoTorusPhysicalSourceObstruction

local notation "D₂" => finiteVolumeStationaryModel 2

/-- A concrete non-dyadic family approaching mass two from below. Its values at
`n = 0, 1, 2` are respectively `1`, `4/3`, and `3/2`. -/
private def lowerMass (n : ℕ) : PositiveShift :=
  ⟨2 * (((n : ℝ) + 1) / ((n : ℝ) + 1 + 1)), by
    change 0 < 2 * (((n : ℝ) + 1) / ((n : ℝ) + 1 + 1))
    positivity⟩

private def endpointMass : PositiveShift := ⟨2, by norm_num⟩

private theorem lowerMass_le_endpoint (n : ℕ) : lowerMass n ≤ endpointMass := by
  change 2 * (((n : ℝ) + 1) / ((n : ℝ) + 1 + 1)) ≤ 2
  have hratio : ((n : ℝ) + 1) / ((n : ℝ) + 1 + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    linarith
  linarith

private theorem tendsto_lowerMass : Tendsto lowerMass atTop (𝓝 endpointMass) := by
  apply tendsto_subtype_rng.2
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 1 + 1))
      atTop (𝓝 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((tendsto_add_atTop_iff_nat 1).2 (tendsto_natCast_div_add_atTop (1 : ℝ)))
  change Tendsto (fun n : ℕ => 2 * (((n : ℝ) + 1) / ((n : ℝ) + 1 + 1)))
    atTop (𝓝 2)
  simpa using hratio.const_mul (2 : ℝ)

private theorem tendsto_lowerMass_within :
    Tendsto lowerMass atTop (𝓝[Set.Iic endpointMass] endpointMass) :=
  tendsto_nhdsWithin_iff.2
    ⟨tendsto_lowerMass, Eventually.of_forall lowerMass_le_endpoint⟩

/-- The concrete non-dyadic sequence has strictly positive mass at every index,
approaches two from below, and the actual response at a nonzero physical source
converges to its response at mass two. -/
example : (D₂).phi 0 ≠ 0 ∧
    0 < (D₂).massiveResponse endpointMass.property ((D₂).phi 0) ∧
    ((lowerMass 2 : ℝ) = 3 / 2) ∧
    Tendsto (fun n => (D₂).massiveResponse (lowerMass n).property ((D₂).phi 0))
      atTop (𝓝 ((D₂).massiveResponse endpointMass.property ((D₂).phi 0))) := by
  refine ⟨finiteVolume_two_phi_zero_ne_zero,
    (D₂).massiveResponse_pos endpointMass.property finiteVolume_two_phi_zero_ne_zero,
    ?_, ?_⟩
  · norm_num [lowerMass]
  · have hcont : Tendsto
        (fun mu : PositiveShift => (D₂).massiveResponse mu.property ((D₂).phi 0))
        (𝓝[Set.Iic endpointMass] endpointMass)
        (𝓝 ((D₂).massiveResponse endpointMass.property ((D₂).phi 0))) :=
      (D₂).continuousWithinAt_massiveResponse_Iic endpointMass ((D₂).phi 0)
    exact hcont.comp tendsto_lowerMass_within

/-- The same physical sequence gives the full anisotropic trace limit. The
additive free term and both physical source axes remain in `massiveResponseTrace`. -/
example : Tendsto (fun n => massiveResponseTrace D₂ (lowerMass n).property)
    atTop (𝓝 (massiveResponseTrace D₂ endpointMass.property)) := by
  have hcont : Tendsto (fun mu : PositiveShift => massiveResponseTrace D₂ mu.property)
      (𝓝[Set.Iic endpointMass] endpointMass)
      (𝓝 (massiveResponseTrace D₂ endpointMass.property)) :=
    continuousWithinAt_massiveResponseTrace_Iic D₂ endpointMass
  exact hcont.comp tendsto_lowerMass_within

/-- Strict-lower-filter response continuity also applies at the same actual
nonzero source and fixed positive endpoint. -/
example : ContinuousWithinAt
    (fun mu : PositiveShift => (D₂).massiveResponse mu.property ((D₂).phi 0))
    (Set.Iio endpointMass) endpointMass :=
  (D₂).continuousWithinAt_massiveResponse_Iio endpointMass ((D₂).phi 0)

/-- The strict-lower-filter trace statement at mass two. -/
example : ContinuousWithinAt
    (fun mu : PositiveShift => massiveResponseTrace D₂ mu.property)
    (Set.Iio endpointMass) endpointMass :=
  continuousWithinAt_massiveResponseTrace_Iio D₂ endpointMass

/-- The explicit unscaled estimate at the genuinely non-dyadic mass `3/2`
against `2`, for the same nonzero physical source. -/
example : (D₂).phi 0 ≠ 0 ∧
    |(D₂).massiveResponse (lowerMass 2).property ((D₂).phi 0) -
      (D₂).massiveResponse endpointMass.property ((D₂).phi 0)| ≤
    2 * ((lowerMass 2 : ℝ))⁻¹ * (1 - (lowerMass 2 : ℝ) / (endpointMass : ℝ)) *
      ‖(D₂).phi 0‖ ^ 2 := by
  exact ⟨finiteVolume_two_phi_zero_ne_zero,
    (D₂).abs_massiveResponse_mass_sub_le_of_le endpointMass.property
      (lowerMass 2).property (lowerMass_le_endpoint 2) ((D₂).phi 0)⟩
