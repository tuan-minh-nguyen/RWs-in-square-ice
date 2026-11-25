import SquareIce.Analysis.MassiveResponsePartitionVariation
import SquareIce.Analysis.TwoTorusPhysicalSourceObstruction
import SquareIce.Analysis.ReversibleDyadicIntegralLadder

open scoped BigOperators Topology

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis SquareIce.FullPlaneWalk

#check @massSq_abs_massiveResponse_mass_sub_le_mass_gap
#print axioms massSq_abs_massiveResponse_mass_sub_le_mass_gap
#check @sum_massSq_abs_massiveResponse_sub_le_mass_range
#print axioms sum_massSq_abs_massiveResponse_sub_le_mass_range
#check @summable_and_tsum_massSq_abs_massiveResponse_sub_le
#print axioms summable_and_tsum_massSq_abs_massiveResponse_sub_le

end SquareIce.InfiniteVolume.StationaryModel

namespace SquareIce.FullPlaneWalk

open SquareIce InfiniteVolume InfiniteVolume.StationaryModel

#check @massSq_abs_massiveResponseTrace_mass_sub_le_mass_gap
#print axioms massSq_abs_massiveResponseTrace_mass_sub_le_mass_gap
#check @sum_massSq_abs_massiveResponseTrace_sub_le_mass_range
#print axioms sum_massSq_abs_massiveResponseTrace_sub_le_mass_range
#check @summable_and_tsum_massSq_abs_massiveResponseTrace_sub_le
#print axioms summable_and_tsum_massSq_abs_massiveResponseTrace_sub_le
#check @sum_massSq_abs_massiveResponseTrace_sub_le_four_mul_mass_range
#print axioms sum_massSq_abs_massiveResponseTrace_sub_le_four_mul_mass_range

end SquareIce.FullPlaneWalk

open scoped BigOperators Topology

noncomputable section

open SquareIce SquareIce.FullPlaneWalk
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Environment.Torus SquareIce.TorusLimit
open SquareIce.Analysis.TwoTorusPhysicalSourceObstruction

local notation "D₂" => finiteVolumeStationaryModel 2

/-- A genuinely non-dyadic infinite positive partition, with initial masses
`3, 3/2, 1, 3/4, 3/5`. -/
private def partitionMass (n : ℕ) : ℝ := 3 / ((n : ℝ) + 1)

private theorem partitionMass_pos (n : ℕ) : 0 < partitionMass n := by
  simp only [partitionMass]
  positivity

private theorem partitionMass_anti (n : ℕ) :
    partitionMass (n + 1) ≤ partitionMass n := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  simp only [partitionMass, Nat.cast_add, Nat.cast_one]
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1 + 1)
    (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
  nlinarith

private theorem massThree_pos : 0 < (3 : ℝ) := by norm_num
private theorem massThreeHalf_pos : 0 < (3 / 2 : ℝ) := by norm_num
private theorem massThreeHalf_le_three : (3 / 2 : ℝ) ≤ 3 := by norm_num

/-- The initial partition values are the intended non-dyadic masses. -/
example : partitionMass 0 = 3 ∧ partitionMass 1 = 3 / 2 ∧
    partitionMass 2 = 1 ∧ partitionMass 3 = 3 / 4 ∧ partitionMass 4 = 3 / 5 := by
  norm_num [partitionMass]

/-- The one-step mass-gap estimate applies to the nonzero physical source of
the concrete two-torus model, whose response at mass three is strictly
positive. -/
example : (D₂).phi 0 ≠ 0 ∧
    0 < (D₂).massiveResponse massThree_pos ((D₂).phi 0) ∧
    (3 / 2 : ℝ) ^ 2 *
      |(D₂).massiveResponse massThreeHalf_pos ((D₂).phi 0) -
        (D₂).massiveResponse massThree_pos ((D₂).phi 0)| ≤
      2 * (3 - 3 / 2) * ‖(D₂).phi 0‖ ^ 2 := by
  exact ⟨finiteVolume_two_phi_zero_ne_zero,
    (D₂).massiveResponse_pos massThree_pos finiteVolume_two_phi_zero_ne_zero,
    (D₂).massSq_abs_massiveResponse_mass_sub_le_mass_gap
      massThree_pos massThreeHalf_pos massThreeHalf_le_three ((D₂).phi 0)⟩

/-- Three actual source-response increments over the partition
`3 > 3/2 > 1 > 3/4` retain the lower-mass square on every term. -/
example :
    (∑ n ∈ Finset.range 3, (partitionMass (n + 1)) ^ 2 *
      |(D₂).massiveResponse (partitionMass_pos (n + 1)) ((D₂).phi 0) -
        (D₂).massiveResponse (partitionMass_pos n) ((D₂).phi 0)|) ≤
      2 * (partitionMass 0 - partitionMass 3) * ‖(D₂).phi 0‖ ^ 2 :=
  (D₂).sum_massSq_abs_massiveResponse_sub_le_mass_range ((D₂).phi 0)
    partitionMass partitionMass_pos partitionMass_anti 3

/-- The same non-dyadic three-step partition applies to the literal
anisotropic trace, with the two physical source norms visible. -/
example :
    (∑ n ∈ Finset.range 3, (partitionMass (n + 1)) ^ 2 *
      |massiveResponseTrace D₂ (partitionMass_pos (n + 1)) -
        massiveResponseTrace D₂ (partitionMass_pos n)|) ≤
      2 * (partitionMass 0 - partitionMass 3) *
        (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) :=
  sum_massSq_abs_massiveResponseTrace_sub_le_mass_range D₂
    partitionMass partitionMass_pos partitionMass_anti 3

/-- Its dimension-free budget is `4 * (3 - 3/4) = 9`; no trace
monotonicity, axis isotropy, or small-mass limit is used. -/
example :
    (∑ n ∈ Finset.range 3, (partitionMass (n + 1)) ^ 2 *
      |massiveResponseTrace D₂ (partitionMass_pos (n + 1)) -
        massiveResponseTrace D₂ (partitionMass_pos n)|) ≤ 9 := by
  have h := sum_massSq_abs_massiveResponseTrace_sub_le_four_mul_mass_range D₂
    partitionMass partitionMass_pos partitionMass_anti 3
  norm_num [partitionMass] at h ⊢
  exact h

/-- The uniform statement also covers a later, longer initial segment of the
same partition, without changing the proof or adding a mesh factor. -/
example :
    (∑ n ∈ Finset.range 17, (partitionMass (n + 1)) ^ 2 *
      |(D₂).massiveResponse (partitionMass_pos (n + 1)) ((D₂).phi 0) -
        (D₂).massiveResponse (partitionMass_pos n) ((D₂).phi 0)|) ≤
      2 * (partitionMass 0 - partitionMass 17) * ‖(D₂).phi 0‖ ^ 2 :=
  (D₂).sum_massSq_abs_massiveResponse_sub_le_mass_range ((D₂).phi 0)
    partitionMass partitionMass_pos partitionMass_anti 17

/-- The one-step trace estimate separately exposes the endpoint mass gap and
both anisotropic source norms at masses `3/2` and `3`. -/
example :
    (3 / 2 : ℝ) ^ 2 *
      |massiveResponseTrace D₂ massThreeHalf_pos -
        massiveResponseTrace D₂ massThree_pos| ≤
      2 * (3 - 3 / 2) * (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) :=
  massSq_abs_massiveResponseTrace_mass_sub_le_mass_gap D₂
    massThree_pos massThreeHalf_pos massThreeHalf_le_three

/-- The entire non-dyadic partition, not just its first three steps, has
summable lower-mass-squared source variation with exact initial-mass budget. -/
example :
    Summable (fun n : ℕ => (partitionMass (n + 1)) ^ 2 *
      |(D₂).massiveResponse (partitionMass_pos (n + 1)) ((D₂).phi 0) -
        (D₂).massiveResponse (partitionMass_pos n) ((D₂).phi 0)|) ∧
    (∑' n : ℕ, (partitionMass (n + 1)) ^ 2 *
      |(D₂).massiveResponse (partitionMass_pos (n + 1)) ((D₂).phi 0) -
        (D₂).massiveResponse (partitionMass_pos n) ((D₂).phi 0)|) ≤
      6 * ‖(D₂).phi 0‖ ^ 2 := by
  have h := (D₂).summable_and_tsum_massSq_abs_massiveResponse_sub_le
    ((D₂).phi 0) partitionMass partitionMass_pos partitionMass_anti
  rw [show partitionMass 0 = 3 by norm_num [partitionMass]] at h
  norm_num at h
  exact h

/-- The infinite literal two-axis trace variation is likewise summable on the
same non-dyadic partition, retaining both anisotropic source norms. -/
example :
    Summable (fun n : ℕ => (partitionMass (n + 1)) ^ 2 *
      |massiveResponseTrace D₂ (partitionMass_pos (n + 1)) -
        massiveResponseTrace D₂ (partitionMass_pos n)|) ∧
    (∑' n : ℕ, (partitionMass (n + 1)) ^ 2 *
      |massiveResponseTrace D₂ (partitionMass_pos (n + 1)) -
        massiveResponseTrace D₂ (partitionMass_pos n)|) ≤
      6 * (‖(D₂).phi 0‖ ^ 2 + ‖(D₂).phi 1‖ ^ 2) := by
  have h := summable_and_tsum_massSq_abs_massiveResponseTrace_sub_le D₂
    partitionMass partitionMass_pos partitionMass_anti
  rw [show partitionMass 0 = 3 by norm_num [partitionMass]] at h
  norm_num at h
  exact h
