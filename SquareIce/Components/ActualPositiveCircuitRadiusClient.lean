import SquareIce.Components.ActualPositiveCircuitRadius

/-!
# Explicit-scale client of the positive-circuit radius transport

At `L = 512` the outer integer radius is exactly `64`. A native circuit mass
of at least `1/4` therefore gives a literal radius tail of at most `3/4`. The
second declaration checks the packaged uniform input at the explicit face
`(3,0)`.  Neither declaration constructs the external full-plane circuit law.
-/

open scoped ENNReal
open MeasureTheory ProbabilityTheory Set

namespace SquareIce
namespace ActualPositiveCircuitRadiusClient

open Components ComponentBandBridge InfiniteVolume
open ActualUniformPositiveCircuitInput

private lemma one_sub_quarter_eq_three_quarters :
    (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 := by
  have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have h34 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  rw [h14, h34, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub (1 : ℝ) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  norm_num

/-- Exact numerical specialization at the first packaged uniform-input scale. -/
theorem tail_le_three_quarters_of_quarter_circuit_mass
    (D : StationaryModel) (seed : Lattice)
    (hquarter : (1 / 4 : ℝ≥0∞) ≤
      D.π (actualNestedPositiveCircuitEvent seed 4 64)) :
    D.π {ω | ENNReal.ofReal (512 : ℝ) <
      componentRadiusTop (normalizedHeight ω) seed} ≤ 3 / 4 := by
  have hfloor : ⌊(512 : ℝ) / 8⌋₊ = 64 := by norm_num
  have hp : (1 / 4 : ℝ≥0∞) ≤
      D.π (actualNestedPositiveCircuitEvent seed 4 ⌊(512 : ℝ) / 8⌋₊) := by
    rwa [hfloor]
  have htail := measure_radius_gt_le_one_sub_of_circuit_mass_le
    D seed (show (64 : ℝ) ≤ 512 by norm_num) hp
  rw [one_sub_quarter_eq_three_quarters] at htail
  exact htail

/-- The uniform native transport at an explicit face and scale. -/
theorem explicit_face_finiteness_and_tail
    (D : StationaryModel) (P : ActualUniformPositiveCircuitInput D) :
    0 < D.π {ω | FiniteComponentAt (3, 0) ω} ∧
      D.π {ω | ENNReal.ofReal (512 : ℝ) <
        componentRadiusTop (normalizedHeight ω) (3, 0)} ≤ 1 - P.mass := by
  refine ⟨P.measure_finiteComponentAt_pos (3, 0), ?_⟩
  have htail := P.measure_radius_gt_le (3, 0)
    (show (512 : ℝ) ≤ 512 by norm_num)
  norm_num at htail ⊢
  exact htail

end ActualPositiveCircuitRadiusClient
end SquareIce
