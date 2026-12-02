import SquareIce.Analysis.O2SecondScalarMassMatchedSaturation

set_option warningAsError true

/-! Native numerical and sequential clients of the moving-frequency saturation. -/

open scoped Topology
open Filter
open SquareIce MassiveMultiplier

namespace SquareIce.MassiveMultiplier.SecondScalarMassMatchedSaturation.Client

noncomputable section

/-- At mass one, the saturating period coordinate is exactly `1/6`. -/
theorem massMatchedFrequency_one : massMatchedFrequency (1 : ℝ) = 1 / 6 := by
  have hmem : Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have ha : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 :=
    Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six hmem
  unfold massMatchedFrequency
  norm_num [Real.sqrt_one]
  rw [ha]
  field_simp [Real.pi_ne_zero]

/-- The reciprocal masses satisfy every premise of the no-operator-norm-limit
obstruction, with the standard normalization `1/(n+1)`. -/
theorem reciprocalMass_not_tendsto_secondFamilyMultiplierOperator_zero :
    ¬ Tendsto (fun n : ℕ => secondFamilyMultiplierOperator
      (1 / ((n : ℝ) + 1)) (by positivity)) atTop (𝓝 0) := by
  apply not_tendsto_secondFamilyMultiplierOperator_zero
    (fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => by positivity)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

example : ‖secondFamilyMultiplierOperator (1 : ℝ) (by norm_num)‖ = 1 :=
  norm_secondFamilyMultiplierOperator (by norm_num) (by norm_num)

example : massiveLambda (2 * Real.pi * 1) (2 * Real.pi * (1 / 6 : ℝ)) = 1 := by
  rw [← massMatchedFrequency_one]
  exact massiveLambda_massMatched (by norm_num) (by norm_num)

end

end SquareIce.MassiveMultiplier.SecondScalarMassMatchedSaturation.Client
