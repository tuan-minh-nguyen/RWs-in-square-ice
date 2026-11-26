import SquareIce.Probability.PlanarBrownianModel

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1.BrownianClient

open InfiniteVolume

noncomputable section

/-- The constructed model is a nontrivial client of the QIP endpoint-moment
transport: its bounded-horizon terminal cross moment has exactly the standard
Brownian covariance, including the zero-horizon edge case. -/
theorem integral_standardBrownianTerminalCross_modelOfReal {Ω : Type}
    [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : IsBrownianReal B P) (U : ℝ≥0) (i j : Axis) :
    (∫ ω, standardBrownianTerminalCross (standardPlanarBrownianModelOfReal B P hB)
      U i j ω ∂(standardPlanarBrownianModelOfReal B P hB).P) =
      if i = j then (U : ℝ) else 0 := by
  exact integral_standardBrownianTerminalCross
    (standardPlanarBrownianModelOfReal B P hB) U i j

/-- At a fixed positive time the constructed first coordinate therefore has
nonzero variance. This is a non-vacuity check, not an assertion about the
square-ice walk or its physical scale. -/
theorem variance_standardPlanarBrownianModelOfReal_eval_zero {Ω : Type}
    [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : IsBrownianReal B P) (t : ℝ≥0) :
    Var[(standardPlanarBrownianModelOfReal B P hB).B 0 t;
      (standardPlanarBrownianModelOfReal B P hB).P] = (t : ℝ) := by
  have h := (standardPlanarBrownianModelOfReal B P hB).isStandard.covariance 0 0 t t
  have hm := (standardPlanarBrownianModelOfReal B P hB).isStandard.mean 0 t
  have hi := (hasLaw_standardPlanarBrownianModelOfReal_eval B P hB 0 t).hasGaussianLaw.memLp_two
  rw [covariance_eq_sub hi hi, hm, zero_mul, sub_zero] at h
  have hvar : Var[(standardPlanarBrownianModelOfReal B P hB).B 0 t;
      (standardPlanarBrownianModelOfReal B P hB).P] =
      ∫ ω, ((standardPlanarBrownianModelOfReal B P hB).B 0 t ω) ^ 2 ∂
        (standardPlanarBrownianModelOfReal B P hB).P := by
    rw [variance_eq_sub hi, hm]
    simp [pow_two]
  rw [hvar]
  simpa [pow_two] using h


/-- Non-vacuity at strictly positive time: the first coordinate of the
constructed planar model has strictly positive variance. -/
theorem variance_standardPlanarBrownianModelOfReal_eval_zero_pos {Ω : Type}
    [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) :
    0 < Var[(standardPlanarBrownianModelOfReal B P hB).B 0 t;
      (standardPlanarBrownianModelOfReal B P hB).P] := by
  rw [variance_standardPlanarBrownianModelOfReal_eval_zero B P hB t]
  exact_mod_cast ht

end
end SquareIce.FullPlaneWalk.QuenchedJ1.BrownianClient
