import SquareIce.Probability.PaperQhNorm

/-!
# Nonzero analytic client for `PaperQhNorm`

The functions `V(r) = log r + 1` and `H(r) = log r` have a genuine nonzero
bounded discrepancy and logarithmic growth.  The client checks the literal
native spatial-scale ratio, including the two square roots.  It is an analytic
non-vacuity test only: it does not substitute these functions for the physical
square-ice cutoff energy.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

/-- The nonzero additive discrepancy between `log + 1` and `log` disappears
in their ratio, and the literal QIP/manuscript scales have ratio tending to
one. -/
theorem logPlusOne_qhnorm_client :
    Tendsto (fun T : ℝ≥0 =>
      paperSpatialScale (transverseEnergyAmplitude (fun r : ℝ => Real.log r + 1)) T /
        manuscriptSpatialScale Real.log T) atTop (𝓝 1) := by
  have hratio : Tendsto (fun r : ℝ => (Real.log r + 1) / Real.log r)
      atTop (𝓝 1) := by
    apply tendsto_div_nhds_one_of_bounded_sub Real.tendsto_log_atTop (K := 1)
    exact Filter.Eventually.of_forall (fun r => by simp)
  have hV : ∀ᶠ r : ℝ in atTop, 0 ≤ Real.log r + 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact add_nonneg (Real.log_nonneg hr) zero_le_one
  simpa only [paperSpatialScale_transverseEnergyAmplitude] using
    (manuscriptSpatialScale_ratio_tendsto_one
      (V := fun r : ℝ => Real.log r + 1) (H := Real.log) hratio hV)

/-- Time zero is consistently normalized to zero even before any asymptotic
positivity hypothesis is available. -/
theorem zeroTime_manuscriptSpatialScale_client (V : ℝ → ℝ) :
    manuscriptSpatialScale V 0 = 0 := by
  simp [manuscriptSpatialScale]

end
end SquareIce.FullPlaneWalk.QuenchedJ1
