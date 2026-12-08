import SquareIce.TorusLimit.EvenTorusFiniteBoxEntropyObstruction

set_option warningAsError true

/-!
# Focused checks for the raw finite-box entropy obstruction

These examples test the nonzero scalar case and the diagonal case on the actual
unrestricted even-square finite laws. They do not construct two distinct raw
clusters or assert the open full-sequence convergence premise.
-/

open scoped BigOperators ENNReal ProbabilityTheory unitInterval Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.RawConvergence.Client

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimit.RawConvergence

noncomputable section

/-- The endpoint test has both sides nonzero and reduces to the expected
logarithmic inequality. -/
theorem scalar_endpoint_check : (1 : ℝ) / 8 ≤ Real.log 2 / 2 := by
  have h := sq_div_eight_le_negMulLog_midpoint_sub
    (x := (0 : ℝ)) (y := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.negMulLog] at h
  have hlog : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hlog] at h
  nlinarith

/-- On the diagonal, the gain vanishes for every actual finite raw torus law
and every fixed observation box. -/
theorem evenTorus_diagonal_gain (k m : ℕ) :
    midpointEntropyGain (boxLaw (shiftedColoringLaw (evenTorusProbability k)) m)
      (boxLaw (shiftedColoringLaw (evenTorusProbability k)) m) = 0 :=
  midpointEntropyGain_self _

/-- Consequently the actual finite-stage inequality has zero excess on the
 diagonal, and in particular does not assert a spurious strict separation. -/
theorem evenTorus_diagonal_mass_gap (k m : ℕ) (c : BoxColoring m) :
    (measureMass (boxLaw (shiftedColoringLaw (evenTorusProbability k)) m) c -
      measureMass (boxLaw (shiftedColoringLaw (evenTorusProbability k)) m) c) ^ 2 / 8 ≤
    midpointEntropyGain (boxLaw (shiftedColoringLaw (evenTorusProbability k)) m)
      (boxLaw (shiftedColoringLaw (evenTorusProbability k)) m) := by
  rw [evenTorus_diagonal_gain]
  norm_num

end

end SquareIce.TorusLimit.CommonLimit.RawConvergence.Client
