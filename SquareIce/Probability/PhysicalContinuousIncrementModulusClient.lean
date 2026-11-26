import SquareIce.Probability.PhysicalContinuousIncrementModulus

/-!
# Nonconstant client of the lag-sensitive continuous corridor

The client uses the genuine corrected vector path on the nonzero interval
`[1,3/2]`, with nontrivial amplitude `2` and crossing threshold `1`.  It adds
no moment, reconstruction, stationarity, or vanishing-residue hypothesis.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.PhysicalContinuousIncrementModulusClient

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.PhysicalContinuousIncrementModulus

/-- Actual continuous-path client on a strictly positive-length interval. -/
theorem normalized_corridor_positive_lag_client
    (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    (independentQuenchedLaw ω start).real {z | ∃ u : ℝ≥0,
      (1 : ℝ≥0) ≤ u ∧ u ≤ (3 / 2 : ℝ≥0) ∧
      (1 : ℝ) < ‖realizedCorrectedVectorIncrement F ω start 1 u z‖ ^ 2 / 2 ^ 2} ≤
      correctedVectorIncrementLagEnvelope F ω start 1 (3 / 2) /
        ((1 : ℝ) * 2 ^ 2) := by
  exact measureReal_normalizedCorrectedIntervalCrossing_le_vectorLagEnvelope
    F ω start (by norm_num) (by exact_mod_cast (show (1 : ℝ) ≤ 3 / 2 by norm_num))
    (by norm_num) (by norm_num)

end

end SquareIce.FullPlaneWalk.PhysicalContinuousIncrementModulusClient
