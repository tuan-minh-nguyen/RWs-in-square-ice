import SquareIce.Analysis.Multipliers.StreamGradientEqMul3
import SquareIce.InfiniteVolume.StreamGradientEqMul1MassUniform

/-!
# Mass-uniform finite-`p` `eq:mul3`

The translated-difference identities in `StreamGradientEqMul3` reduce the
four-direction estimate to `eq:mul1` on each translated input.  The
mass-uniform finite-`p` corrector bounds in `StreamGradientEqMul1MassUniform`
therefore give the same `eq:mul3` estimate at every finite `1 < p < ∞`.

The conclusion uses the genuine checkerboard-augmented action and the full
four-face `PiLp` norm.  Its constant depends only on `p`, not on the mass.
This is the gradient/difference estimate of `lem:mult`; it is not the scalar
corrector `eq:mul2`, a cell Moser estimate, or a QIP theorem.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.MassiveHeat

set_option maxHeartbeats 800000

noncomputable section

/-- **Actual finite-`p`, mass-uniform `eq:mul3`, first stream corrector.**
The four translated differences are controlled by the literal nearest-
neighbour input seminorm, with the same exponent-only constant as `eq:mul1`. -/
theorem streamGradientEqMul3OneFiniteP
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    (∑ a ∈ cardinalDirectionFinset,
      ‖phaseFaceDifferenceLp D (p : ℝ≥0∞) (directionVector a)
        (phaseFaceMapLp D (p : ℝ≥0∞) (streamCorrectorOne D p μ ψ))‖) ≤
      streamGradientMassUniformConstant (p : ℝ≥0∞) *
        nearestNeighbourInputSeminorm D (p : ℝ≥0∞) ψ :=
  sum_phaseFaceDifference_streamCorrectorOne_le_of_mul1
    D (p : ℝ≥0∞) hμ _ (norm_correctorOne_vector_massUniform D p hp hμ) ψ

/-- **Actual finite-`p`, mass-uniform `eq:mul3`, second stream corrector.** -/
theorem streamGradientEqMul3TwoFiniteP
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    (∑ a ∈ cardinalDirectionFinset,
      ‖phaseFaceDifferenceLp D (p : ℝ≥0∞) (directionVector a)
        (phaseFaceMapLp D (p : ℝ≥0∞) (streamCorrectorTwo D p μ ψ))‖) ≤
      streamGradientMassUniformConstant (p : ℝ≥0∞) *
        nearestNeighbourInputSeminorm D (p : ℝ≥0∞) ψ :=
  sum_phaseFaceDifference_streamCorrectorTwo_le_of_mul1
    D (p : ℝ≥0∞) hμ _ (norm_correctorTwo_vector_massUniform D p hp hμ) ψ

/-- The input seminorm has the expected zero-vector normalization. -/
@[simp] theorem nearestNeighbourInputSeminorm_zero
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    nearestNeighbourInputSeminorm D p (0 : Lp ℂ p (law D)) = 0 := by
  simp [nearestNeighbourInputSeminorm]

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3
