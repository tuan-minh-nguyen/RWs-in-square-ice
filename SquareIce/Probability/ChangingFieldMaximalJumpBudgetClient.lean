import SquareIce.Probability.ChangingFieldMaximalJumpBudget

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ChangingFieldMaximalJump

open InfiniteVolume
open InfiniteVolume.StationaryModel
open CorrectedMaximalSquaredJump

noncomputable section

/-- A non-wrapper raw-walk client: with zero corrector the skeleton jumps are
still the original unit spatial jumps.  The new two-stage estimate and its
integrability proof apply at unit time and normalization; the explicit coarse
fourth-moment majorant turns the conclusion into the numerical bound `4`.
This is not a changing-cell statistics theorem. -/
theorem annealedNormalizedMaxSquaredJump_zero_corrector_unit_budget
    (D : StationaryModel) (start : Lattice) :
    annealedNormalizedMaxSquaredJump D (fun _ => (0 : WithLp 2 (ℝ × ℝ)))
      start 1 1 ≤ 4 := by
  let u : Environment → WithLp 2 (ℝ × ℝ) := fun _ => 0
  have hu : Measurable u := measurable_const
  have hbound : ∀ ω, ‖u ω‖ ≤ (0 : ℝ) := by intro ω; simp [u]
  have h := (integrable_and_annealedNormalizedMaxSquaredJump_le_sqrt
    D hu (le_refl 0) hbound start 1 1 zero_le_one).2
  have hmoment := fullPlaneAnnealedCorrectedFourthJumpMoment_le
    D hu (le_refl 0) hbound start 1
  have hzero : environmentFourthMoment D u = 0 := by simp [environmentFourthMoment, u]
  rw [hzero, TorusWalk.timeCut_of_nonneg zero_le_one] at hmoment
  norm_num at hmoment
  change annealedNormalizedMaxSquaredJump D u start 1 1 ≤ 4
  calc
    _ ≤ Real.sqrt (fullPlaneAnnealedCorrectedFourthJumpMoment D u start 1 / 1 ^ 4) := h
    _ ≤ Real.sqrt 16 := Real.sqrt_le_sqrt (by simpa using hmoment)
    _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end

end SquareIce.FullPlaneWalk.ChangingFieldMaximalJump

#print axioms SquareIce.FullPlaneWalk.ChangingFieldMaximalJump.annealedNormalizedMaxSquaredJump_zero_corrector_unit_budget

#check @SquareIce.FullPlaneWalk.ChangingFieldMaximalJump.annealedNormalizedMaxSquaredJump_zero_corrector_unit_budget
