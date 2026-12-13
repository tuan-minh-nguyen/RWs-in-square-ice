import SquareIce.Probability.Trajectories.ClockSubordinatedContinuousDrift

/-! # Strong measurability of the rescaled walk

We take the holding values from the jump chain and set the continuous
drift to zero. The same argument covers a jump at the right endpoint.
-/

open MeasureTheory
open scoped NNReal

namespace SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

private abbrev QuenchedSample := RateTwoClockSpace × (ℕ → Choice)

/-- The scaled holding vector of the literal walk. -/
private def scaledHoldingValue (a : ℝ) (start : InfiniteVolume.Lattice)
    (z : QuenchedSample) (n : ℕ) : WithLp 2 (ℝ × ℝ) :=
  a⁻¹ • SquareIce.euclideanEmbed (walkState start z.2 n)

private lemma measurable_scaledHoldingValue (a : ℝ) (start : InfiniteVolume.Lattice)
    (n : ℕ) : Measurable (fun z : QuenchedSample => scaledHoldingValue a start z n) := by
  have hw : Measurable (fun z : QuenchedSample => walkState start z.2 n) :=
    (measurable_walkState start n).comp measurable_snd
  have he : Measurable (fun z : QuenchedSample =>
      SquareIce.euclideanEmbed (walkState start z.2 n)) :=
    (measurable_of_countable SquareIce.euclideanEmbed).comp hw
  exact (continuous_const_smul a⁻¹).measurable.comp he

/-- The rescaled walk on a positive horizon with positive time scale. -/
theorem stronglyMeasurable_scaledSquareIcePath_of_pos (U T : ℝ≥0)
    (hU : 0 < (U : ℝ)) (hT : 0 < (T : ℝ)) (a : ℝ)
    (start : InfiniteVolume.Lattice) :
    StronglyMeasurable (scaledSquareIcePath U T a start) := by
  have heq : scaledSquareIcePath U T a start =
      scaledSubordinatedPathWithDrift U T hT (scaledHoldingValue a start)
        (fun _ => 0) continuous_const := by
    funext z
    apply Subtype.ext
    funext t
    rw [scaledSubordinatedPathWithDrift_apply, add_zero,
      scaledSquareIcePath_apply_of_ne_zero (ne_of_gt (NNReal.coe_pos.mp hT))]
    rfl
  rw [heq]
  exact stronglyMeasurable_scaledSubordinatedPathWithDrift_of_pos U T hU hT _
    (measurable_scaledHoldingValue a start) _ continuous_const

/-- Strong measurability for all horizons and time and space scales. -/
theorem stronglyMeasurable_scaledSquareIcePath (U T : ℝ≥0) (a : ℝ)
    (start : InfiniteVolume.Lattice) :
    StronglyMeasurable (scaledSquareIcePath U T a start) := by
  by_cases hU : U = 0
  · subst U
    exact stronglyMeasurable_scaledSquareIcePath_horizon_zero T a start
  by_cases hT : T = 0
  · subst T
    exact stronglyMeasurable_scaledSquareIcePath_time_zero U a start
  · exact stronglyMeasurable_scaledSquareIcePath_of_pos U T
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hU))
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)) a start

end

end SquareIce.FullPlaneWalk.QuenchedJ1
