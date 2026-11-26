/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingFieldWhittFourthJump
import SquareIce.Probability.ActualTiledCorrectorJumpCondition

/-!
# A fixed tiled-corrector client of the direct `(qjump)` bridge

The corrector is the literal offset-marginal tiled potential, not a replaced
or frozen observable. Its uniform band makes both annealed fourth-moment
series geometric at the dyadic paper scale. The resulting process-jump event
therefore concerns the actual corrected walk, including its original nonzero
unit spatial jumps, at every positive real horizon.

This remains a fixed-corrector client: it supplies no growing-cell estimate,
predictable bracket, tightness or QIP conclusion.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.ChangingFieldWhittFourthJump

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

noncomputable section

/-- **Actual fixed tiled-corrector client.** At `Tₙ = 2ⁿ` and the literal
paper normalization `aₙ = √(Tₙs)`, the existing fourth-moment bound proves all
integer-horizon budgets required by the direct bridge. The conclusion is the
AE quenched Whitt process-jump condition for the literal continuous corrected
walk on every positive real horizon. -/
theorem ae_correctedProcessJumpCondition_tiledTrial_qpaper_dyadic
    (D : StationaryModel) (G : FiniteRangeFaceField) (R : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : FiniteCell.Datum2)
    (start : Lattice) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂D.π, CorrectedProcessJumpCondition
      (fun _ => tiledTrialVector D G R ν hν P Q)
      (fun n => (2 : ℝ) ^ n)
      (fun n => qpaperNormalization ((2 : ℝ) ^ n) s) ω start := by
  let _ : Nonempty Environment := nonempty_of_isProbabilityMeasure D.π
  let V : ℕ → Environment → WithLp 2 (ℝ × ℝ) := fun _ =>
    tiledTrialVector D G R ν hν P Q
  let W : ℕ → ℝ := fun _ => tiledTrialVectorBand G R ν hν P Q
  have hV : ∀ n, Measurable (V n) := fun _ =>
    measurable_tiledTrialVector D G R ν hν P Q
  have hW : ∀ n, 0 ≤ W n := fun _ =>
    tiledTrialVectorBand_nonneg D G R ν hν P Q (Classical.choice inferInstance)
  have hVW : ∀ n ω, ‖V n ω‖ ≤ W n := fun _ _ =>
    norm_tiledTrialVector_le_tiledTrialVectorBand D G R ν hν P Q _
  have hsum (q : ℕ) : Summable (fun n =>
      fullPlaneAnnealedCorrectedFourthJumpMoment D (V n) start ((2 : ℝ) ^ n * (q : ℝ)) /
        qpaperNormalization ((2 : ℝ) ^ n) s ^ 4) := by
    apply summable_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_dyadic
      D V W hV hW hVW start (fun _ => s) (Nat.cast_nonneg q) (fun _ => hs)
    · exact summable_one_div_two_pow_mul_sq s
    · exact summable_const_div_two_pow_mul_sq
        (environmentFourthMoment D (tiledTrialVector D G R ν hν P Q)) s
  exact ae_correctedProcessJumpCondition_of_annealed_fourthMoment_integer_horizons
    D V W (fun n => (2 : ℝ) ^ n)
    (fun n => qpaperNormalization ((2 : ℝ) ^ n) s)
    hV hW hVW (fun n => pow_pos (by norm_num) n) start hsum

end

end SquareIce.FullPlaneWalk.ChangingFieldWhittFourthJump
