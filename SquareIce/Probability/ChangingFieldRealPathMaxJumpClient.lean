/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingFieldRealPathMaxJump
import SquareIce.Probability.ChangingFieldQuenchedMaximalJumpClient

/-!
# Concrete raw-walk client for the literal Whitt path jump

The zero-corrector process still has the original nonzero unit raw-walk jumps.
At unit acceleration, zero continuous compensator, unit bounded horizon and
normalization `sqrt (2^n)`, the changing-field theorem gives all shifted
summable tails for the literal squared `realPathMaxJump`, and convergence to
zero of both the unsigned path maximum and its square.  This is a substantive
client of the new path dictionary, not a continuous-path zero-jump example.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.ChangingFieldRealPathMaxJump

open InfiniteVolume
open InfiniteVolume.StationaryModel
open RealizedTrajectory RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
open SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
open SquareIce.FullPlaneWalk.WhittCoordinateJump
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
open SquareIce.FullPlaneWalk.ChangingFieldMaximalJump

noncomputable section

/-- Concrete nonzero raw-walk instance of the changing-field path-jump tail.
Only the corrector is zero; no individual raw skeleton jump is erased. -/
theorem ae_quenchedRealPathMaxJump_zero_corrector_unit_dyadicScale
    (D : StationaryModel) (start : Lattice) (i : Axis) :
    ∀ᵐ ω ∂D.π, ∀ᵐ z ∂independentQuenchedLaw ω start,
      (∀ j : ℕ, Summable (fun n =>
        (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
          (fun _ => (0 : WithLp 2 (ℝ × ℝ))) (fun _ => 0) 1
          (qpaperNormalization 1 ((2 : ℝ) ^ (n + j))) ω start z i) 1) ^ 2)) ∧
      Tendsto (fun n => realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (fun _ => (0 : WithLp 2 (ℝ × ℝ))) (fun _ => 0) 1
        (qpaperNormalization 1 ((2 : ℝ) ^ n)) ω start z i) 1) atTop (𝓝 0) ∧
      Tendsto (fun n => (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (fun _ => (0 : WithLp 2 (ℝ × ℝ))) (fun _ => 0) 1
        (qpaperNormalization 1 ((2 : ℝ) ^ n)) ω start z i) 1) ^ 2) atTop (𝓝 0) := by
  apply ae_quenchedRealPathMaxJump_of_annealed
    D (fun _ _ => (0 : WithLp 2 (ℝ × ℝ))) (fun _ => 0)
    (fun _ _ => 0) (fun _ => 1)
    (fun n => qpaperNormalization 1 ((2 : ℝ) ^ n))
    (fun _ => measurable_const) (fun _ => le_refl 0) (fun _ ω => by simp)
    (fun _ => zero_lt_one) (fun _ => continuous_const) start i zero_lt_one
  simpa using summable_annealedNormalizedMaxSquaredJump_zero_corrector_unit_dyadicScale
    D start

end

end SquareIce.FullPlaneWalk.ChangingFieldRealPathMaxJump
