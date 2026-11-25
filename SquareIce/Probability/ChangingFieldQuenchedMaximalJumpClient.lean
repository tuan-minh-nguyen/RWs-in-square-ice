/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingFieldQuenchedMaximalJump

/-!
# Concrete zero-corrector client for quenched maximal jumps

The raw skeleton is still the original unit-jump walk when the corrector is
zero. At unit time and normalization `sqrt s`, the annealed expected maximal
normalized squared jump is at most `4 / s`. Along `s_n = 2^n`, the new general
Tonelli theorem therefore gives summable shifted quenched expectations and
summable shifted pathwise maximal jumps, with pathwise convergence to zero.
This client tests the general changing-corrector theorem on a genuine raw walk;
it does not instantiate the unresolved sharp changing-cell statistics.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ChangingFieldMaximalJump

open InfiniteVolume
open InfiniteVolume.StationaryModel
open RealizedTrajectory RealizedTrajectory.Canonical
open CorrectedMaximalSquaredJump
open QuenchedChangingField

noncomputable section

/-- Unit-time zero-corrector budget at the literal normalization `sqrt s`.
The nonzero unit skeleton jumps are retained; only the corrector vanishes. -/
theorem annealedNormalizedMaxSquaredJump_zero_corrector_unit_scaled_le
    (D : StationaryModel) (start : Lattice) {s : ℝ} (hs : 0 < s) :
    annealedNormalizedMaxSquaredJump D (fun _ => (0 : WithLp 2 (ℝ × ℝ)))
      start 1 (qpaperNormalization 1 s) ≤ 4 / s := by
  let u : Environment → WithLp 2 (ℝ × ℝ) := fun _ => 0
  have hu : Measurable u := measurable_const
  have hbound : ∀ ω, ‖u ω‖ ≤ (0 : ℝ) := by intro ω; simp [u]
  have hmax := (integrable_and_annealedNormalizedMaxSquaredJump_le_sqrt
    D hu (le_refl 0) hbound start 1 (qpaperNormalization 1 s) zero_le_one).2
  have hmoment := fullPlaneAnnealedCorrectedFourthJumpMoment_le
    D hu (le_refl 0) hbound start 1
  have hzero : environmentFourthMoment D u = 0 := by simp [environmentFourthMoment, u]
  rw [hzero, TorusWalk.timeCut_of_nonneg zero_le_one] at hmoment
  norm_num at hmoment
  rw [qpaperNormalization_pow_four zero_le_one hs.le, one_mul] at hmax
  change annealedNormalizedMaxSquaredJump D u start 1 (qpaperNormalization 1 s) ≤ 4 / s
  calc
    _ ≤ Real.sqrt (fullPlaneAnnealedCorrectedFourthJumpMoment D u start 1 / s ^ 2) := hmax
    _ ≤ Real.sqrt (16 / s ^ 2) := Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right hmoment (sq_nonneg s))
    _ = 4 / s := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 16), Real.sqrt_sq hs.le,
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]

/-- A concrete summable annealed input with zero corrector, unit time and
increasing literal physical normalization `sqrt (2^n)`. -/
theorem summable_annealedNormalizedMaxSquaredJump_zero_corrector_unit_dyadicScale
    (D : StationaryModel) (start : Lattice) :
    Summable (fun n : ℕ => annealedNormalizedMaxSquaredJump D
      (fun _ => (0 : WithLp 2 (ℝ × ℝ))) start 1
      (qpaperNormalization 1 ((2 : ℝ) ^ n))) := by
  have hmajor : Summable (fun n : ℕ => 4 * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left 4
  apply hmajor.of_nonneg_of_le
  · intro n
    exact annealedNormalizedMaxSquaredJump_nonneg _ _ _ _ _
  · intro n
    calc
      _ ≤ 4 / (2 : ℝ) ^ n :=
        annealedNormalizedMaxSquaredJump_zero_corrector_unit_scaled_le
          D start (pow_pos (by norm_num) n)
      _ = 4 * (1 / 2 : ℝ) ^ n := by simp [div_eq_mul_inv]

/-- **Concrete quenched path client.**  For the nonzero raw unit-jump skeleton
with zero corrector, unit time and normalization `sqrt (2^n)`, almost every
environment has every shifted quenched-expectation tail summable. On one common
path event for each such environment, every shifted actual maximal-jump tail is
summable and the unshifted actual maximal normalized squared jumps vanish. -/
theorem ae_quenchedMaxSquaredJump_zero_corrector_unit_dyadicScale
    (D : StationaryModel) (start : Lattice) :
    ∀ᵐ ω ∂D.π,
      (∀ j : ℕ, Summable (fun n => ∫ z, canonicalNormalizedMaxSquaredJump
        (fun _ => (0 : WithLp 2 (ℝ × ℝ))) ω start 1
        (qpaperNormalization 1 ((2 : ℝ) ^ (n + j))) z
        ∂independentQuenchedLaw ω start)) ∧
      (∀ᵐ z ∂independentQuenchedLaw ω start,
        (∀ j : ℕ, Summable (fun n => canonicalNormalizedMaxSquaredJump
          (fun _ => (0 : WithLp 2 (ℝ × ℝ))) ω start 1
          (qpaperNormalization 1 ((2 : ℝ) ^ (n + j))) z)) ∧
        Tendsto (fun n => canonicalNormalizedMaxSquaredJump
          (fun _ => (0 : WithLp 2 (ℝ × ℝ))) ω start 1
          (qpaperNormalization 1 ((2 : ℝ) ^ n)) z) atTop (𝓝 0)) := by
  apply ae_quenchedMaxSquaredJump_summable_and_tendsto_of_annealed
    D (fun _ _ => (0 : WithLp 2 (ℝ × ℝ))) (fun _ => 0)
    (fun _ => measurable_const) (fun _ => le_refl 0)
    (fun _ ω => by simp) start (fun _ => 1)
    (fun n => qpaperNormalization 1 ((2 : ℝ) ^ n)) (fun _ => zero_le_one)
  exact summable_annealedNormalizedMaxSquaredJump_zero_corrector_unit_dyadicScale D start

end

end SquareIce.FullPlaneWalk.ChangingFieldMaximalJump
