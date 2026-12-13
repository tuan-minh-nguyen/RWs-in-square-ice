import SquareIce.TorusLimit.E1BothWindingHeightVariance
import SquareIce.Analysis.Reversible.ReversibleGeometricBridge

/-!
# Euclidean stopped-walk form of the balanced-plane height estimate

The existing same-law DCHLRR transport is stated with Manhattan displacement.
This file compares the two regularized logarithmic scales and keeps the actual
`ReversibleHeight.V E.model` moment and the `hp`/`hinput` assumptions explicit.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.StoppedWalkHeightVariance

open InfiniteVolume EnvironmentCompact
open SquareIce.Analysis.ReversibleGeometricLog
open SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight

noncomputable section

/-- Squared Euclidean displacement is at most squared Manhattan displacement. -/
theorem sqNorm_le_l1Distance_sq (z : Lattice) :
    sqNorm z ≤ (l1Distance z 0 : ℝ) ^ 2 := by
  simp only [l1Distance, Prod.fst_zero, Prod.snd_zero, sub_zero, Nat.cast_add,
    Nat.cast_natAbs, Int.cast_abs, sqNorm]
  have hx : |(z.1 : ℝ)| ^ 2 = (z.1 : ℝ) ^ 2 := sq_abs _
  have hy : |(z.2 : ℝ)| ^ 2 = (z.2 : ℝ) ^ 2 := sq_abs _
  nlinarith [mul_nonneg (abs_nonneg (z.1 : ℝ)) (abs_nonneg (z.2 : ℝ))]

/-- The Euclidean stopped-walk radius is at most Manhattan displacement. -/
theorem stoppedWalkRadius_le_l1Distance (z : Lattice) :
    stoppedWalkRadius z ≤ (l1Distance z 0 : ℝ) := by
  have hr : 0 ≤ stoppedWalkRadius z := Real.sqrt_nonneg _
  have hl : 0 ≤ (l1Distance z 0 : ℝ) := Nat.cast_nonneg _
  have hsq := sqNorm_le_l1Distance_sq z
  rw [← stoppedWalkRadius_sq z] at hsq
  nlinarith

/-- Manhattan displacement is at most twice the Euclidean stopped-walk radius. -/
theorem l1Distance_le_two_stoppedWalkRadius (z : Lattice) :
    (l1Distance z 0 : ℝ) ≤ 2 * stoppedWalkRadius z := by
  have hr : 0 ≤ stoppedWalkRadius z := Real.sqrt_nonneg _
  have hl : 0 ≤ (l1Distance z 0 : ℝ) := Nat.cast_nonneg _
  have hsq := SquareIce.Analysis.ReversibleGeometricBridge.l1Distance_sq_le_two_sqNorm z
  rw [← stoppedWalkRadius_sq z] at hsq
  nlinarith

/-- Lower comparison of the two regularized logarithmic scales. -/
theorem log_one_add_stoppedWalkRadius_le_logL1Distance (z : Lattice) :
    Real.log (1 + stoppedWalkRadius z) ≤ logL1Distance z 0 := by
  unfold logL1Distance
  apply Real.log_le_log (by
    have : 0 ≤ stoppedWalkRadius z := Real.sqrt_nonneg _
    linarith)
  simpa only [add_comm] using add_le_add_left (stoppedWalkRadius_le_l1Distance z) 1

/-- Upper comparison, with the exact factor two proved at the log(1+r) level. -/
theorem logL1Distance_le_two_log_one_add_stoppedWalkRadius (z : Lattice) :
    logL1Distance z 0 ≤ 2 * Real.log (1 + stoppedWalkRadius z) := by
  have hr : 0 ≤ stoppedWalkRadius z := Real.sqrt_nonneg _
  have hmetric := l1Distance_le_two_stoppedWalkRadius z
  have hsquare : 1 + (l1Distance z 0 : ℝ) ≤ (1 + stoppedWalkRadius z) ^ 2 := by
    nlinarith [sq_nonneg (stoppedWalkRadius z)]
  have hlog := Real.log_le_log (show 0 < 1 + (l1Distance z 0 : ℝ) by positivity) hsquare
  simpa only [logL1Distance, Real.log_pow, Nat.cast_ofNat] using hlog

end

end SquareIce.TorusLimit.StoppedWalkHeightVariance

namespace SquareIce.TorusLimit.E1.BalancedPlaneLimit

open InfiniteVolume EnvironmentCompact
open SquareIce.Analysis.ReversibleGeometricLog
open SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight
open SquareIce.TorusLimit.StoppedWalkHeightVariance

noncomputable section

/-- Exact stopped-walk-radius form of the existing same-law torus/DCHLRR
height transfer. No new height bound or stationary law is introduced. -/
theorem log_heightVariance_on_stoppedWalkRadius
    (E : BalancedPlaneLimit)
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1))
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : Lattice,
      c * Real.log (1 + stoppedWalkRadius z) ≤ V E.model z ∧
        V E.model z ≤ C * Real.log (1 + stoppedWalkRadius z) := by
  obtain ⟨K, hK, hvar⟩ :=
    E.log_heightVariance_of_horizontalProbability_tendsto_one hp hinput
  refine ⟨K⁻¹, 2 * K, inv_pos.mpr hK, mul_pos (by norm_num) hK, ?_⟩
  intro z
  have h := hvar z 0
  change K⁻¹ * logL1Distance z 0 ≤ V E.model z ∧
    V E.model z ≤ K * logL1Distance z 0 at h
  constructor
  · exact (mul_le_mul_of_nonneg_left
      (log_one_add_stoppedWalkRadius_le_logL1Distance z) (inv_nonneg.mpr hK.le)).trans h.1
  · calc
      V E.model z ≤ K * logL1Distance z 0 := h.2
      _ ≤ K * (2 * Real.log (1 + stoppedWalkRadius z)) :=
        mul_le_mul_of_nonneg_left
          (logL1Distance_le_two_log_one_add_stoppedWalkRadius z) hK.le
      _ = (2 * K) * Real.log (1 + stoppedWalkRadius z) := by ring

end

end SquareIce.TorusLimit.E1.BalancedPlaneLimit
