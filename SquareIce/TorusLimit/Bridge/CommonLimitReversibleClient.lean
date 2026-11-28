import SquareIce.TorusLimit.Bridge.CommonLimitClient

/-!
Downstream reversible application of the actual common-limit certificate.
Raw rectangles, Ray--Spinka uniqueness and positive-log DCHLRR remain the
three explicit external mathematical premises.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.Bridge

open InfiniteVolume EnvironmentCompact
open SquareIce.Analysis.ReversibleGeometricLog
open SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight
open SquareIce.TorusLimit.E1
open SquareIce.TorusLimit.E1.BalancedPlaneLimit
open SquareIce.TorusLimit.StoppedWalkHeightVariance
open SquareIce.TorusLimit.CommonTorusLimitReversible
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy

noncomputable section

/-- Stopped-walk-radius logarithmic height variance on the actual common model. -/
theorem log_heightVariance_on_stoppedWalkRadius (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : Lattice,
      K⁻¹ * Real.log (1 + stoppedWalkRadius z) ≤
          V (commonLimitCertificate H U).balancedPlaneLimit.model z ∧
        V (commonLimitCertificate H U).balancedPlaneLimit.model z ≤
          (2 * K) * Real.log (1 + stoppedWalkRadius z) := by
  exact (commonLimitCertificate H U).log_heightVariance_on_stoppedWalkRadius hinput

/-- Conditional reversible logarithmic growth on both original axes of the same
model.  In particular `K` is chosen before `lambda` and is not rescaled. -/
theorem components_hMinusEnergy_log_growth (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ {lambda : ℝ} (hlambda : 0 < lambda),
      lambda ≤ 1 / 2 → 72 * K ≤ Real.log lambda⁻¹ →
      (K⁻¹ / 144 * Real.log lambda⁻¹ ≤
          (commonLimitCertificate H U).balancedPlaneLimit.model.dissipativeSkewPair.hMinusEnergy
            hlambda ((commonLimitCertificate H U).balancedPlaneLimit.model.phi 0) ∧
        (commonLimitCertificate H U).balancedPlaneLimit.model.dissipativeSkewPair.hMinusEnergy
            hlambda ((commonLimitCertificate H U).balancedPlaneLimit.model.phi 0) ≤
          (2 * K) * Real.log lambda⁻¹) ∧
      (K⁻¹ / 144 * Real.log lambda⁻¹ ≤
          (commonLimitCertificate H U).balancedPlaneLimit.model.dissipativeSkewPair.hMinusEnergy
            hlambda ((commonLimitCertificate H U).balancedPlaneLimit.model.phi 1) ∧
        (commonLimitCertificate H U).balancedPlaneLimit.model.dissipativeSkewPair.hMinusEnergy
            hlambda ((commonLimitCertificate H U).balancedPlaneLimit.model.phi 1) ≤
          (2 * K) * Real.log lambda⁻¹) := by
  exact (commonLimitCertificate H U).components_hMinusEnergy_log_growth hinput

end
end SquareIce.TorusLimit.CommonLimit.Bridge
