import SquareIce.TorusLimit.BalancedPlaneHighProbability
import SquareIce.TorusLimit.DCHLRRLogConversion
import SquareIce.TorusLimit.StoppedWalkHeightVariance
import SquareIce.Analysis.Reversible.BalancedPlaneReversibleTranspose

/-!
# Common square-ice torus limit: reversible assembly

This module contains only the assembly after the finite entropy argument. Its
certificate records full convergence of the three actual positive-even-square
families to one and the same law. It does not assert or prove that certificate.
In particular, no winding probability is asked to tend to one, no uniform
slice lower bound occurs, and the raw limit is not used to replace either
conditioned limit.

The raw limit supplies transposition. The balanced and both-zero-winding
limits respectively construct the single `E1.BalancedPlaneLimit` and transfer
DCHLRR to that same model. The rest is the existing radius comparison and
reversible geometric-time theorem.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonTorusLimitReversible

open InfiniteVolume EnvironmentCompact
open SquareIce.Analysis.BalancedPlaneReversibleTranspose
open SquareIce.Analysis.ReversibleGeometricLog
open SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight
open SquareIce.TorusLimit.E1
open SquareIce.TorusLimit.E1.BalancedPlaneLimit
open SquareIce.TorusLimit.StoppedWalkHeightVariance

noncomputable section

/-- The output to be supplied by the finite entropy and uniqueness argument.

The index `k` in all three families denotes actual side length `2 * (k + 1)`.
The common law is one `ProbabilityMeasure Environment`; no separately chosen
stationary measure or merely coincident one-dimensional marginals occur. -/
structure CommonLimitCertificate where
  law : ProbabilityMeasure Environment
  raw_limit : Tendsto torusProbability atTop (𝓝 law)
  balanced_limit : Tendsto balancedProbability atTop (𝓝 law)
  zeroWinding_limit : Tendsto zeroWindingProbability atTop (𝓝 law)

/-- Combine the sourced arbitrary-rectangle limit with the two limits produced
by the entropy argument. This does not condition the raw limit by a
high-probability event. -/
def of_rectangularTorusLimit (H : RectangularTorusLimitInput)
    (hbal : Tendsto balancedProbability atTop (𝓝 H.law))
    (hzero : Tendsto zeroWindingProbability atTop (𝓝 H.law)) :
    CommonLimitCertificate where
  law := H.law
  raw_limit := H.torus_tendsto
  balanced_limit := hbal
  zeroWinding_limit := hzero

namespace CommonLimitCertificate

/-- The one full-plane E1 model used by every conclusion below. Transposition
is transported from the raw torus sequence; reflection is derived by the
existing balanced-limit constructor. -/
def balancedPlaneLimit (H : CommonLimitCertificate) : E1.BalancedPlaneLimit := by
  apply E1.BalancedPlaneLimit.of_balancedLimit_and_transpose H.law H.balanced_limit
  apply measurePreserving_transpose_of_torus_cluster (φ := id)
  simpa only [Function.comp_id] using H.raw_limit

/-- The raw positive-even-square sequence tends to the law of the constructed
E1 model, by definitional identification of that law with the certificate law. -/
theorem torus_tendsto (H : CommonLimitCertificate) :
    Tendsto torusProbability atTop (𝓝 H.balancedPlaneLimit.law) :=
  H.raw_limit

/-- The balanced positive-even-square sequence tends to the same model law. -/
theorem balanced_tendsto (H : CommonLimitCertificate) :
    Tendsto balancedProbability atTop (𝓝 H.balancedPlaneLimit.law) :=
  H.balanced_limit

/-- The both-zero-winding positive-even-square sequence also tends to that
model law. This is an input to the DCHLRR transfer, not a consequence of a
horizontal-period probability tending to one. -/
theorem zeroWinding_tendsto (H : CommonLimitCertificate) :
    Tendsto zeroWindingProbability atTop (𝓝 H.balancedPlaneLimit.law) :=
  H.zeroWinding_limit

/-- DCHLRR followed by the exact ℓ1/Euclidean-radius comparisons, all at the
single model constructed from the common-limit certificate. -/
theorem log_heightVariance_on_stoppedWalkRadius (H : CommonLimitCertificate)
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : Lattice,
      K⁻¹ * Real.log (1 + stoppedWalkRadius z) ≤
          V H.balancedPlaneLimit.model z ∧
        V H.balancedPlaneLimit.model z ≤
          (2 * K) * Real.log (1 + stoppedWalkRadius z) := by
  obtain ⟨K, hK, hvar⟩ :=
    zeroWinding_log_height_variance_of_dchlrr_of_cluster
      (π := H.law) (φ := id) strictMono_id
      (by simpa only [Function.comp_id] using H.zeroWinding_limit) hinput
  refine ⟨K, hK, fun z => ?_⟩
  have h := hvar z 0
  change K⁻¹ * logL1Distance z 0 ≤ V H.balancedPlaneLimit.model z ∧
    V H.balancedPlaneLimit.model z ≤ K * logL1Distance z 0 at h
  constructor
  · exact (mul_le_mul_of_nonneg_left
      (log_one_add_stoppedWalkRadius_le_logL1Distance z)
      (inv_nonneg.mpr hK.le)).trans h.1
  · calc
      V H.balancedPlaneLimit.model z ≤ K * logL1Distance z 0 := h.2
      _ ≤ K * (2 * Real.log (1 + stoppedWalkRadius z)) :=
        mul_le_mul_of_nonneg_left
          (logL1Distance_le_two_log_one_add_stoppedWalkRadius z) hK.le
      _ = (2 * K) * Real.log (1 + stoppedWalkRadius z) := by ring

/-- Conditional reversible logarithmic growth on both original drift axes.

For every common-limit certificate and sourced positive-log DCHLRR input there
is a constant `K > 0` such that, whenever `0 < lambda ≤ 1/2` and
`72 * K ≤ log lambda⁻¹`, the two original `hMinusEnergy` values lie between
`(K⁻¹ / 144) * log lambda⁻¹` and `(2 * K) * log lambda⁻¹`. No variance bound is
an additional premise: it is obtained above from the same zero-winding limit. -/
theorem components_hMinusEnergy_log_growth (H : CommonLimitCertificate)
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ {lambda : ℝ} (hlambda : 0 < lambda),
      lambda ≤ 1 / 2 → 72 * K ≤ Real.log lambda⁻¹ →
      (K⁻¹ / 144 * Real.log lambda⁻¹ ≤
          H.balancedPlaneLimit.model.dissipativeSkewPair.hMinusEnergy
            hlambda (H.balancedPlaneLimit.model.phi 0) ∧
        H.balancedPlaneLimit.model.dissipativeSkewPair.hMinusEnergy
            hlambda (H.balancedPlaneLimit.model.phi 0) ≤
          (2 * K) * Real.log lambda⁻¹) ∧
      (K⁻¹ / 144 * Real.log lambda⁻¹ ≤
          H.balancedPlaneLimit.model.dissipativeSkewPair.hMinusEnergy
            hlambda (H.balancedPlaneLimit.model.phi 1) ∧
        H.balancedPlaneLimit.model.dissipativeSkewPair.hMinusEnergy
            hlambda (H.balancedPlaneLimit.model.phi 1) ≤
          (2 * K) * Real.log lambda⁻¹) := by
  obtain ⟨K, hK, hV⟩ := H.log_heightVariance_on_stoppedWalkRadius hinput
  refine ⟨K, hK, ?_⟩
  intro lambda hlambda hlambdaHalf hlarge
  exact balancedPlane_components_hMinusEnergy_log_growth
    H.balancedPlaneLimit (lambda := lambda) (c := K⁻¹) (C := 2 * K)
    hlambda hlambdaHalf (inv_pos.mpr hK) (mul_pos (by norm_num) hK)
    (by simpa only [div_inv_eq_mul] using hlarge)
    (fun z => (hV z).1) (fun z => (hV z).2)

end CommonLimitCertificate

end
end SquareIce.TorusLimit.CommonTorusLimitReversible
