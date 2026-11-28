import SquareIce.TorusLimit.Bridge.CommonLimitBridge
import SquareIce.TorusLimit.CommonLimitConstruction

/-!
The closed common-limit client: the two conditional lower bounds are the
actual finite uniform-source theorems, not additional hypotheses.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.Bridge

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimitConstruction
open SquareIce.TorusLimit.CommonTorusLimitReversible

noncomputable section

/-- Balanced bound in the exact normalization of the common-limit bridge. -/
theorem balancedEntropyLower_le_probabilityEntropy (k : ℕ) :
    balancedEntropyLower k ≤ probabilityEntropy
      (boxLaw (shiftedColoringLaw (balancedProbability k)) (2 * k + 1)) := by
  have hidx : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
  simpa only [balancedEntropyLower, evenTorusSide, hidx] using
    log_card_sub_boundary_le_balancedBoxEntropy k

/-- Both-zero-winding bound in the same exact normalization. -/
theorem zeroWindingEntropyLower_le_probabilityEntropy (k : ℕ) :
    zeroWindingEntropyLower k ≤ probabilityEntropy
      (boxLaw (shiftedColoringLaw (zeroWindingProbability k)) (2 * k + 1)) := by
  have hidx : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
  simpa only [zeroWindingEntropyLower, evenTorusSide, hidx] using
    log_card_sub_boundary_le_zeroWindingBoxEntropy k

/-- The actual full raw/balanced/both-zero common-limit certificate. -/
def commonLimitCertificate (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    CommonLimitCertificate :=
  commonLimitCertificate_of_finite_bounds H U
    balancedEntropyLower_le_probabilityEntropy
    zeroWindingEntropyLower_le_probabilityEntropy

/-- The common certificate is on the genuine raw rectangular limit. -/
@[simp] theorem commonLimitCertificate_law (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    (commonLimitCertificate H U).law = H.law := rfl

/-- Balanced positive-even tori tend in full to the one common law. -/
theorem balancedProbability_tendsto (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    Tendsto balancedProbability atTop (𝓝 H.law) :=
  (commonLimitCertificate H U).balanced_limit

/-- Both-zero-winding positive-even tori tend in full to the same law. -/
theorem zeroWindingProbability_tendsto (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    Tendsto zeroWindingProbability atTop (𝓝 H.law) :=
  (commonLimitCertificate H U).zeroWinding_limit

/-- The two actual finite source tendencies and the raw square tendency are
packaged together without conditioning one family by another. -/
theorem commonProbabilityLimit (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    (Tendsto torusProbability atTop (𝓝 H.law)) ∧
      (Tendsto balancedProbability atTop (𝓝 H.law)) ∧
      (Tendsto zeroWindingProbability atTop (𝓝 H.law)) :=
  ⟨H.torus_tendsto, balancedProbability_tendsto H U, zeroWindingProbability_tendsto H U⟩

end
end SquareIce.TorusLimit.CommonLimit.Bridge
