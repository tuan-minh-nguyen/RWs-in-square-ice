import SquareIce.Probability.ActualCutArmNonvacuous

/-!
# Non-vacuous deterministic and measure-level cut-arm client

The Dirac law below is only a numerical check of the deterministic geometric
statement.  It is not presented as the intended full-plane Gibbs law and does
not discharge any external crossing-arm probability tail.
-/

open scoped ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce
namespace ActualCutArmNonvacuous
namespace Client

open InfiniteVolume ComponentBandBridge

/-- At the explicit environment, the Dirac mass of the strict radius-tail event
	at scale 120 is zero.  Measurability is supplied by the actual top-valued
radius, not by a finite-type simplification. -/
theorem dirac_badRadius_eq_zero :
    (Measure.dirac oddTentEnvironment)
      {ω | ENNReal.ofReal 120 < componentRadiusTop (normalizedHeight ω) oddSeed} = 0 := by
  have hm : MeasurableSet {ω | ENNReal.ofReal 120 <
      componentRadiusTop (normalizedHeight ω) oddSeed} :=
    measurableSet_componentRadiusTop_gt oddSeed 120
  have hnot : oddTentEnvironment ∉
      {ω | ENNReal.ofReal 120 < componentRadiusTop (normalizedHeight ω) oddSeed} :=
    not_lt_of_ge oddTentEnvironment_componentRadiusTop_le
  rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem hnot]

/-- A single client carries the actual odd seed, both opposite-sign geometric
circuits, zero published cut-and-arm counter, finite and nonempty physical
component, literal radius bound, and its exact Dirac-measure consequence. -/
theorem deterministic_cutArm_client :
    OddFace oddSeed ∧
    SignedAgreementCircuit oddTentHeight 1 oddOuterCircuit ∧
    SignedAgreementCircuit oddTentHeight (-1) oddInnerCircuit ∧
    actualCutArmK oddTentEnvironment oddSeed (120 / 8) 4 = 0 ∧
    (complementComponent (normalizedHeight oddTentEnvironment) oddSeed).Finite ∧
    oddSeed ∈ complementComponent (normalizedHeight oddTentEnvironment) oddSeed ∧
    componentRadiusTop (normalizedHeight oddTentEnvironment) oddSeed ≤
      ENNReal.ofReal 120 ∧
    (Measure.dirac oddTentEnvironment)
      {ω | ENNReal.ofReal 120 < componentRadiusTop (normalizedHeight ω) oddSeed} = 0 := by
  exact ⟨oddFace_oddSeed, oddOuterCircuit_signed, oddInnerCircuit_signed,
    oddTentEnvironment_actualCutArmK_at_120,
    finite_complementComponent_oddTentEnvironment,
    seed_mem_complementComponent _ _,
    oddTentEnvironment_componentRadiusTop_le, dirac_badRadius_eq_zero⟩

end Client
end ActualCutArmNonvacuous
end SquareIce
