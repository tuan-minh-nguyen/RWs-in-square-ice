import SquareIce.Probability.PhysicalNaturalPrefixOccupation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# A strict-prefix next-arrival occupation client

The new pre-stopping measurability of the fixed-time occupation combines with
the already proved conditional mean of the unfinished current occupation. The
result is an exact conditional next-arrival occupation identity. The fixed
occupied integral, the rate-two residual factor and the current density are
all retained; no covariation or martingale assertion is made.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.PhysicalNaturalPrefixOccupationClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation
open SquareIce.FullPlaneWalk.PhysicalNaturalPrefixOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

/-- Conditional on the actual strict past, next-arrival occupation is the
strictly visible fixed-time occupation plus the exact conditional residual.
This is a client of the new fixed-occupation measurability theorem, not merely
a restatement of its ambient version. -/
theorem condExp_firstArrivalPhysicalBracketOccupation_preStopping
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (independentQuenchedLaw ω start)[
      firstArrivalPhysicalBracketOccupation i F ω start (s : ℝ) |
        realTimePreStoppingMeasurableSpace s] =ᵐ[independentQuenchedLaw ω start]
      fun z => fixedTimePhysicalBracketOccupation i F ω start s z +
        predictableCurrentJumpPhysicalBracketOccupation i F ω start s z := by
  let P := independentQuenchedLaw ω start
  have hm : realTimePreStoppingMeasurableSpace s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    realTimePreStoppingMeasurableSpace_le s
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  let _ : SigmaFinite (P.trim hm) := inferInstance
  have hfixInt := integrable_fixedTimePhysicalBracketOccupation i F ω start s
  have hcurInt := integrable_currentJumpPhysicalBracketOccupation i F ω start s
  have hfixself : P[fixedTimePhysicalBracketOccupation i F ω start s |
      realTimePreStoppingMeasurableSpace s] =
      fixedTimePhysicalBracketOccupation i F ω start s :=
    condExp_of_stronglyMeasurable hm
      (measurable_fixedTimePhysicalBracketOccupation_preStopping
        i F ω start s).stronglyMeasurable hfixInt
  have hdecomp := condExp_congr_ae (m := realTimePreStoppingMeasurableSpace s)
    (firstArrivalPhysicalBracketOccupation_ae_eq_fixed_add_current i F ω start s)
  have hadd := condExp_add hfixInt hcurInt (realTimePreStoppingMeasurableSpace s) (μ := P)
  have hcur := condExp_currentJumpPhysicalBracketOccupation_preStopping
    i F ω start hs
  filter_upwards [hdecomp, hadd, hcur] with z hdecompz haddz hcurz
  have hfixz := congrFun hfixself z
  change P[firstArrivalPhysicalBracketOccupation i F ω start (s : ℝ) | realTimePreStoppingMeasurableSpace s] z = _
  rw [hdecompz]
  change P[fixedTimePhysicalBracketOccupation i F ω start s +
    currentJumpPhysicalBracketOccupation i F ω start s |
      realTimePreStoppingMeasurableSpace s] z = _
  rw [haddz]
  simp only [Pi.add_apply]
  rw [hcurz, hfixz]

end

end SquareIce.FullPlaneWalk.PhysicalNaturalPrefixOccupationClient
