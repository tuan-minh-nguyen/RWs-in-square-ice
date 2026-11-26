/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development for Wave 100; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalCommonOptionalRepresentative

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Ordered first-arrival sampling of the common mixed residual

The mixed centered-holding defect has a uniform conditional absolute-increment
bound.  The native unbounded optional-sampling theorem therefore upgrades its
first-arrival samples from integrability and zero mean to ordered conditional
expectation.  Subtracting this real-time martingale from the already proved
completed compensated-product martingale gives the exact completed/holding
residual martingale, without discarding either unfinished residue.

The filtration is the completed-arrival real-time filtration, not the joint
corrected-natural filtration.  No arbitrary real stopping-time theorem, common
conditional-expectation right version, normalized bracket limit, tightness or
QIP assertion is made.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalCommonOrderedResidual

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonHermitianCovariation
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentative

/-- Ordered first-arrival optional sampling of the mixed centered-holding
defect.  Both endpoints are the literal unbounded first-arrival stopping times;
their finiteness and summable tails are proved on the original quenched law. -/
theorem condExp_hermitianHoldingDefectProcess_firstArrivalAfter
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let hσ := isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)
    (independentQuenchedLaw ω start)[
      stoppedValue (hermitianHoldingDefectProcess i j F ω start)
        (firstArrivalAfter (t : ℝ)) | hσ.measurableSpace] =ᵐ[
      independentQuenchedLaw ω start]
      stoppedValue (hermitianHoldingDefectProcess i j F ω start)
        (firstArrivalAfter (s : ℝ)) := by
  dsimp only
  rw [independentQuenchedLaw_eq_dynkin]
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hτ := isStoppingTime_firstArrivalAfter (s := (t : ℝ)) (by positivity)
  have hσ := isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)
  have hmain := stoppedValue_ae_eq_condExp_of_le_unbounded
    (μ := P) (f := hermitianHoldingDefectProcess i j F ω start)
    (martingale_hermitianHoldingDefectProcess i j F ω start) hτ hσ
    (firstArrivalAfter_mono (by exact_mod_cast hst : (s : ℝ) ≤ (t : ℝ)))
    (firstArrivalAfter_ne_top_ae ω start t)
    (hermitianHoldingDefectL1Bound_nonneg i j F ω start)
    (setIntegral_norm_hermitianHoldingDefectProcess_step_le i j F ω start)
    (summable_tail_firstArrivalAfter ω start t)
    (summable_tail_firstArrivalAfter ω start s)
  exact hmain.symm

/-- The mixed centered-holding defect sampled at ordered first arrivals is a
genuine real-indexed martingale for the completed-arrival filtration. -/
theorem martingale_stoppedHermitianHoldingDefectProcess_firstArrivalAfter
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (fun (s : ℝ≥0) => stoppedValue
      (hermitianHoldingDefectProcess i j F ω start)
        (firstArrivalAfter (s : ℝ)))
      completedArrivalRealTimeFiltration (independentQuenchedLaw ω start) := by
  refine ⟨stronglyAdapted_stoppedHermitianHoldingDefectProcess i j F ω start, ?_⟩
  intro s t hst
  exact condExp_hermitianHoldingDefectProcess_firstArrivalAfter i j F ω start hst

/-- The exact completed-arrival product minus holding-defect residual is a
real-indexed martingale.  This is subtraction of the two native martingales,
not an assertion that the holding defect or any unfinished residue vanishes. -/
theorem martingale_hermitianCompletedHoldingResidual
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (hermitianCompletedHoldingResidual i j F ω start)
      completedArrivalRealTimeFiltration (independentQuenchedLaw ω start) := by
  have hQ := martingale_stoppedCompensatedHermitianProduct i j F ω start
  have hH := martingale_stoppedHermitianHoldingDefectProcess_firstArrivalAfter
    i j F ω start
  change Martingale
    ((fun (s : ℝ≥0) => stoppedValue
      (completedJumpCompensatedHermitianProduct i j F ω start)
        (firstArrivalAfter (s : ℝ))) -
      (fun (s : ℝ≥0) => stoppedValue
        (hermitianHoldingDefectProcess i j F ω start)
          (firstArrivalAfter (s : ℝ))))
    completedArrivalRealTimeFiltration (independentQuenchedLaw ω start)
  exact hQ.sub hH

/-- Ordered first-arrival conditional expectation for the actual mixed
completed/holding residual, expressed on the common real-time past. -/
theorem condExp_hermitianCompletedHoldingResidual
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (independentQuenchedLaw ω start)[
      hermitianCompletedHoldingResidual i j F ω start t |
        completedArrivalRealTimeFiltration s] =ᵐ[independentQuenchedLaw ω start]
      hermitianCompletedHoldingResidual i j F ω start s := by
  exact (martingale_hermitianCompletedHoldingResidual i j F ω start).condExp_ae_eq hst

end

end SquareIce.FullPlaneWalk.CorrectedNaturalCommonOrderedResidual
