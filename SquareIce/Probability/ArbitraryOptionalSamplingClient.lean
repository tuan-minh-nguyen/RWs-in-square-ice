import SquareIce.Probability.ContinuousCorrectedNaturalArbitraryOptionalSampling

open Filter MeasureTheory
open scoped NNReal ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

/-- A concrete deterministic ordered-time client of arbitrary-range pair sampling. -/
theorem arbitraryOptionalSampling_deterministic_pair_client
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s T : ℝ≥0} (hsT : s ≤ T) :
    stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) (fun _ => (s : WithTop ℝ≥0)) =ᵐ[
      independentQuenchedLaw ω start]
    (independentQuenchedLaw ω start)[
      stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) (fun _ => (T : WithTop ℝ≥0)) |
        (isStoppingTime_const (correctedNaturalFiltration i F ω start) s).measurableSpace] := by
  exact stoppedValue_realizedContinuousCorrectedProcess_ae_eq_condExp_stoppedValue_arbitrary
    i F ω start (isStoppingTime_const _ s) (isStoppingTime_const _ T)
    (fun _ => WithTop.coe_le_coe.mpr hsT) (fun _ => le_rfl)

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
