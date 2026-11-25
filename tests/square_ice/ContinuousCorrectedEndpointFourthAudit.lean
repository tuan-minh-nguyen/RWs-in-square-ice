import SquareIce.Probability.ContinuousCorrectedEndpointFourth

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.QuenchedJ1

#check @SquareIce.FullPlaneWalk.ContinuousNaturalFiltration.norm_continuousCorrectedProcess_pow_four_le
#print axioms SquareIce.FullPlaneWalk.ContinuousNaturalFiltration.norm_continuousCorrectedProcess_pow_four_le
#check @SquareIce.FullPlaneWalk.ContinuousNaturalFiltration.integrable_realizedContinuousCorrectedProcess_fourth
#print axioms SquareIce.FullPlaneWalk.ContinuousNaturalFiltration.integrable_realizedContinuousCorrectedProcess_fourth
#check @SquareIce.FullPlaneWalk.ContinuousNaturalFiltration.integral_realizedContinuousCorrectedProcess_fourth_le
#print axioms SquareIce.FullPlaneWalk.ContinuousNaturalFiltration.integral_realizedContinuousCorrectedProcess_fourth_le
#check @SquareIce.FullPlaneWalk.ContinuousNaturalFiltration.integral_realizedContinuousCorrectedProcess_fourth_div_le
#print axioms SquareIce.FullPlaneWalk.ContinuousNaturalFiltration.integral_realizedContinuousCorrectedProcess_fourth_div_le

/-- Direct use at a paper-scale horizon and spatial normalization.  The
quenched environment, bounded observable and start remain arbitrary. -/
example (sbar : ℝ → ℝ) (U T : ℝ≥0) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    (∫ z, ‖continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 ((T * U : ℝ≥0) : ℝ)‖ ^ 4 /
        (paperSpatialScale sbar T) ^ 4 ∂independentQuenchedLaw ω start) ≤
      (8 * ((2 * ((T * U : ℝ≥0) : ℝ)) ^ 4 +
        6 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 3 +
        7 * (2 * ((T * U : ℝ≥0) : ℝ)) ^ 2 + 2 * ((T * U : ℝ≥0) : ℝ)) +
        64 * (2 * F.bound) ^ 4 +
        64 * ((1 + 8 * F.bound) * ((T * U : ℝ≥0) : ℝ)) ^ 4) /
          (paperSpatialScale sbar T) ^ 4 := by
  exact integral_realizedContinuousCorrectedProcess_fourth_div_le
    i F ω start (T * U) (paperSpatialScale sbar T)

/-- Pointwise use of the separate raw/corrector/drift domination. -/
example (i : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (t : ℝ≥0) (z : QuenchedSpace) :
    ‖continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ)‖ ^ 4 ≤
      8 * (realizedCount z.1 t : ℝ) ^ 4 +
        64 * (2 * F.bound) ^ 4 +
        64 * ((1 + 8 * F.bound) * (t : ℝ)) ^ 4 :=
  norm_continuousCorrectedProcess_pow_four_le i F ω start t z

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
