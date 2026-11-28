/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalRealCovariation
import SquareIce.Probability.PhysicalCorrectedTerminalRealMoment

/-!
# Reality of the actual tiled-cell corrected process

The environment-marginal tiled trial is an offset integral of a real potential
embedded in the complex numbers.  Its corrected coordinates are therefore
real on every clock/choice fibre.  This discharges the reality premise of the
real-covariation compensated-product theorem for the actual tiled-cell
corrector, while leaving prefix reconstruction and null visibility explicit.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology ProbabilityTheory ComplexConjugate

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace SquareIce.FullPlaneWalk.CorrectedNaturalTiledRealCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalRealCovariation
open SquareIce.FullPlaneWalk.PhysicalCorrectedTerminalRealMoment

/-- The literal offset-marginal tiled-cell corrector is real-valued on every
environment, not just almost everywhere under its stationary law. -/
theorem realValuedObservable_tiledTrialObservable
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : FiniteCell.Datum2) :
    RealValuedObservable (tiledTrialObservable D G U ν hν P) := by
  intro ω
  let _ : NeZero U.m := ⟨U.hm.ne'⟩
  let _ : NeZero U.n := ⟨U.hn.ne'⟩
  let _ : IsProbabilityMeasure (offsetLaw U) := by
    unfold offsetLaw
    infer_instance
  change (∫ θ, tiledPotentialComplex G U ν hν P (ω, θ) 0 ∂offsetLaw U).im = 0
  unfold tiledPotentialComplex
  simpa only [RCLike.im_eq_complex_im, Complex.ofReal_im, integral_zero] using
    (integral_im (μ := offsetLaw U) (𝕜 := ℂ)
      (f := fun θ => (tiledPotentialValue G U ν hν P (ω, θ) 0 : ℂ))
      Integrable.of_finite).symm

/-- Every realised coordinate of the actual tiled-cell corrected vector is
pointwise real, at every nonnegative time and on every clock/choice fibre. -/
theorem im_tiledTrialRealizedCorrectedVectorProcess
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : FiniteCell.Datum2)
    (ω : Environment) (start : Lattice) (t : ℝ≥0) (z : QuenchedSpace) (k : Axis) :
    (realizedCorrectedVectorProcess (tiledTrialObservable D G U ν hν P)
      ω start t z k).im = 0 := by
  exact im_continuousCorrectedProcess_of_realValued
    (realValuedObservable_tiledTrialObservable D G U ν hν P)
    (realizedJumpClock z.1) k ω start z.2 (t : ℝ)

/-- The actual tiled-cell corrected product is compensated by its symmetric
normalised real covariation.  Reality is proved from the tiled potential; the
only remaining structural inputs are the same reconstruction and null
visibility used by the complex corrected-natural theorem. -/
theorem martingale_tiledTrialNormalizedRealCovariation
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : FiniteCell.Datum2)
    {r : Axis} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction r
      (tiledTrialObservable D G U ν hν P) ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration r
          (tiledTrialObservable D G U ν hν P) ω start s] A)
    (a : ℝ) (i j : Axis) :
    Martingale (fun (t : ℝ≥0) z =>
      (a⁻¹ * (realizedCorrectedVectorProcess
        (tiledTrialObservable D G U ν hν P) ω start t z i).re) *
        (a⁻¹ * (realizedCorrectedVectorProcess
          (tiledTrialObservable D G U ν hν P) ω start t z j).re) -
      normalizedRealCovariation a i j (tiledTrialObservable D G U ν hν P)
        ω start t z)
      (jointCorrectedNaturalFiltration (tiledTrialObservable D G U ν hν P)
        ω start) (independentQuenchedLaw ω start) := by
  exact martingale_normalizedRealCovariation R hnull a i j
    (im_tiledTrialRealizedCorrectedVectorProcess D G U ν hν P ω start)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalTiledRealCovariation
