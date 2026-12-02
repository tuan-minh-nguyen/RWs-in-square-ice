/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalPhysicalHermitianBridge

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Mean-zero completed/holding residual and exact physical covariance

The completed/holding residual of the actual two-axis corrected process is a
real-time martingale with integrable fixed-time values.  Its initial mean vanishes
by the all-count conditional product identity, so optional sampling gives zero
mean at every deterministic time.  Consequently the normalized mixed physical
bridge has no residual term in expectation: for ordered times its value is
exactly the inverse-square normalized difference of the two integrated literal
physical occupations.  The zero left endpoint is included explicitly.

This is an integrated covariance identity.  It asserts neither pathwise
vanishing of the residual nor adaptedness, predictability or convergence of a
common continuous bracket.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalResidualMean

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentative
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOrderedResidual
open SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalHermitianBridge
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.JointNormalizedCovariation

/-- At time zero the actual product and fixed occupation both vanish.  The
all-count conditional product identity therefore computes the initial mean
of the completed/holding residual, without discarding its first-arrival
compensated-product or centered-holding term. -/
theorem integral_hermitianCompletedHoldingResidual_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    (∫ z, hermitianCompletedHoldingResidual i j F ω start 0 z
      ∂independentQuenchedLaw ω start) = 0 := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  have hm : N 0 ≤ (inferInstance : MeasurableSpace QuenchedSpace) := N.le 0
  let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  let _ : SigmaFinite (P.trim hm) := inferInstance
  have hcond := condExp_realizedHermitianProduct_sub_occupation_sub_completedResidual_jointNatural
    i j F ω start 0
  have hmean : (∫ z, (realizedCorrectedVectorProcess F ω start 0 z i *
      conj (realizedCorrectedVectorProcess F ω start 0 z j) -
      fixedTimeHermitianOccupation i j F ω start 0 z -
      hermitianCompletedHoldingResidual i j F ω start 0 z) ∂P) = 0 := by
    calc
      _ = ∫ z, P[fun w => realizedCorrectedVectorProcess F ω start 0 w i *
          conj (realizedCorrectedVectorProcess F ω start 0 w j) -
          fixedTimeHermitianOccupation i j F ω start 0 w -
          hermitianCompletedHoldingResidual i j F ω start 0 w | N 0] z ∂P :=
        (integral_condExp hm).symm
      _ = ∫ _z, (0 : ℂ) ∂P := integral_congr_ae hcond
      _ = 0 := integral_zero _ _
  have hmean' : (∫ z, -hermitianCompletedHoldingResidual i j F ω start 0 z ∂P) = 0 := by
    simpa [realizedCorrectedVectorProcess, continuousCorrectedProcess_zero,
      fixedTimeHermitianOccupation] using hmean
  rw [integral_neg] at hmean'
  exact neg_eq_zero.mp hmean'

/-- The real-time residual martingale has zero quenched mean at every fixed
nonnegative time.  This is only an expectation statement: both first-arrival
terms and the unfinished path residues remain intact. -/
theorem integral_hermitianCompletedHoldingResidual_eq_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    (∫ z, hermitianCompletedHoldingResidual i j F ω start s z
      ∂independentQuenchedLaw ω start) = 0 := by
  let P := independentQuenchedLaw ω start
  let N := completedArrivalRealTimeFiltration
  let R := hermitianCompletedHoldingResidual i j F ω start
  have hm : N 0 ≤ (inferInstance : MeasurableSpace QuenchedSpace) := N.le 0
  let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  let _ : SigmaFinite (P.trim hm) := inferInstance
  have hcond : P[R s | N 0] =ᵐ[P] R 0 :=
    (martingale_hermitianCompletedHoldingResidual i j F ω start).condExp_ae_eq
      bot_le
  calc
    (∫ z, R s z ∂P) = ∫ z, P[R s | N 0] z ∂P := (integral_condExp hm).symm
    _ = ∫ z, R 0 z ∂P := integral_congr_ae hcond
    _ = 0 := integral_hermitianCompletedHoldingResidual_zero i j F ω start

/-- Integrated terminal mixed second moment equals the literal physical
occupation mean, with no signed correction or completed/holding residual
left in the displayed formula. -/
theorem integral_realizedHermitianProduct_eq_occupation_of_pos
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, realizedCorrectedVectorProcess F ω start s z i *
      conj (realizedCorrectedVectorProcess F ω start s z j)
      ∂independentQuenchedLaw ω start) =
    ∫ z, fixedTimeHermitianOccupation i j F ω start s z
      ∂independentQuenchedLaw ω start := by
  rw [integral_realizedHermitianProduct_eq_occupation_add_completedResidual_of_pos
    i j F ω start hs, integral_hermitianCompletedHoldingResidual_eq_zero, add_zero]

/-- The zero-left normalized mixed increment covariance is exactly the
normalized terminal physical-occupation mean.  Scale zero is handled by
Lean's inverse-at-zero convention; no nonzero-scale premise is introduced. -/
theorem normalizedRealizedCorrectedIncrementCovariance_zero_left_eq_occupation
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (t : ℝ≥0) :
    normalizedRealizedCorrectedIncrementCovariance a i j F ω start 0 t =
      (a : ℂ)⁻¹ ^ 2 *
        ∫ z, fixedTimeHermitianOccupation i j F ω start t z
          ∂independentQuenchedLaw ω start := by
  by_cases ht : t = 0
  · subst t
    simp [normalizedRealizedCorrectedIncrementCovariance,
      realizedCorrectedIncrementCovariance, realizedCorrectedVectorIncrement,
      realizedCorrectedVectorProcess, continuousCorrectedProcess_zero,
      fixedTimeHermitianOccupation]
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    unfold normalizedRealizedCorrectedIncrementCovariance
      realizedCorrectedIncrementCovariance
    simp_rw [realizedCorrectedIncrement_zero_left_apply]
    rw [integral_realizedHermitianProduct_eq_occupation_of_pos i j F ω start htpos]

/-- **Exact normalized physical mixed covariance on every ordered interval.**
The completed/holding residual means cancel by optional sampling, not by a
pathwise omission or a supplied limit.  Both literal physical occupation
integrals and the actual inverse-square normalization are retained. -/
theorem normalizedRealizedCorrectedIncrementCovariance_eq_integral_occupation_sub
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) {r t : ℝ≥0} (hrt : r ≤ t) :
    normalizedRealizedCorrectedIncrementCovariance a i j F ω start r t =
      (a : ℂ)⁻¹ ^ 2 *
        ((∫ z, fixedTimeHermitianOccupation i j F ω start t z
            ∂independentQuenchedLaw ω start) -
          ∫ z, fixedTimeHermitianOccupation i j F ω start r z
            ∂independentQuenchedLaw ω start) := by
  by_cases hr : r = 0
  · subst r
    rw [normalizedRealizedCorrectedIncrementCovariance_zero_left_eq_occupation]
    simp [fixedTimeHermitianOccupation]
  · have hrpos : 0 < r := pos_iff_ne_zero.mpr hr
    rw [normalizedRealizedCorrectedIncrementCovariance_eq_occupation_add_completedResidual_sub
      a i j F ω start hrpos hrt,
      integral_hermitianCompletedHoldingResidual_eq_zero,
      integral_hermitianCompletedHoldingResidual_eq_zero]
    ring

end

end SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalResidualMean
