/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalMixedPreStopping
import SquareIce.Probability.CorrectedNaturalCommonOrderedResidual
import SquareIce.Probability.JointHermitianCovariationBridge

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# All-count physical Hermitian bracket bridge

The pathwise two-axis product decomposition and the all-count joint-natural
projection of the signed current/unfinished correction are combined here.
This gives a fixed-time product-minus-candidate identity at every nonnegative
real time. At positive endpoints, its integrated and normalized same-block
form follows. The completed-arrival/holding residual is retained throughout;
the signed current occupation and both unfinished cross terms cancel only
through their proved conditional-expectation identity.

No continuous predictable version, bracket limit, tightness, FCLT or QIP claim
is made. In particular, the fixed occupation is not asserted to be adapted to
the joint corrected-natural filtration.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalHermitianBridge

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
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedPreStopping
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.JointNormalizedCovariation

/-- The exact full product decomposition, specialized from the common AE event
that also carries the residual càdlàg representative. -/
theorem ae_realizedHermitianProduct_eq_occupation_correction_residual
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    (fun z => realizedCorrectedVectorProcess F ω start s z i *
      conj (realizedCorrectedVectorProcess F ω start s z j)) =ᵐ[
      independentQuenchedLaw ω start]
    (fun z => fixedTimeHermitianOccupation i j F ω start s z +
      hermitianCurrentResidueCorrection i j F ω start s z +
      hermitianCompletedHoldingResidual i j F ω start s z) := by
  filter_upwards [ae_cadlag_and_realizedHermitianProduct_decomposition
    i j F ω start] with z hz
  exact hz.2 s

/-- **All-count joint-natural product identification.** At every deterministic
nonnegative time, the actual Hermitian product minus fixed physical occupation
and the completed/holding residual has zero conditional expectation. This is
not a product compensator theorem: no adaptedness claim for the candidate is
hidden in the statement. -/
theorem condExp_realizedHermitianProduct_sub_occupation_sub_completedResidual_jointNatural
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    (independentQuenchedLaw ω start)[
      (fun z => realizedCorrectedVectorProcess F ω start s z i *
        conj (realizedCorrectedVectorProcess F ω start s z j) -
        fixedTimeHermitianOccupation i j F ω start s z -
        hermitianCompletedHoldingResidual i j F ω start s z) |
      jointCorrectedNaturalFiltration F ω start s] =ᵐ[
      independentQuenchedLaw ω start] 0 := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start s
  let C := hermitianCurrentResidueCorrection i j F ω start s
  have hrep : (fun z => realizedCorrectedVectorProcess F ω start s z i *
      conj (realizedCorrectedVectorProcess F ω start s z j) -
      fixedTimeHermitianOccupation i j F ω start s z -
      hermitianCompletedHoldingResidual i j F ω start s z) =ᵐ[P] C := by
    filter_upwards [ae_realizedHermitianProduct_eq_occupation_correction_residual
      i j F ω start s] with z hz
    dsimp only [C]
    linear_combination hz
  have hzero : P[C | N] =ᵐ[P] 0 :=
    jointNaturalHermitianCurrentResidueProjection_eq_zero i j F ω start s
  exact (condExp_congr_ae hrep).trans hzero

/-- **All-count pre-stopping product identification.** At positive deterministic
time, this is the common-past form of the identities previously available on
separate count strata. Every mixed current/unfinished term is retained in the
proof through the full pre-stopping cancellation theorem. -/
theorem condExp_realizedHermitianProduct_sub_occupation_sub_completedResidual_preStopping
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (independentQuenchedLaw ω start)[
      (fun z => realizedCorrectedVectorProcess F ω start s z i *
        conj (realizedCorrectedVectorProcess F ω start s z j) -
        fixedTimeHermitianOccupation i j F ω start s z -
        hermitianCompletedHoldingResidual i j F ω start s z) |
      realTimePreStoppingMeasurableSpace s] =ᵐ[
      independentQuenchedLaw ω start] 0 := by
  let P := independentQuenchedLaw ω start
  let G := realTimePreStoppingMeasurableSpace s
  let C := hermitianCurrentResidueCorrection i j F ω start s
  have hrep : (fun z => realizedCorrectedVectorProcess F ω start s z i *
      conj (realizedCorrectedVectorProcess F ω start s z j) -
      fixedTimeHermitianOccupation i j F ω start s z -
      hermitianCompletedHoldingResidual i j F ω start s z) =ᵐ[P] C := by
    filter_upwards [ae_realizedHermitianProduct_eq_occupation_correction_residual
      i j F ω start s] with z hz
    dsimp only [C]
    linear_combination hz
  have hzero : P[C | G] =ᵐ[P] 0 :=
    condExp_hermitianCurrentResidueCorrection_preStopping i j F ω start hs
  exact (condExp_congr_ae hrep).trans hzero

/-- The signed current/unfinished correction has zero quenched mean at every
deterministic time, including zero. The proof integrates its joint-natural
conditional expectation rather than estimating away either cross term. -/
theorem integral_hermitianCurrentResidueCorrection_eq_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    (∫ z, hermitianCurrentResidueCorrection i j F ω start s z
      ∂independentQuenchedLaw ω start) = 0 := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let C := hermitianCurrentResidueCorrection i j F ω start s
  have hmN : N s ≤ (inferInstance : MeasurableSpace QuenchedSpace) := N.le s
  let _ : IsFiniteMeasure (P.trim hmN) := isFiniteMeasure_trim hmN
  let _ : SigmaFinite (P.trim hmN) := inferInstance
  have hcond : P[C | N s] =ᵐ[P] 0 :=
    jointNaturalHermitianCurrentResidueProjection_eq_zero i j F ω start s
  calc
    (∫ z, C z ∂P) = ∫ z, P[C | N s] z ∂P := (integral_condExp hmN).symm
    _ = ∫ _z, (0 : ℂ) ∂P := integral_congr_ae hcond
    _ = 0 := integral_zero _ _

/-- Positive-time fixed Hermitian occupation is integrable. It is recovered
from the integrable product, signed correction and completed/holding residual;
no separate finite-grid hypothesis is introduced. -/
theorem integrable_fixedTimeHermitianOccupation_of_pos
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    Integrable (fixedTimeHermitianOccupation i j F ω start s)
      (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let V := fun z => realizedCorrectedVectorProcess F ω start s z i *
    conj (realizedCorrectedVectorProcess F ω start s z j)
  let O := fixedTimeHermitianOccupation i j F ω start s
  let C := hermitianCurrentResidueCorrection i j F ω start s
  let R := hermitianCompletedHoldingResidual i j F ω start s
  have hV : Integrable V P :=
    integrable_realizedCorrectedCoordinate_mul_conj i j F ω start s s
  have hC : Integrable C P :=
    integrable_hermitianCurrentResidueCorrection_pos i j F ω start hs
  have hR : Integrable R P :=
    integrable_hermitianCompletedHoldingResidual i j F ω start s
  have hrep : (fun z => V z - C z - R z) =ᵐ[P] O := by
    filter_upwards [ae_realizedHermitianProduct_eq_occupation_correction_residual
      i j F ω start s] with z hz
    dsimp only [V, O, C, R] at hz ⊢
    linear_combination hz
  exact ((hV.sub hC).sub hR).congr hrep

/-- **Integrated terminal physical identity.** The complete signed
current/unfinished correction cancels in expectation. The remaining
completed/holding residual is not asserted to vanish. -/
theorem integral_realizedHermitianProduct_eq_occupation_add_completedResidual_of_pos
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, realizedCorrectedVectorProcess F ω start s z i *
      conj (realizedCorrectedVectorProcess F ω start s z j)
      ∂independentQuenchedLaw ω start) =
    (∫ z, fixedTimeHermitianOccupation i j F ω start s z
      ∂independentQuenchedLaw ω start) +
    ∫ z, hermitianCompletedHoldingResidual i j F ω start s z
      ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let O := fixedTimeHermitianOccupation i j F ω start s
  let C := hermitianCurrentResidueCorrection i j F ω start s
  let R := hermitianCompletedHoldingResidual i j F ω start s
  have hO : Integrable O P := integrable_fixedTimeHermitianOccupation_of_pos
    i j F ω start hs
  have hC : Integrable C P :=
    integrable_hermitianCurrentResidueCorrection_pos i j F ω start hs
  have hR : Integrable R P :=
    integrable_hermitianCompletedHoldingResidual i j F ω start s
  calc
    _ = ∫ z, (O z + C z + R z) ∂P := integral_congr_ae
      (ae_realizedHermitianProduct_eq_occupation_correction_residual
        i j F ω start s)
    _ = (∫ z, O z ∂P) + (∫ z, C z ∂P) + ∫ z, R z ∂P := by
      erw [integral_add (hO.add hC) hR, integral_add hO hC]
    _ = (∫ z, O z ∂P) + ∫ z, R z ∂P := by
      rw [integral_hermitianCurrentResidueCorrection_eq_zero
        i j F ω start s]
      ring

/-- **Same-block normalized physical decomposition, with every residual
visible.** The inverse-square scaling is exactly the one used by
`normalizedRealizedCorrectedIncrementCovariance`; scale zero needs no special
case. Cross-block terms vanish by the joint-natural martingale, while all
same-block mixed products and both endpoint current/unfinished corrections
remain displayed. -/
theorem normalizedRealizedCorrectedIncrementCovariance_eq_fullPhysical_sub
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) {r t : ℝ≥0} (hr : 0 < r) (hrt : r ≤ t) :
    normalizedRealizedCorrectedIncrementCovariance a i j F ω start r t =
      (a : ℂ)⁻¹ ^ 2 *
        (((∫ z, fixedTimeHermitianOccupation i j F ω start t z
              ∂independentQuenchedLaw ω start) +
            (∫ z, hermitianCurrentResidueCorrection i j F ω start t z
              ∂independentQuenchedLaw ω start) +
            ∫ z, hermitianCompletedHoldingResidual i j F ω start t z
              ∂independentQuenchedLaw ω start) -
          ((∫ z, fixedTimeHermitianOccupation i j F ω start r z
              ∂independentQuenchedLaw ω start) +
            (∫ z, hermitianCurrentResidueCorrection i j F ω start r z
              ∂independentQuenchedLaw ω start) +
            ∫ z, hermitianCompletedHoldingResidual i j F ω start r z
              ∂independentQuenchedLaw ω start)) := by
  let P := independentQuenchedLaw ω start
  have ht : 0 < t := hr.trans_le hrt
  have hprop := integral_realizedCorrectedHermitianSecondMoment_eq_add_increment
    i j F ω start hrt
  rw [integral_realizedHermitianProduct_eq_occupation_add_completedResidual_of_pos
      i j F ω start ht,
    integral_realizedHermitianProduct_eq_occupation_add_completedResidual_of_pos
      i j F ω start hr] at hprop
  have hCt := integral_hermitianCurrentResidueCorrection_eq_zero i j F ω start t
  have hCr := integral_hermitianCurrentResidueCorrection_eq_zero i j F ω start r
  unfold normalizedRealizedCorrectedIncrementCovariance
    realizedCorrectedIncrementCovariance
  congr 1
  change (∫ z, realizedCorrectedVectorIncrement F ω start r t z i *
    conj (realizedCorrectedVectorIncrement F ω start r t z j) ∂P) = _
  rw [hCt, hCr]
  linear_combination -hprop

/-- **Same-block normalized occupation-plus-residual identity.** The signed
current occupation and unfinished self/cross residue cancel by their proved
zero means, not by pathwise omission. The completed/holding residual remains
at both endpoints. -/
theorem normalizedRealizedCorrectedIncrementCovariance_eq_occupation_add_completedResidual_sub
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) {r t : ℝ≥0} (hr : 0 < r) (hrt : r ≤ t) :
    normalizedRealizedCorrectedIncrementCovariance a i j F ω start r t =
      (a : ℂ)⁻¹ ^ 2 *
        (((∫ z, fixedTimeHermitianOccupation i j F ω start t z
              ∂independentQuenchedLaw ω start) +
            ∫ z, hermitianCompletedHoldingResidual i j F ω start t z
              ∂independentQuenchedLaw ω start) -
          ((∫ z, fixedTimeHermitianOccupation i j F ω start r z
              ∂independentQuenchedLaw ω start) +
            ∫ z, hermitianCompletedHoldingResidual i j F ω start r z
              ∂independentQuenchedLaw ω start)) := by
  rw [normalizedRealizedCorrectedIncrementCovariance_eq_fullPhysical_sub
    a i j F ω start hr hrt]
  rw [integral_hermitianCurrentResidueCorrection_eq_zero i j F ω start t,
    integral_hermitianCurrentResidueCorrection_eq_zero i j F ω start r]
  ring

end

end SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalHermitianBridge
