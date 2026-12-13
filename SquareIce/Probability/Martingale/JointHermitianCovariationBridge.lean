import SquareIce.Probability.Martingale.JointCorrectedNaturalMartingale
import SquareIce.Probability.Occupation.DeterministicTimePredictableOccupation

set_option maxHeartbeats 1000000

/-!
# Joint Hermitian covariation and the physical age/residue bridge

This module joins two existing results on their literal probability spaces.
First, consecutive increments of the actual two-axis corrected martingale have
zero conditional Hermitian cross-block products on the middle joint natural
past.  This is the two-time increment orthogonality needed to coalesce disjoint
blocks; it does not assert that the product within one block is zero.  Second,
the diagonal increment second moment is written as a difference of the proved
fixed-time physical occupation formulas.  The outgoing-density difference and
the unfinished self/cross residue difference are both retained.

The final tower identity restricts predictable remaining-current occupation to
the joint natural past.  Its right side still contains a conditional outgoing
physical density: that density has not been proved measurable for the natural
path past.  Consequently no completed natural predictable bracket, normalized
covariance limit, tightness statement, FCLT, `qip`, or `thm:main` is claimed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.JointHermitianCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2

/-- The future increment times the conjugate past increment has zero
conditional mean on the middle joint natural past.  Only the past factor is
pulled out; the future factor is centered by the common two-axis martingale. -/
theorem condExp_futureIncrement_mul_conj_previousIncrement_jointNatural_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[fun z => realizedCorrectedVectorIncrement F ω start s t z i *
      conj (realizedCorrectedVectorIncrement F ω start r s z j) |
      jointCorrectedNaturalFiltration F ω start s] =ᵐ[P] 0 := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  let V := realizedCorrectedVectorProcess F ω start
  let _ : IsProbabilityMeasure P := inferInstance
  have hVr : StronglyMeasurable[N r] (fun z => V r z j) :=
    stronglyAdapted_realizedContinuousCorrectedProcess_joint j F ω start r
  have hVs : StronglyMeasurable[N s] (fun z => V s z j) :=
    stronglyAdapted_realizedContinuousCorrectedProcess_joint j F ω start s
  have hpast : StronglyMeasurable[N s] (fun z => D r s z j) := by
    exact hVs.sub (hVr.mono (N.mono hrs))
  have hpastConj : StronglyMeasurable[N s] (fun z => conj (D r s z j)) :=
    Complex.continuous_conj.comp_stronglyMeasurable hpast
  have hprod : Integrable (fun z => D s t z i * conj (D r s z j)) P :=
    integrable_realizedCorrectedIncrement_mul_conj i j F ω start s t r s
  have hfuture : Integrable (fun z => D s t z i) P :=
    (memLp_realizedCorrectedIncrement_two i F ω start s t).integrable one_le_two
  have hpull := condExp_bilin_of_stronglyMeasurable_right
    (μ := P) (m := N s) (ContinuousLinearMap.mul ℝ ℂ)
    hpastConj hprod hfuture
  have hzero := condExp_realizedContinuousCorrectedIncrement_jointNatural_zero
    i F ω start hst
  change P[fun z => D s t z i * conj (D r s z j) | N s] =ᵐ[P] 0
  filter_upwards [hpull, hzero] with z hz hzeroz
  simp only [Pi.zero_apply] at hzeroz ⊢
  change P[fun z => D s t z i * conj (D r s z j) | N s] z =
    P[fun z => D s t z i | N s] z * conj (D r s z j) at hz
  rw [hz, hzeroz, zero_mul]

/-- The past increment times the conjugate future increment also has zero
conditional mean on the middle joint natural past.  Both Hermitian
orientations are retained, including when `i ≠ j`. -/
theorem condExp_previousIncrement_mul_conj_futureIncrement_jointNatural_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    P[fun z => realizedCorrectedVectorIncrement F ω start r s z i *
      conj (realizedCorrectedVectorIncrement F ω start s t z j) |
      jointCorrectedNaturalFiltration F ω start s] =ᵐ[P] 0 := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  let V := realizedCorrectedVectorProcess F ω start
  let _ : IsProbabilityMeasure P := inferInstance
  have hVr : StronglyMeasurable[N r] (fun z => V r z i) :=
    stronglyAdapted_realizedContinuousCorrectedProcess_joint i F ω start r
  have hVs : StronglyMeasurable[N s] (fun z => V s z i) :=
    stronglyAdapted_realizedContinuousCorrectedProcess_joint i F ω start s
  have hpast : StronglyMeasurable[N s] (fun z => D r s z i) := by
    exact hVs.sub (hVr.mono (N.mono hrs))
  have hprod : Integrable (fun z => D r s z i * conj (D s t z j)) P :=
    integrable_realizedCorrectedIncrement_mul_conj i j F ω start r s s t
  have hfutureConj : Integrable (fun z => conj (D s t z j)) P := by
    have hmem : MemLp (fun z => conj (D s t z j)) 2 P := by
      change MemLp (star (fun z => D s t z j)) 2 P
      exact (memLp_realizedCorrectedIncrement_two j F ω start s t).star
    exact hmem.integrable one_le_two
  have hpull := condExp_bilin_of_stronglyMeasurable_left
    (μ := P) (m := N s) (ContinuousLinearMap.mul ℝ ℂ)
    hpast hprod hfutureConj
  have hzero := condExp_conj_realizedContinuousCorrectedIncrement_jointNatural_zero
    j F ω start hst
  change P[fun z => D r s z i * conj (D s t z j) | N s] =ᵐ[P] 0
  filter_upwards [hpull, hzero] with z hz hzeroz
  simp only [Pi.zero_apply] at hzeroz ⊢
  change P[fun z => D r s z i * conj (D s t z j) | N s] z =
    D r s z i * P[fun z => conj (D s t z j) | N s] z at hz
  rw [hz, hzeroz, mul_zero]

/-- The integrated future/past cross-block covariance vanishes on the actual
quenched law.  This is not an independence assumption and says nothing about
same-block off-diagonal covariation. -/
theorem integral_futureIncrement_mul_conj_previousIncrement_eq_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    (∫ z, realizedCorrectedVectorIncrement F ω start s t z i *
      conj (realizedCorrectedVectorIncrement F ω start r s z j)
      ∂independentQuenchedLaw ω start) = 0 := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  let _ : IsProbabilityMeasure P := inferInstance
  have hmN : N s ≤ (inferInstance : MeasurableSpace QuenchedSpace) := N.le s
  let _ : IsFiniteMeasure (P.trim hmN) := isFiniteMeasure_trim hmN
  let _ : SigmaFinite (P.trim hmN) := inferInstance
  have hcond := condExp_futureIncrement_mul_conj_previousIncrement_jointNatural_zero
    i j F ω start hrs hst
  have hint := integral_condExp (μ := P) (m := N s)
    (f := fun z => D s t z i * conj (D r s z j)) hmN
  change (∫ z, D s t z i * conj (D r s z j) ∂P) = 0
  calc
    _ = ∫ z, P[fun z => D s t z i * conj (D r s z j) | N s] z ∂P := hint.symm
    _ = ∫ _z, (0 : ℂ) ∂P := integral_congr_ae hcond
    _ = 0 := integral_zero _ _

/-- Exact Hermitian covariance telescoping for two consecutive time blocks.
The same-block mixed increment products are precisely the two terms on the
right; no off-diagonal cancellation is used. -/
theorem integral_realizedCorrectedIncrement_twoBlockHermitian_eq_add
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    (∫ z, realizedCorrectedVectorIncrement F ω start r t z i *
      conj (realizedCorrectedVectorIncrement F ω start r t z j)
      ∂independentQuenchedLaw ω start) =
    (∫ z, realizedCorrectedVectorIncrement F ω start r s z i *
      conj (realizedCorrectedVectorIncrement F ω start r s z j)
      ∂independentQuenchedLaw ω start) +
    ∫ z, realizedCorrectedVectorIncrement F ω start s t z i *
      conj (realizedCorrectedVectorIncrement F ω start s t z j)
      ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let V := realizedCorrectedVectorProcess F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  have houter := integral_realizedCorrectedHermitianSecondMoment_eq_add_increment
    i j F ω start (hrs.trans hst)
  have hleft := integral_realizedCorrectedHermitianSecondMoment_eq_add_increment
    i j F ω start hrs
  have hright := integral_realizedCorrectedHermitianSecondMoment_eq_add_increment
    i j F ω start hst
  change (∫ z, D r t z i * conj (D r t z j) ∂P) =
    (∫ z, D r s z i * conj (D r s z j) ∂P) +
      ∫ z, D s t z i * conj (D s t z j) ∂P
  change (∫ z, V t z i * conj (V t z j) ∂P) =
    (∫ z, V r z i * conj (V r z j) ∂P) +
      ∫ z, D r t z i * conj (D r t z j) ∂P at houter
  change (∫ z, V s z i * conj (V s z j) ∂P) =
    (∫ z, V r z i * conj (V r z j) ∂P) +
      ∫ z, D r s z i * conj (D r s z j) ∂P at hleft
  change (∫ z, V t z i * conj (V t z j) ∂P) =
    (∫ z, V s z i * conj (V s z j) ∂P) +
      ∫ z, D s t z i * conj (D s t z j) ∂P at hright
  linear_combination hleft + hright - houter

/-- Real diagonal form of the two-time Hermitian propagation identity. -/
theorem integral_normSq_realizedCorrectedIncrement_eq_moment_sub
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r t : ℝ≥0} (hrt : r ≤ t) :
    (∫ z, Complex.normSq (realizedCorrectedVectorIncrement F ω start r t z i)
      ∂independentQuenchedLaw ω start) =
    (∫ z, Complex.normSq (realizedCorrectedVectorProcess F ω start t z i)
      ∂independentQuenchedLaw ω start) -
    ∫ z, Complex.normSq (realizedCorrectedVectorProcess F ω start r z i)
      ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let V := realizedCorrectedVectorProcess F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  have h := integral_realizedCorrectedHermitianSecondMoment_eq_add_increment
    i i F ω start hrt
  change (∫ z, V t z i * conj (V t z i) ∂P) =
    (∫ z, V r z i * conj (V r z i) ∂P) +
      ∫ z, D r t z i * conj (D r t z i) ∂P at h
  simp_rw [Complex.mul_conj] at h
  have hreal : (∫ z, Complex.normSq (V t z i) ∂P) =
      (∫ z, Complex.normSq (V r z i) ∂P) +
        ∫ z, Complex.normSq (D r t z i) ∂P := by
    exact_mod_cast h
  change (∫ z, Complex.normSq (D r t z i) ∂P) =
    (∫ z, Complex.normSq (V t z i) ∂P) -
      ∫ z, Complex.normSq (V r z i) ∂P
  linear_combination -hreal

/-- The actual two-time diagonal increment second moment, expressed by the
physical fixed-time occupation at both endpoints.  Subtracting the endpoints
keeps the age/current-density terms and the original unfinished self/cross
residues explicit. -/
theorem integral_normSq_realizedCorrectedIncrement_eq_occupation_density_residue_sub
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r t : ℝ≥0} (hr : 0 < r) (hrt : r ≤ t) :
    (∫ z, Complex.normSq (realizedCorrectedVectorIncrement F ω start r t z i)
      ∂independentQuenchedLaw ω start) =
    ((∫ z, fixedTimePhysicalBracketOccupation i F ω start t z
        ∂independentQuenchedLaw ω start) +
      (1 / 2 : ℝ) * (∫ z, realizedPhysicalJumpBracketDensity i F ω start t z
        ∂independentQuenchedLaw ω start) +
      ∫ z, unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (t : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start t z)
        ∂independentQuenchedLaw ω start) -
    ((∫ z, fixedTimePhysicalBracketOccupation i F ω start r z
        ∂independentQuenchedLaw ω start) +
      (1 / 2 : ℝ) * (∫ z, realizedPhysicalJumpBracketDensity i F ω start r z
        ∂independentQuenchedLaw ω start) +
      ∫ z, unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (r : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start r z)
        ∂independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let V := realizedCorrectedVectorProcess F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  have ht : 0 < t := hr.trans_le hrt
  have hmoment := integral_normSq_realizedCorrectedIncrement_eq_moment_sub
    i F ω start hrt
  have htocc := integral_normSq_realizedContinuousCorrectedProcess_eq_fixedTime_occupation_add_half_density_add_residue
    i F ω start ht
  have hrocc := integral_normSq_realizedContinuousCorrectedProcess_eq_fixedTime_occupation_add_half_density_add_residue
    i F ω start hr
  change (∫ z, Complex.normSq (D r t z i) ∂P) =
    ((∫ z, fixedTimePhysicalBracketOccupation i F ω start t z ∂P) +
      (1 / 2 : ℝ) * (∫ z, realizedPhysicalJumpBracketDensity i F ω start t z ∂P) +
      ∫ z, unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (t : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start t z) ∂P) -
    ((∫ z, fixedTimePhysicalBracketOccupation i F ω start r z ∂P) +
      (1 / 2 : ℝ) * (∫ z, realizedPhysicalJumpBracketDensity i F ω start r z ∂P) +
      ∫ z, unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (r : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start r z) ∂P)
  change (∫ z, Complex.normSq (D r t z i) ∂P) =
    (∫ z, Complex.normSq (V t z i) ∂P) - ∫ z, Complex.normSq (V r z i) ∂P at hmoment
  change (∫ z, Complex.normSq (V t z i) ∂P) =
    (∫ z, fixedTimePhysicalBracketOccupation i F ω start t z ∂P) +
      (1 / 2 : ℝ) * (∫ z, realizedPhysicalJumpBracketDensity i F ω start t z ∂P) +
      ∫ z, unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (t : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start t z) ∂P at htocc
  change (∫ z, Complex.normSq (V r z i) ∂P) =
    (∫ z, fixedTimePhysicalBracketOccupation i F ω start r z ∂P) +
      (1 / 2 : ℝ) * (∫ z, realizedPhysicalJumpBracketDensity i F ω start r z ∂P) +
      ∫ z, unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (r : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start r z) ∂P at hrocc
  rw [hmoment, htocc, hrocc]

/-- Arbitrary deterministic inverse spatial scaling preserves the exact
physical increment bridge, with the inverse-square factor displayed.  Thus no
bounded-normalization hypothesis is needed for this algebraic normalization;
for a genuinely nondegenerate rescaling take `a ≠ 0`. -/
theorem integral_normSq_inv_smul_realizedCorrectedIncrement_eq_normalized_occupation_density_residue_sub
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {r t : ℝ≥0} (hr : 0 < r) (hrt : r ≤ t) (a : ℝ) :
    (∫ z, Complex.normSq ((a : ℂ)⁻¹ *
        realizedCorrectedVectorIncrement F ω start r t z i)
      ∂independentQuenchedLaw ω start) =
    (a ^ 2)⁻¹ *
    (((∫ z, fixedTimePhysicalBracketOccupation i F ω start t z
        ∂independentQuenchedLaw ω start) +
      (1 / 2 : ℝ) * (∫ z, realizedPhysicalJumpBracketDensity i F ω start t z
        ∂independentQuenchedLaw ω start) +
      ∫ z, unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (t : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start t z)
        ∂independentQuenchedLaw ω start) -
    ((∫ z, fixedTimePhysicalBracketOccupation i F ω start r z
        ∂independentQuenchedLaw ω start) +
      (1 / 2 : ℝ) * (∫ z, realizedPhysicalJumpBracketDensity i F ω start r z
        ∂independentQuenchedLaw ω start) +
      ∫ z, unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (r : ℝ)) z)
        (realizedUnfinishedCorrection i F ω start r z)
        ∂independentQuenchedLaw ω start)) := by
  let P := independentQuenchedLaw ω start
  let D := realizedCorrectedVectorIncrement F ω start
  have hbase := integral_normSq_realizedCorrectedIncrement_eq_occupation_density_residue_sub
    i F ω start hr hrt
  change (∫ z, Complex.normSq ((a : ℂ)⁻¹ * D r t z i) ∂P) = (a ^ 2)⁻¹ * _
  calc
    _ = ∫ z, (a ^ 2)⁻¹ * Complex.normSq (D r t z i) ∂P := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [Complex.normSq_mul, map_inv₀, Complex.normSq_ofReal]
      rw [← inv_pow]
      ring
    _ = (a ^ 2)⁻¹ * ∫ z, Complex.normSq (D r t z i) ∂P :=
      integral_const_mul _ _
    _ = _ := by rw [hbase]

/-- Tower restriction of the positive-time predictable occupation identity to
the joint corrected natural past.  The physical density is still conditioned
on that past; it is not asserted to be natural-past measurable. -/
theorem condExp_currentJumpPhysicalBracketOccupation_jointNatural
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    let P := independentQuenchedLaw ω start
    P[currentJumpPhysicalBracketOccupation i F ω start s |
      jointCorrectedNaturalFiltration F ω start s] =ᵐ[P]
      fun z => (1 / 2 : ℝ) *
        P[realizedPhysicalJumpBracketDensity i F ω start s |
          jointCorrectedNaturalFiltration F ω start s] z := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let U := currentJumpPhysicalBracketOccupation i F ω start s
  let B := realizedPhysicalJumpBracketDensity i F ω start s
  let _ : IsProbabilityMeasure P := inferInstance
  have hNM : N s ≤ realTimePreStoppingMeasurableSpace s :=
    jointCorrectedPastSigma_le_preStopping F ω start s
  have hM : realTimePreStoppingMeasurableSpace s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    realTimePreStoppingMeasurableSpace_le s
  let _ : IsFiniteMeasure (P.trim hM) := isFiniteMeasure_trim hM
  let _ : SigmaFinite (P.trim hM) := inferInstance
  have htower := condExp_condExp_of_le (μ := P) (f := U) hNM hM
  have hpre := condExp_currentJumpPhysicalBracketOccupation_preStopping
    i F ω start hs
  have hcongr : P[P[U | realTimePreStoppingMeasurableSpace s] | N s] =ᵐ[P]
      P[predictableCurrentJumpPhysicalBracketOccupation i F ω start s | N s] :=
    condExp_congr_ae hpre
  have hscale : P[predictableCurrentJumpPhysicalBracketOccupation i F ω start s |
      N s] =ᵐ[P] fun z => (1 / 2 : ℝ) * P[B | N s] z := by
    have h := condExp_smul (1 / 2 : ℝ) B (N s) (μ := P)
    change P[(1 / 2 : ℝ) • B | N s] =ᵐ[P]
      fun z => (1 / 2 : ℝ) * P[B | N s] z
    filter_upwards [h] with z hz
    simpa only [Pi.smul_apply, smul_eq_mul] using hz
  change P[U | N s] =ᵐ[P] fun z => (1 / 2 : ℝ) * P[B | N s] z
  filter_upwards [htower, hcongr, hscale] with z hz hcongrz hscalez
  calc
    P[U | N s] z = P[P[U | realTimePreStoppingMeasurableSpace s] | N s] z := hz.symm
    _ = P[predictableCurrentJumpPhysicalBracketOccupation i F ω start s | N s] z :=
      hcongrz
    _ = (1 / 2 : ℝ) * P[B | N s] z := hscalez

/-- Deterministic normalization of the joint-natural remaining-current bridge.
This does not condition the unfinished path residue or prove an integrated-out
age correction zero. -/
theorem condExp_const_mul_currentJumpPhysicalBracketOccupation_jointNatural
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (c : ℝ) :
    let P := independentQuenchedLaw ω start
    P[fun z => c * currentJumpPhysicalBracketOccupation i F ω start s z |
      jointCorrectedNaturalFiltration F ω start s] =ᵐ[P]
      fun z => c * ((1 / 2 : ℝ) *
        P[realizedPhysicalJumpBracketDensity i F ω start s |
          jointCorrectedNaturalFiltration F ω start s] z) := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let U := currentJumpPhysicalBracketOccupation i F ω start s
  let B := realizedPhysicalJumpBracketDensity i F ω start s
  have hmain := condExp_currentJumpPhysicalBracketOccupation_jointNatural
    i F ω start hs
  have hscale := condExp_smul c U (N s) (μ := P)
  change P[c • U | N s] =ᵐ[P] fun z => c * ((1 / 2 : ℝ) * P[B | N s] z)
  filter_upwards [hscale, hmain] with z hz hmainz
  simp only [Pi.smul_apply, smul_eq_mul] at hz ⊢
  rw [hz, hmainz]

end

end SquareIce.FullPlaneWalk.JointHermitianCovariation
