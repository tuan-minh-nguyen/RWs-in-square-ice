/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.PhysicalStoppedIncrementModulus
import SquareIce.Probability.NaturalPhysicalOccupationCandidate
import SquareIce.Probability.CorrectedNaturalProjectedCurrentMartingale

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Lag-sensitive arbitrary stopped increments of the corrected process

A common right-continuous version turns fixed-time almost-everywhere equality
into indistinguishability through the countable dyadic grid.  Applied to the
proved fixed-time cancellation of the joint-natural current/unfinished
projection, this removes that projection rigorously from the existing arbitrary
stopped second-moment identity.  The literal physical occupation then supplies
a bound by twice its completed-jump energy cap times the expected optional lag.

No right version, prefix reconstruction, null-set visibility or accelerated
time scale is constructed here.  The supplied right-version premise remains
explicit.  This is not a supremum modulus, a normalized bracket limit, an
Aldous condition, tightness, FCLT, QIP, changing-cell or response result.
-/

open Filter Function MeasurableSpace MeasureTheory Set TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.PhysicalStoppedIncrementLagBound

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.CorrectedNaturalJointRawExitStopped
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquare
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedResidueVersion
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedCurrentMartingale
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate
open SquareIce.FullPlaneWalk.PhysicalStoppedIncrementModulus
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2

/-- Two pathwise right-continuous real processes which agree almost surely at
each fixed dyadic time are indistinguishable.  The countable exceptional set
is fixed before the uncountable time quantifier. -/
theorem ae_forall_eq_of_rightContinuous_of_dyadic_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℝ≥0 → Ω → ℝ}
    (hX : ∀ z t, ContinuousWithinAt (fun u => X u z) (Set.Ici t) t)
    (hY : ∀ z t, ContinuousWithinAt (fun u => Y u z) (Set.Ici t) t)
    (hxy : ∀ n k, X (dyadicGrid n k) =ᵐ[μ] Y (dyadicGrid n k)) :
    ∀ᵐ z ∂μ, ∀ t, X t z = Y t z := by
  have hcommon : ∀ᵐ z ∂μ, ∀ n k,
      X (dyadicGrid n k) z = Y (dyadicGrid n k) z := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro k
    exact hxy n k
  filter_upwards [hcommon] with z hz
  intro t
  have hu : Tendsto (fun n => dyadicCeiling n t) atTop (𝓝[≥] t) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨tendsto_dyadicCeiling t,
      Eventually.of_forall fun n => le_dyadicCeiling n t⟩
  have hXt : Tendsto (fun n => X (dyadicCeiling n t) z) atTop (𝓝 (X t z)) :=
    (hX z t).tendsto.comp hu
  have hYt : Tendsto (fun n => Y (dyadicCeiling n t) z) atTop (𝓝 (Y t z)) :=
    (hY z t).tendsto.comp hu
  have hseq : (fun n => X (dyadicCeiling n t) z) =
      fun n => Y (dyadicCeiling n t) z := by
    funext n
    simpa only [← dyadicGrid_ceilingIndex] using hz n (dyadicCeilingIndex n t)
  exact tendsto_nhds_unique hXt (by rw [hseq]; exact hYt)

/-- A common right-continuous version of the canonical projected residue is
almost surely zero at every time.  This uses the proved deterministic-time
cancellation on the dyadic grid and right-continuity, not a fresh optional-time
vanishing hypothesis. -/
theorem ae_forall_jointNaturalCurrentResidueProjection_eq_zero_of_rightVersion
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (v : ProjectedResidueRightVersion i F ω start) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t,
      jointNaturalCurrentResidueProjection i F ω start t z = 0 := by
  let P := independentQuenchedLaw ω start
  let Q := jointNaturalCurrentResidueProjection i F ω start
  have hrep : ∀ᵐ z ∂P, ∀ t, v.representative t z = Q t z :=
    v.indistinguishable
  have hzero : ∀ᵐ z ∂P, ∀ t, v.representative t z = 0 := by
    apply ae_forall_eq_of_rightContinuous_of_dyadic_ae_eq
      (μ := P) (X := v.representative) (Y := fun _ _ => 0)
    · exact v.rightContinuous
    · intro z t
      exact continuousWithinAt_const
    · intro n k
      exact (ae_eq_jointProjection_of_common v (dyadicGrid n k)).trans
        (jointNaturalCurrentResidueProjection_eq_zero i F ω start (dyadicGrid n k))
  filter_upwards [hrep, hzero] with z hzrep hzzero
  intro t
  change Q t z = 0
  rw [← hzrep t, hzzero t]

/-- Consequently the canonical projected residue vanishes at every random
finite-time evaluation, including arbitrary optional times.  No measurability
or stopping-time property of the evaluation is needed for this AE statement. -/
theorem stoppedValue_jointNaturalCurrentResidueProjection_eq_zero_of_rightVersion
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (v : ProjectedResidueRightVersion i F ω start)
    (τ : QuenchedSpace → WithTop ℝ≥0) :
    stoppedValue (jointNaturalCurrentResidueProjection i F ω start) τ =ᵐ[
      independentQuenchedLaw ω start] 0 := by
  filter_upwards [ae_forall_jointNaturalCurrentResidueProjection_eq_zero_of_rightVersion
    i F ω start v] with z hz
  exact hz (τ z).untopA


/-- The supplied occupation version and the literal physical occupation are
indistinguishable, again because both are right-continuous and not merely
because their fixed-time laws agree. -/
theorem ae_forall_occupationVersion_eq_of_rightContinuous
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t,
      A t z = fixedTimePhysicalBracketOccupation i F ω start t z := by
  apply ae_forall_eq_of_rightContinuous_of_dyadic_ae_eq
    (μ := independentQuenchedLaw ω start) hAcont
  · intro z t
    exact (continuous_fixedTimePhysicalBracketOccupation
      i F ω start z).continuousAt.continuousWithinAt
  · intro n k
    exact hAversion (dyadicGrid n k)

/-- Every bounded joint-natural optional evaluation of a predictable
right-continuous occupation version is integrable.  The all-time comparison
with the physical occupation supplies its terminal dominant. -/
theorem integrable_stoppedValue_occupationVersion_of_rightContinuous
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    Integrable (stoppedValue A τ) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let O := fixedTimePhysicalBracketOccupation i F ω start
  have hAprog : IsStronglyProgressive (jointCorrectedNaturalFiltration F ω start) A := by
    intro s
    apply (hApred.isStronglyProgressive s).mono
    change MeasurableSpace.prod Subtype.instMeasurableSpace
        (correctedPastSigma i F ω start s) ≤
      MeasurableSpace.prod Subtype.instMeasurableSpace
        (jointCorrectedPastSigma F ω start s)
    unfold MeasurableSpace.prod
    exact sup_le_sup le_rfl (MeasurableSpace.comap_mono
      (correctedPastSigma_le_jointCorrectedPastSigma i F ω start s))
  have hmeas : AEStronglyMeasurable (stoppedValue A τ) P :=
    ((measurable_stoppedValue hAprog hτ).stronglyMeasurable.mono
      (hτ.measurableSpace_le_of_le hτT)).aestronglyMeasurable
  have hAO := ae_forall_occupationVersion_eq_of_rightContinuous
    i F ω start A hAcont hAversion
  apply (integrable_fixedTimePhysicalBracketOccupation i F ω start T).mono' hmeas
  filter_upwards [hAO] with z hz
  change ‖A (τ z).untopA z‖ ≤ O T z
  rw [hz (τ z).untopA, Real.norm_of_nonneg
    (fixedTimePhysicalBracketOccupation_nonneg i F ω start (τ z).untopA z)]
  exact monotone_fixedTimePhysicalBracketOccupation i F ω start z
    (WithTop.untopA_le (hτT z))

/-- Under precisely the common right-version premise used for optional
sampling, the arbitrary stopped increment is exactly compensated by the
stopped occupation increment.  The canonical projected residue is proved to
vanish, rather than being discarded by convention. -/
theorem integral_normSq_stoppedValue_realizedContinuousCorrectedProcess_sub_eq_occupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (v : ProjectedResidueRightVersion i F ω start)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) σ)
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    (∫ z, Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) τ z -
      stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) σ z) ∂independentQuenchedLaw ω start) =
      ∫ z, (stoppedValue A τ z - stoppedValue A σ z)
        ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let Q := jointNaturalCurrentResidueProjection i F ω start
  have hmain :=
    integral_normSq_stoppedValue_realizedContinuousCorrectedProcess_sub_arbitrary_eq_occupation_add_projectedResidue
      i F ω start A hApred hAversion hAcont v hσ hτ hστ hτT
  have hQτ : stoppedValue Q τ =ᵐ[P] 0 :=
    stoppedValue_jointNaturalCurrentResidueProjection_eq_zero_of_rightVersion
      i F ω start v τ
  have hQσ : stoppedValue Q σ =ᵐ[P] 0 :=
    stoppedValue_jointNaturalCurrentResidueProjection_eq_zero_of_rightVersion
      i F ω start v σ
  change (∫ z, Complex.normSq (stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ z -
    stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) σ z) ∂P) = _
  rw [hmain]
  apply integral_congr_ae
  filter_upwards [hQτ, hQσ] with z htz hsz
  change (stoppedValue A τ z + stoppedValue Q τ z) -
    (stoppedValue A σ z + stoppedValue Q σ z) =
      stoppedValue A τ z - stoppedValue A σ z
  rw [show stoppedValue Q τ z = 0 from htz,
    show stoppedValue Q σ z = 0 from hsz]
  ring


/-- **Arbitrary stopped lag-sensitive increment modulus.**  The stopped
second moment is bounded by twice the completed-jump energy cap times the
expected literal lag `τ-σ`.  The bound applies to natural stopping times of
arbitrary range on the joint filtration. -/
theorem integral_normSq_stoppedValue_realizedContinuousCorrectedProcess_sub_le_energyCap_mul_integral_lag
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (v : ProjectedResidueRightVersion i F ω start)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) σ)
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    (∫ z, Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) τ z -
      stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) σ z) ∂independentQuenchedLaw ω start) ≤
      2 * completedJumpEnergyCap i F ω start *
        (∫ z, (((τ z).untopA : ℝ) - ((σ z).untopA : ℝ))
          ∂independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let O := fixedTimePhysicalBracketOccupation i F ω start
  let E := completedJumpEnergyCap i F ω start
  let L : QuenchedSpace → ℝ := fun z => ((τ z).untopA : ℝ) - ((σ z).untopA : ℝ)
  have hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0) := fun z => (hστ z).trans (hτT z)
  have hστuntop (z : QuenchedSpace) : (σ z).untopA ≤ (τ z).untopA :=
    WithTop.untopA_mono
      (ne_top_of_le_ne_top WithTop.coe_ne_top (hτT z)) (hστ z)
  have hEq :=
    integral_normSq_stoppedValue_realizedContinuousCorrectedProcess_sub_eq_occupation
      i F ω start A hApred hAversion hAcont v hσ hτ hστ hτT
  change (∫ z, Complex.normSq (stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ z -
    stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) σ z) ∂P) ≤ 2 * E * ∫ z, L z ∂P
  rw [hEq]
  have hAτ : Integrable (stoppedValue A τ) P :=
    integrable_stoppedValue_occupationVersion_of_rightContinuous
      i F ω start A hApred hAversion hAcont hτ hτT
  have hAσ : Integrable (stoppedValue A σ) P :=
    integrable_stoppedValue_occupationVersion_of_rightContinuous
      i F ω start A hApred hAversion hAcont hσ hσT
  have hAO := ae_forall_occupationVersion_eq_of_rightContinuous
    i F ω start A hAcont hAversion
  have hstop : (fun z => stoppedValue A τ z - stoppedValue A σ z) =ᵐ[P]
      fun z => stoppedValue O τ z - stoppedValue O σ z := by
    filter_upwards [hAO] with z hz
    change A (τ z).untopA z - A (σ z).untopA z =
      O (τ z).untopA z - O (σ z).untopA z
    rw [hz (τ z).untopA, hz (σ z).untopA]
  have hOint : Integrable (fun z => stoppedValue O τ z - stoppedValue O σ z) P :=
    (hAτ.sub hAσ).congr hstop
  have hτmeas : Measurable (fun z => (τ z).untopA) :=
    ((hτ.measurable_of_le hτT).untopA).mono
      ((jointCorrectedNaturalFiltration F ω start).le T) le_rfl
  have hσmeas : Measurable (fun z => (σ z).untopA) :=
    ((hσ.measurable_of_le hσT).untopA).mono
      ((jointCorrectedNaturalFiltration F ω start).le T) le_rfl
  have hLmeas : AEStronglyMeasurable L P :=
    ((NNReal.continuous_coe.measurable.comp hτmeas).sub
      (NNReal.continuous_coe.measurable.comp hσmeas)).aestronglyMeasurable
  have hLnorm : ∀ᵐ z ∂P, ‖L z‖ ≤ (T : ℝ) := by
    filter_upwards with z
    have hτle : ((τ z).untopA : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast WithTop.untopA_le (hτT z)
    have hστreal : ((σ z).untopA : ℝ) ≤ ((τ z).untopA : ℝ) := by
      exact_mod_cast hστuntop z
    have hL0 : 0 ≤ L z := sub_nonneg.mpr hστreal
    rw [Real.norm_of_nonneg hL0]
    have hσ0 : 0 ≤ ((σ z).untopA : ℝ) := by positivity
    dsimp only [L]
    linarith
  have hLint : Integrable L P := (integrable_const (T : ℝ)).mono' hLmeas hLnorm
  calc
    (∫ z, (stoppedValue A τ z - stoppedValue A σ z) ∂P) =
        ∫ z, (stoppedValue O τ z - stoppedValue O σ z) ∂P := integral_congr_ae hstop
    _ ≤ ∫ z, 2 * E * L z ∂P := by
      apply integral_mono hOint (hLint.const_mul (2 * E))
      intro z
      change O (τ z).untopA z - O (σ z).untopA z ≤ 2 * E * L z
      exact fixedTimePhysicalBracketOccupation_sub_le_two_energyCap_mul
        i F ω start (hστuntop z) z
    _ = 2 * E * ∫ z, L z ∂P := integral_const_mul _ _

/-- Inverse-square amplitude normalization of the stopped lag estimate.  The
left integrand is exactly the squared norm after amplitude division by `a`;
no change to the raw stopping times or to the clock normalization is hidden. -/
theorem integral_inverseSquare_normSq_stoppedValue_realizedContinuousCorrectedProcess_sub_le
    (a : ℝ) (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (v : ProjectedResidueRightVersion i F ω start)
    {σ τ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) σ)
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ)
    (hστ : σ ≤ τ) {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) :
    (∫ z, (a ^ 2)⁻¹ * Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) τ z -
      stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) σ z) ∂independentQuenchedLaw ω start) ≤
      (a ^ 2)⁻¹ * (2 * completedJumpEnergyCap i F ω start *
        (∫ z, (((τ z).untopA : ℝ) - ((σ z).untopA : ℝ))
          ∂independentQuenchedLaw ω start)) := by
  let P := independentQuenchedLaw ω start
  calc
    _ = (a ^ 2)⁻¹ * (∫ z, Complex.normSq (stoppedValue
        (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) τ z -
      stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) σ z) ∂P) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_normSq_stoppedValue_realizedContinuousCorrectedProcess_sub_le_energyCap_mul_integral_lag
        i F ω start A hApred hAversion hAcont v hσ hτ hστ hτT)
      (inv_nonneg.mpr (sq_nonneg a))

end

end SquareIce.FullPlaneWalk.PhysicalStoppedIncrementLagBound
