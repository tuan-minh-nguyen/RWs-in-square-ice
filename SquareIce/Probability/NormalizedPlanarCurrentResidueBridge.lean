/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingFieldWhittPlanarIntervalSup
import SquareIce.Probability.PhysicalCurrentResidueIntegratedControl

/-!
# Annealed and quenched planar jump/current-residue bridge

The two nonnegative quenched quantities below are the expectation of the sum
of the two pathwise interval suprema and the sum, over both axes, of the
integrated absolute inverse-square current/residue corrections.  They share
`T*q`, `a`, the starting point and the environment, but their field inputs are
kept separate.  The exact annealed decomposition needs environment
integrability of the actual residue controls.  The explicit fixed-horizon
majorant uses the proved `a⁻²` residue envelope.

For a sequence, summability of the annealed normalized fourth-jump moments
and of the annealed integrated two-axis residue controls gives one common
full-probability environment event on which the sum of both quenched
quantities tends to zero.  The residue summability can be supplied through
the explicit envelopes.  These are statistical hypotheses; no independence,
tightness, bracket convergence or corrector-removal statement is inferred.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

set_option maxHeartbeats 1600000

namespace SquareIce.FullPlaneWalk.NormalizedPlanarCurrentResidueBridge

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open RealizedTrajectory RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.QuenchedChangingField
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
open SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
open SquareIce.FullPlaneWalk.WhittCoordinateJump
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
open SquareIce.FullPlaneWalk.ChangingFieldMaximalJump
open SquareIce.FullPlaneWalk.ChangingFieldRealPathMaxJump
open SquareIce.FullPlaneWalk.ChangingFieldWhittIntervalSup
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.PhysicalSecondMomentEnvelope
open SquareIce.FullPlaneWalk.PhysicalCurrentResidueIntegratedControl
open SquareIce.FullPlaneWalk.ChangingFieldWhittPlanarIntervalSup

/-- The common positive-real horizon, represented in the type used by the
physical current/residue interface.  For positive `T` and `q` it is positive. -/
noncomputable def physicalRawHorizon (T : ℝ) (q : ℝ≥0) : ℝ≥0 :=
  (T * (q : ℝ)).toNNReal

lemma physicalRawHorizon_pos {T : ℝ} (hT : 0 < T) {q : ℝ≥0} (hq : 0 < q) :
    0 < physicalRawHorizon T q := by
  exact Real.toNNReal_pos.2 (mul_pos hT (by exact_mod_cast hq))

/-- One-axis quenched integrated absolute current/residue correction at the
same raw horizon and inverse-square normalization as the planar jump term. -/
noncomputable def quenchedIntegratedNormalizedCurrentResidue
    (a T : ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (q : ℝ≥0) : ℝ :=
  ∫ z, |(a ^ 2)⁻¹ * physicalCurrentResidueCorrection i F ω start
    (physicalRawHorizon T q) z| ∂independentQuenchedLaw ω start

lemma quenchedIntegratedNormalizedCurrentResidue_nonneg
    (a T : ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (q : ℝ≥0) :
    0 ≤ quenchedIntegratedNormalizedCurrentResidue a T i F ω start q := by
  exact integral_nonneg fun z => abs_nonneg _

/-- Both physical axes, summed after taking each quenched integral. -/
noncomputable def quenchedIntegratedNormalizedCurrentResidueBothAxes
    (a T : ℝ) (F : Axis → BoundedObservable)
    (ω : Environment) (start : Lattice) (q : ℝ≥0) : ℝ :=
  ∑ i : Axis, quenchedIntegratedNormalizedCurrentResidue a T i (F i) ω start q

lemma quenchedIntegratedNormalizedCurrentResidueBothAxes_nonneg
    (a T : ℝ) (F : Axis → BoundedObservable)
    (ω : Environment) (start : Lattice) (q : ℝ≥0) :
    0 ≤ quenchedIntegratedNormalizedCurrentResidueBothAxes a T F ω start q := by
  exact Finset.sum_nonneg fun i _ =>
    quenchedIntegratedNormalizedCurrentResidue_nonneg a T i (F i) ω start q

/-- The two quenched quantities transported by this file.  The first sum is
inside the path integral: both coordinate interval suprema are formed before
integration. -/
noncomputable def quenchedNormalizedPlanarIntervalCurrentResidueControl
    (u : Environment → WithLp 2 (ℝ × ℝ)) (H : ℝ → WithLp 2 (ℝ × ℝ))
    (T a : ℝ) (F : Axis → BoundedObservable)
    (ω : Environment) (start : Lattice) (q : ℝ≥0) : ℝ :=
  (∫ z, realPathPlanarSquaredJumpIntervalSup
      (fun i => normalizedAcceleratedCorrectedRealPath u H T a ω start z i) q
      ∂independentQuenchedLaw ω start) +
    quenchedIntegratedNormalizedCurrentResidueBothAxes a T F ω start q

/-- The already proved fully explicit inverse-square envelope for one axis. -/
noncomputable def normalizedCurrentResidueEnvelope
    (a T : ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (q : ℝ≥0) : ℝ :=
  (a ^ 2)⁻¹ * (completedJumpEnergyCap i F ω start + unfinishedJumpL2Bound F +
    2 * Real.sqrt ((2 * correctedCoordinateSecondMomentEnvelope i F ω start
      (physicalRawHorizon T q) + 2 * unfinishedJumpL2Bound F) * unfinishedJumpL2Bound F))

lemma quenchedIntegratedNormalizedCurrentResidue_le_envelope
    {T : ℝ} (hT : 0 < T) (a : ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {q : ℝ≥0} (hq : 0 < q) :
    quenchedIntegratedNormalizedCurrentResidue a T i F ω start q ≤
      normalizedCurrentResidueEnvelope a T i F ω start q := by
  exact integral_abs_inverseSquare_normalizedPhysicalCurrentResidueCorrection_le_envelope
    a i F ω start (physicalRawHorizon_pos hT hq)

lemma quenchedNormalizedPlanarIntervalCurrentResidueControl_nonneg
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (F : Axis → BoundedObservable) (ω : Environment) (start : Lattice)
    {q : ℝ≥0} (hq : 0 < q) :
    0 ≤ quenchedNormalizedPlanarIntervalCurrentResidueControl u H T a F ω start q := by
  exact add_nonneg
    (integral_nonneg fun z =>
      realPathPlanarSquaredJumpIntervalSup_normalizedAcceleratedCorrectedRealPath_nonneg
        u hH hT a ω start z hq)
    (quenchedIntegratedNormalizedCurrentResidueBothAxes_nonneg a T F ω start q)

/-- Exact annealed decomposition.  `hRint` is the statistical Fubini input;
it is not inferred from the algebraic residue envelope. -/
theorem integral_quenchedNormalizedPlanarIntervalCurrentResidueControl_eq
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    {H : ℝ → WithLp 2 (ℝ × ℝ)} (hH : Continuous H)
    {T : ℝ} (hT : 0 < T) (a : ℝ) (F : Axis → BoundedObservable)
    (start : Lattice) {q : ℝ≥0} (hq : 0 < q)
    (hRint : ∀ i, Integrable (fun ω =>
      quenchedIntegratedNormalizedCurrentResidue a T i (F i) ω start q) D.π) :
    (∫ ω, quenchedNormalizedPlanarIntervalCurrentResidueControl
      u H T a F ω start q ∂D.π) =
    annealedRealPathPlanarSquaredJumpIntervalSup D u H T a start q +
      ∑ i : Axis, ∫ ω, quenchedIntegratedNormalizedCurrentResidue
        a T i (F i) ω start q ∂D.π := by
  have hAint := (integrable_and_annealedRealPathPlanarSquaredJumpIntervalSup_le_sqrt
    D hu hB hbound hH hT a start hq).1
  have hsumInt : Integrable (fun ω =>
      quenchedIntegratedNormalizedCurrentResidueBothAxes a T F ω start q) D.π := by
    exact integrable_finsetSum Finset.univ (fun i _ => hRint i)
  unfold quenchedNormalizedPlanarIntervalCurrentResidueControl
  rw [integral_add hAint hsumInt]
  change annealedRealPathPlanarSquaredJumpIntervalSup D u H T a start q + _ = _
  congr 1
  exact integral_finsetSum Finset.univ (fun i _ => hRint i)

/-- Fixed-horizon quenched comparison.  The square root uses the actual
quenched fourth moment; both residue axes retain their own caps and terminal
second-moment envelopes. -/
theorem quenchedNormalizedPlanarIntervalCurrentResidueControl_le
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    {H : ℝ → WithLp 2 (ℝ × ℝ)} (hH : Continuous H)
    {T : ℝ} (hT : 0 < T) (a : ℝ) (F : Axis → BoundedObservable)
    (ω : Environment) (start : Lattice) {q : ℝ≥0} (hq : 0 < q) :
    quenchedNormalizedPlanarIntervalCurrentResidueControl u H T a F ω start q ≤
      Real.sqrt (2 * (fullPlaneQuenchedCorrectedFourthJumpMoment
        u ω start (T * (q : ℝ)) / a ^ 4)) +
      ∑ i : Axis, normalizedCurrentResidueEnvelope a T i (F i) ω start q := by
  apply add_le_add
  · exact (integrable_and_integral_realPathPlanarSquaredJumpIntervalSup_le_sqrt
      hu hB hbound hH hT a ω start hq).2
  · exact Finset.sum_le_sum fun i _ =>
      quenchedIntegratedNormalizedCurrentResidue_le_envelope hT a i (F i) ω start hq

/-- Annealed version with an integrable explicit majorant on each residue
axis.  The two supplied integrability hypotheses are deliberately distinct:
one concerns the actual controls, the other their deterministic-form envelopes. -/
theorem annealedNormalizedPlanarIntervalCurrentResidueControl_le
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    {H : ℝ → WithLp 2 (ℝ × ℝ)} (hH : Continuous H)
    {T : ℝ} (hT : 0 < T) (a : ℝ) (F : Axis → BoundedObservable)
    (start : Lattice) {q : ℝ≥0} (hq : 0 < q)
    (hRint : ∀ i, Integrable (fun ω =>
      quenchedIntegratedNormalizedCurrentResidue a T i (F i) ω start q) D.π)
    (hEint : ∀ i, Integrable (fun ω =>
      normalizedCurrentResidueEnvelope a T i (F i) ω start q) D.π) :
    (∫ ω, quenchedNormalizedPlanarIntervalCurrentResidueControl
      u H T a F ω start q ∂D.π) ≤
    Real.sqrt (2 * (fullPlaneAnnealedCorrectedFourthJumpMoment
      D u start (T * (q : ℝ)) / a ^ 4)) +
    ∑ i : Axis, ∫ ω, normalizedCurrentResidueEnvelope a T i (F i) ω start q ∂D.π := by
  rw [integral_quenchedNormalizedPlanarIntervalCurrentResidueControl_eq
    D hu hB hbound hH hT a F start hq hRint]
  apply add_le_add
  · exact (integrable_and_annealedRealPathPlanarSquaredJumpIntervalSup_le_sqrt
      D hu hB hbound hH hT a start hq).2
  · exact Finset.sum_le_sum fun i _ => integral_mono (hRint i) (hEint i) fun ω =>
      quenchedIntegratedNormalizedCurrentResidue_le_envelope hT a i (F i) ω start hq

/-- Summable explicit residue envelopes imply summability of the actual
integrated two-axis controls.  This is the only way envelopes enter the
subsequent almost-every-environment theorem. -/
theorem summable_annealedCurrentResidueBothAxes_of_summable_envelope
    (D : StationaryModel) (F : Axis → BoundedObservable) (T a : ℕ → ℝ)
    (hT : ∀ n, 0 < T n) (start : Lattice) {q : ℝ≥0} (hq : 0 < q)
    (hRint : ∀ n i, Integrable (fun ω => quenchedIntegratedNormalizedCurrentResidue
      (a n) (T n) i (F i) ω start q) D.π)
    (hEint : ∀ n i, Integrable (fun ω => normalizedCurrentResidueEnvelope
      (a n) (T n) i (F i) ω start q) D.π)
    (hEsum : Summable (fun n => ∑ i : Axis, ∫ ω, normalizedCurrentResidueEnvelope
      (a n) (T n) i (F i) ω start q ∂D.π)) :
    Summable (fun n => ∫ ω, quenchedIntegratedNormalizedCurrentResidueBothAxes
      (a n) (T n) F ω start q ∂D.π) := by
  apply hEsum.of_nonneg_of_le
  · intro n
    exact integral_nonneg fun ω =>
      quenchedIntegratedNormalizedCurrentResidueBothAxes_nonneg (a n) (T n) F ω start q
  · intro n
    rw [show (∫ ω, quenchedIntegratedNormalizedCurrentResidueBothAxes
        (a n) (T n) F ω start q ∂D.π) =
        ∑ i : Axis, ∫ ω, quenchedIntegratedNormalizedCurrentResidue
          (a n) (T n) i (F i) ω start q ∂D.π from
      integral_finsetSum Finset.univ (fun i _ => hRint n i)]
    exact Finset.sum_le_sum fun i _ => integral_mono (hRint n i) (hEint n i) fun ω =>
      quenchedIntegratedNormalizedCurrentResidue_le_envelope
        (hT n) (a n) i (F i) ω start hq

/-- A common environment event for both physical quenched quantities.
`hRint` and `hRsum` are supplied statistical controls.  The intervals use raw
horizon `T n*q`, both residue axes use its `toNNReal`, and neither `a n` nor
its inverse-zero convention is strengthened. -/
theorem ae_tendsto_quenchedNormalizedPlanarIntervalCurrentResidueControl
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (H : ℕ → ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℕ → ℝ) (F : Axis → BoundedObservable)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n) (hT : ∀ n, 0 < T n)
    (hH : ∀ n, Continuous (H n)) (start : Lattice) {q : ℝ≥0} (hq : 0 < q)
    (hRint : ∀ n i, Integrable (fun ω => quenchedIntegratedNormalizedCurrentResidue
      (a n) (T n) i (F i) ω start q) D.π)
    (hRsum : Summable (fun n => ∫ ω, quenchedIntegratedNormalizedCurrentResidueBothAxes
      (a n) (T n) F ω start q ∂D.π))
    (hmoment : Summable (fun n => fullPlaneAnnealedCorrectedFourthJumpMoment
      D (U n) start (T n * (q : ℝ)) / a n ^ 4)) :
    ∀ᵐ ω ∂D.π, Tendsto (fun n => quenchedNormalizedPlanarIntervalCurrentResidueControl
      (U n) (H n) (T n) (a n) F ω start q) atTop (𝓝 0) := by
  have h4 := ae_summable_normalized_fullPlaneQuenchedCorrectedFourthJumpMoment
    D U B hu hB hbound start (fun n => T n * (q : ℝ)) a hmoment
  have hR := ae_summable_of_summable_integral_of_nonneg
    (f := fun n ω => quenchedIntegratedNormalizedCurrentResidueBothAxes
      (a n) (T n) F ω start q)
    (fun n => integrable_finsetSum Finset.univ (fun i _ => hRint n i))
    (fun n ω => quenchedIntegratedNormalizedCurrentResidueBothAxes_nonneg
      (a n) (T n) F ω start q) hRsum
  filter_upwards [h4, hR] with ω hω4 hωR
  have hm : Tendsto (fun n => fullPlaneQuenchedCorrectedFourthJumpMoment
      (U n) ω start (T n * (q : ℝ)) / a n ^ 4) atTop (𝓝 0) :=
    hω4.tendsto_atTop_zero
  have hA : Tendsto (fun n => ∫ z, realPathPlanarSquaredJumpIntervalSup
      (fun i => normalizedAcceleratedCorrectedRealPath
        (U n) (H n) (T n) (a n) ω start z i) q
      ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
    apply squeeze_zero
    · intro n
      exact integral_nonneg fun z =>
        realPathPlanarSquaredJumpIntervalSup_normalizedAcceleratedCorrectedRealPath_nonneg
          (U n) (hH n) (hT n) (a n) ω start z hq
    · intro n
      exact (integrable_and_integral_realPathPlanarSquaredJumpIntervalSup_le_sqrt
        (hu n) (hB n) (hbound n) (hH n) (hT n) (a n) ω start hq).2
    · have htwo := hm.const_mul (2 : ℝ)
      simpa using htwo.sqrt
  have hsum := hA.add hωR.tendsto_atTop_zero
  simpa only [quenchedNormalizedPlanarIntervalCurrentResidueControl, add_zero] using hsum

/-- Envelope specialization of the common-event theorem.  The actual residue
controls and their envelopes must both be environment-integrable; summability
is required only of the larger annealed envelope. -/
theorem ae_tendsto_quenchedNormalizedPlanarIntervalCurrentResidueControl_of_envelope
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (H : ℕ → ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℕ → ℝ) (F : Axis → BoundedObservable)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n) (hT : ∀ n, 0 < T n)
    (hH : ∀ n, Continuous (H n)) (start : Lattice) {q : ℝ≥0} (hq : 0 < q)
    (hRint : ∀ n i, Integrable (fun ω => quenchedIntegratedNormalizedCurrentResidue
      (a n) (T n) i (F i) ω start q) D.π)
    (hEint : ∀ n i, Integrable (fun ω => normalizedCurrentResidueEnvelope
      (a n) (T n) i (F i) ω start q) D.π)
    (hEsum : Summable (fun n => ∑ i : Axis, ∫ ω, normalizedCurrentResidueEnvelope
      (a n) (T n) i (F i) ω start q ∂D.π))
    (hmoment : Summable (fun n => fullPlaneAnnealedCorrectedFourthJumpMoment
      D (U n) start (T n * (q : ℝ)) / a n ^ 4)) :
    ∀ᵐ ω ∂D.π, Tendsto (fun n => quenchedNormalizedPlanarIntervalCurrentResidueControl
      (U n) (H n) (T n) (a n) F ω start q) atTop (𝓝 0) := by
  exact ae_tendsto_quenchedNormalizedPlanarIntervalCurrentResidueControl
    D U B H T a F hu hB hbound hT hH start hq hRint
    (summable_annealedCurrentResidueBothAxes_of_summable_envelope
      D F T a hT start hq hRint hEint hEsum) hmoment

end

end SquareIce.FullPlaneWalk.NormalizedPlanarCurrentResidueBridge
