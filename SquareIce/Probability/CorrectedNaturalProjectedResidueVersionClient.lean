/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalProjectedResidueVersion
import SquareIce.Probability.CorrectedNaturalFittedOptionalRightContinuousClient

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Exact diagonal representative obstruction and a non-dyadic client

Singleton indicators on a restricted real Lebesgue measure give a completely
explicit conditional-expectation representative phenomenon.  Every fixed-time
spike is AE equal to the conditional expectation of zero, but no common AE event
can make the whole diagonal family agree with zero.  At the non-dyadic time and
path `1/3` the spike has value one and is not right-continuous.  This is an
abstract representative obstruction, not a square-ice path law.

The second part applies the actual common-event theorem to the diagonal raw
exit.  On its explicit constant-gap fibre that exit is exactly `1/3`; arbitrary
optional sampling still requires the supplied common-event right version.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalProjectedResidueVersionClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquare
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedOptionalRightContinuous
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedOptionalRightContinuousClient
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibility
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedResidueVersion

/-- Restricted real Lebesgue measure, of total mass one. -/
noncomputable def conditionalDiagonalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc 0 1)

/-- The diagonal singleton spike, with value one exactly at `z=t`. -/
noncomputable def conditionalDiagonalSpike (t z : ℝ) : ℝ :=
  if z = t then 1 else 0

@[simp] theorem conditionalDiagonalSpike_self (t : ℝ) :
    conditionalDiagonalSpike t t = 1 := by
  simp [conditionalDiagonalSpike]

theorem conditionalDiagonalSpike_of_ne {t z : ℝ} (h : z ≠ t) :
    conditionalDiagonalSpike t z = 0 := by
  simp [conditionalDiagonalSpike, h]

/-- Each spike is Borel strongly measurable, hence admissible for the Borel
conditional sigma-algebra used in the representative calculation. -/
theorem stronglyMeasurable_conditionalDiagonalSpike (t : ℝ) :
    StronglyMeasurable (conditionalDiagonalSpike t) := by
  apply Measurable.stronglyMeasurable
  exact Measurable.ite (measurableSet_singleton t) measurable_const measurable_const

/-- Each fixed-time singleton spike is an exact AE representative of the
conditional expectation of the zero function. -/
theorem conditionalDiagonalSpike_ae_eq_condExp_zero (t : ℝ) :
    conditionalDiagonalSpike t =ᵐ[conditionalDiagonalMeasure]
      conditionalDiagonalMeasure[(0 : ℝ → ℝ) | (inferInstance : MeasurableSpace ℝ)] := by
  rw [condExp_zero]
  have hμ : conditionalDiagonalMeasure {t} = 0 := by
    apply le_antisymm _ (by simp)
    calc
      conditionalDiagonalMeasure {t} ≤ volume {t} := Measure.restrict_le_self _
      _ = 0 := Real.volume_singleton
  have hne : ∀ᵐ z ∂conditionalDiagonalMeasure, z ≠ t := by
    refine mem_ae_iff.mpr ?_
    change conditionalDiagonalMeasure {z | z ≠ t}ᶜ = 0
    have hs : {z | z ≠ t}ᶜ = {t} := by ext z; simp
    rw [hs]
    exact hμ
  filter_upwards [hne] with z hz
  exact conditionalDiagonalSpike_of_ne hz

/-- The representative is integrable as well as measurable and AE correct. -/
theorem integrable_conditionalDiagonalSpike (t : ℝ) :
    Integrable (conditionalDiagonalSpike t) conditionalDiagonalMeasure := by
  have h := conditionalDiagonalSpike_ae_eq_condExp_zero t
  exact integrable_condExp.congr h.symm

/-- No single AE event supports simultaneous equality of the entire spike
family with zero: on every path `z`, the time `t=z` has spike value one. -/
theorem not_common_ae_conditionalDiagonalSpike :
    ¬ (∀ᵐ z ∂conditionalDiagonalMeasure, ∀ t : ℝ, conditionalDiagonalSpike t z = 0) := by
  intro h
  have hnull := mem_ae_iff.mp h
  change conditionalDiagonalMeasure {z | ∀ t : ℝ, conditionalDiagonalSpike t z = 0}ᶜ = 0 at hnull
  have hset : {z | ∀ t : ℝ, conditionalDiagonalSpike t z = 0}ᶜ = (Set.univ : Set ℝ) := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro hall
    have hz := hall z
    rw [conditionalDiagonalSpike_self] at hz
    norm_num at hz
  have huniv : conditionalDiagonalMeasure Set.univ = 1 := by
    simp [conditionalDiagonalMeasure, Measure.restrict_apply, Real.volume_Icc]
  rw [hset, huniv] at hnull
  norm_num at hnull

/-- The spike at the non-dyadic path/time `1/3` is one at the point and zero at
every strictly later time. Consequently it is not right-continuous there. -/
theorem not_continuousWithinAt_conditionalDiagonalSpike_oneThird :
    ¬ ContinuousWithinAt (fun t : ℝ => conditionalDiagonalSpike t (1/3))
      (Set.Ici (1/3)) (1/3) := by
  intro h
  have hright : Tendsto (fun t : ℝ => conditionalDiagonalSpike t (1/3))
      (𝓝[>] (1/3)) (𝓝 1) := by
    have hh := h.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    rwa [conditionalDiagonalSpike_self] at hh
  have heq : (fun t : ℝ => conditionalDiagonalSpike t (1/3)) =ᶠ[𝓝[>] (1/3)]
      (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact conditionalDiagonalSpike_of_ne (ne_of_lt ht)
  have hzero : Tendsto (fun t : ℝ => conditionalDiagonalSpike t (1/3))
      (𝓝[>] (1/3)) (𝓝 0) := (tendsto_congr' heq).2 tendsto_const_nhds
  have heq10 := tendsto_nhds_unique hright hzero
  norm_num at heq10

/-- The three components of an exact fixed-time conditional-expectation
representative, retained together for clarity. -/
theorem conditionalDiagonalSpike_representative (t : ℝ) :
    StronglyMeasurable (conditionalDiagonalSpike t) ∧
      Integrable (conditionalDiagonalSpike t) conditionalDiagonalMeasure ∧
      conditionalDiagonalSpike t =ᵐ[conditionalDiagonalMeasure]
        conditionalDiagonalMeasure[(0 : ℝ → ℝ) | (inferInstance : MeasurableSpace ℝ)] :=
  ⟨stronglyMeasurable_conditionalDiagonalSpike t,
    integrable_conditionalDiagonalSpike t,
    conditionalDiagonalSpike_ae_eq_condExp_zero t⟩

/-- Actual diagonal raw-exit application at a non-dyadic fibre value.  The first
conjunct evaluates the capped physical raw exit on the constant-gap `1/3`
clock. The second samples the original full fitted square using the new
common-event representative criterion; neither `hPcont` nor countability of
the raw-exit range is assumed. -/
theorem nonDyadic_commonVersion_rawExit_client
    {i : Axis} {start : Lattice} (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hApred : IsStronglyPredictable (correctedNaturalFiltration i
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw
      exitVisibilityDiagonalEnvironment start]
      fixedTimePhysicalBracketOccupation i exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start u)
    (hAcont : ∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t)
    (v : ProjectedResidueRightVersion i exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start) (C : ℕ → Choice) :
    min (rawFirstExitRealTime (1 / 2) start
      ((fun _ : ℕ => ((1 / 3 : ℝ≥0) : ℝ)), C)) ((1 : ℝ≥0) : WithTop ℝ≥0) =
        ((1 / 3 : ℝ≥0) : WithTop ℝ≥0) ∧
    stoppedValue (fittedCompensatedSquareProcess i exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start A) (diagonalRawExitCap start 1) =ᵐ[
        independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
      (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[
        fittedCompensatedSquareProcess i exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start A 1 |
            (isStoppingTime_diagonalRawExitCap start 1).measurableSpace] := by
  refine ⟨nonDyadic_rawExitCap_client start C, ?_⟩
  exact stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_arbitrary_of_commonVersion
    i exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start A
    hApred hAversion hAcont v (isStoppingTime_diagonalRawExitCap start 1)
    (diagonalRawExitCap_le start 1)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalProjectedResidueVersionClient
