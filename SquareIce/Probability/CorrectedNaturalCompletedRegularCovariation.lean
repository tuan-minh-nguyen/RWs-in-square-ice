/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalNullCompletedCovariation

/-!
# Regular projected covariation on the completed corrected-natural pasts

A fixed-time identification of projected occupation with literal occupation
transfers adaptedness to the literal occupation on the null-completed joint
past. The literal symmetric real covariation consequently supplies one common
continuous, locally finite-variation and strongly predictable path. It is a
fixed-time version of the projected covariation, and the actual normalized
product compensated by it remains a martingale.

The identification is not asserted unconditionally. Under the original
one-axis prefix reconstruction it is proved without the old, impossible
null-visibility premise. No all-time equality of the separately chosen
conditional-expectation representatives, literal-occupation adaptedness on the
uncompleted pasts, bracket limit or QIP conclusion is claimed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalCompletedRegularCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationRegularity
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalRealCovariation
open SquareIce.FullPlaneWalk.CorrectedNaturalNullCompletedCovariation

set_option autoImplicit false

/-- On the completed joint past, a fixed-time AE identification with the old
projected occupation makes the literal mixed occupation strongly adapted. -/
theorem stronglyAdapted_fixedTimeHermitianOccupation_completed_of_projection
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hproj : ∀ t : ℝ≥0,
      jointNaturalHermitianOccupationProjection i j F ω start t =ᵐ[
        completedIndependentQuenchedLaw ω start]
        fixedTimeHermitianOccupation i j F ω start t) :
    StronglyAdapted (completedJointCorrectedNaturalFiltration F ω start)
      (fixedTimeHermitianOccupation i j F ω start) := by
  intro t
  apply stronglyMeasurable_of_ae_eq_of_null_sets_complex
    (μ := independentQuenchedLaw ω start)
    (m := completedJointCorrectedNaturalFiltration F ω start t)
  · intro A hA
    exact measurableSet_null_completedJointCorrectedNatural F ω start t A hA
  · exact (stronglyAdapted_jointNaturalHermitianOccupationProjection
      i j F ω start t).mono (le_completedFiltration
        (jointCorrectedNaturalFiltration F ω start)
        (independentQuenchedLaw ω start) t)
  · have h := hproj t
    change jointNaturalHermitianOccupationProjection i j F ω start t =ᵐ[
      independentQuenchedLaw ω start] fixedTimeHermitianOccupation i j F ω start t at h
    exact h.symm

/-- The literal normalized real covariation is a fixed-time version of the
projected normalized real covariation whenever both ordered Hermitian entries
have the stated fixed-time identification. -/
theorem normalizedRealCovariation_ae_eq_normalizedProjectedRealCovariation_completed
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hproj : ∀ (k l : Axis) (t : ℝ≥0),
      jointNaturalHermitianOccupationProjection k l F ω start t =ᵐ[
        completedIndependentQuenchedLaw ω start]
        fixedTimeHermitianOccupation k l F ω start t)
    (t : ℝ≥0) :
    normalizedRealCovariation a i j F ω start t =ᵐ[
      completedIndependentQuenchedLaw ω start]
      normalizedProjectedRealCovariation a i j F ω start t := by
  filter_upwards [hproj i j t, hproj j i t] with z hij hji
  simp only [normalizedRealCovariation, normalizedProjectedRealCovariation, smul_eq_mul]
  rw [hij, hji]

/-- One-axis prefix reconstruction identifies every fixed-time projected mixed
occupation with the literal occupation on the completed joint past. Unlike
the old reconstruction interface, no uncompleted null-visibility premise is
needed: completion makes exactly the required exceptional sets visible. -/
theorem jointNaturalHermitianOccupationProjection_eq_fixedTime_completed_of_reconstruction
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction r F ω start s)
    (i j : Axis) (t : ℝ≥0) :
    jointNaturalHermitianOccupationProjection i j F ω start t =ᵐ[
      completedIndependentQuenchedLaw ω start]
      fixedTimeHermitianOccupation i j F ω start t := by
  let P := independentQuenchedLaw ω start
  let N := completedJointCorrectedNaturalFiltration F ω start
  have hO : StronglyMeasurable[N t]
      (fixedTimeHermitianOccupation i j F ω start t) := by
    apply stronglyMeasurable_of_ae_eq_of_null_sets_complex
      (μ := P) (m := N t)
    · intro A hA
      exact measurableSet_null_completedJointCorrectedNatural F ω start t A hA
    · exact (stronglyMeasurable_correctedNaturalHermitianOccupationVersion
        (R t) i j).mono ((correctedPastSigma_le_jointCorrectedPastSigma
          r F ω start t).trans (le_completedFiltration
            (jointCorrectedNaturalFiltration F ω start) P t))
    · have h := (correctedNaturalHermitianOccupationVersion_ae_eq_occupation
        (R t) i j).symm
      change fixedTimeHermitianOccupation i j F ω start t =ᵐ[P]
        correctedNaturalHermitianOccupationVersion (R t) i j at h
      exact h
  have hself : P.completion[fixedTimeHermitianOccupation i j F ω start t | N t] =ᵐ[
      completedIndependentQuenchedLaw ω start]
      fixedTimeHermitianOccupation i j F ω start t := by
    exact ae_of_all _ fun z => congrFun (condExp_of_stronglyMeasurable
      (N.le t) hO (integrable_completedMeasure P _
        (integrable_fixedTimeHermitianOccupation i j F ω start t))) z
  exact (condExp_occupation_completedJoint_eq_original
    i j F ω start t).symm.trans hself

/-- Under fixed-time projection identifications, the same literal normalized
real covariation gives a common regular predictable path for every ordered
pair. Its regularity holds on every fibre; only its version clause is AE. -/
theorem normalizedRealCovariation_regularCompleted_package_of_projection
    (a : ℝ) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hproj : ∀ (i j : Axis) (t : ℝ≥0),
      jointNaturalHermitianOccupationProjection i j F ω start t =ᵐ[
        completedIndependentQuenchedLaw ω start]
        fixedTimeHermitianOccupation i j F ω start t) :
    ∀ i j : Axis,
      (∀ t : ℝ≥0, Integrable (normalizedRealCovariation a i j F ω start t)
        (completedIndependentQuenchedLaw ω start)) ∧
      IsStronglyPredictable (completedJointCorrectedNaturalFiltration F ω start)
        (normalizedRealCovariation a i j F ω start) ∧
      (∀ z : QuenchedSpace, LocallyBoundedVariationOn
        (fun t : ℝ≥0 => normalizedRealCovariation a i j F ω start t z) Set.univ) ∧
      (∀ z : QuenchedSpace, Continuous
        (fun t : ℝ≥0 => normalizedRealCovariation a i j F ω start t z)) ∧
      (∀ z : QuenchedSpace, normalizedRealCovariation a i j F ω start 0 z = 0) ∧
      ∀ t : ℝ≥0, normalizedRealCovariation a i j F ω start t =ᵐ[
        completedIndependentQuenchedLaw ω start]
        normalizedProjectedRealCovariation a i j F ω start t := by
  intro i j
  have hpred (k l : Axis) : IsStronglyPredictable
      (completedJointCorrectedNaturalFiltration F ω start)
      (fixedTimeHermitianOccupation k l F ω start) := by
    apply isStronglyPredictable_of_stronglyAdapted_of_isLeftContinuous
      (stronglyAdapted_fixedTimeHermitianOccupation_completed_of_projection
        k l F ω start (hproj k l))
    intro z t
    exact (continuous_fixedTimeHermitianOccupation
      k l F ω start z).continuousWithinAt
  refine ⟨fun t => integrable_completedMeasure (independentQuenchedLaw ω start) _
      (integrable_normalizedRealCovariation a i j F ω start t), ?_,
    locallyBoundedVariationOn_normalizedRealCovariation a i j F ω start,
    continuous_normalizedRealCovariation a i j F ω start,
    normalizedRealCovariation_zero a i j F ω start,
    normalizedRealCovariation_ae_eq_normalizedProjectedRealCovariation_completed
      a i j F ω start hproj⟩
  have hij := (normalizedRealPartMap a).continuous.comp_stronglyMeasurable (hpred i j)
  have hji := (normalizedRealPartMap a).continuous.comp_stronglyMeasurable (hpred j i)
  exact (hij.add hji).const_smul (1 / 2 : ℝ)

/-- The literal continuous local-BV covariation from the preceding package
compensates the actual normalized real product on the completed joint past. -/
theorem martingale_normalizedRealCovariation_completed_of_projection
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (a : ℝ)
    (hreal : ∀ (t : ℝ≥0) (z : QuenchedSpace) (k : Axis),
      (realizedCorrectedVectorProcess F ω start t z k).im = 0)
    (hproj : ∀ (i j : Axis) (t : ℝ≥0),
      jointNaturalHermitianOccupationProjection i j F ω start t =ᵐ[
        completedIndependentQuenchedLaw ω start]
        fixedTimeHermitianOccupation i j F ω start t)
    (i j : Axis) :
    Martingale (fun (t : ℝ≥0) z =>
      (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) *
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z j).re) -
      normalizedRealCovariation a i j F ω start t z)
      (completedJointCorrectedNaturalFiltration F ω start)
      (completedIndependentQuenchedLaw ω start) := by
  have hmart := martingale_normalizedProjectedRealCovariation_completed
    F ω start a i j hreal
  have hpred : IsStronglyPredictable
      (completedJointCorrectedNaturalFiltration F ω start)
      (normalizedRealCovariation a i j F ω start) :=
    (normalizedRealCovariation_regularCompleted_package_of_projection
      a F ω start hproj i j).2.1
  have hY (k : Axis) (t : ℝ≥0) :
      StronglyMeasurable[completedFiltration (jointCorrectedNaturalFiltration F ω start)
        (independentQuenchedLaw ω start) t]
        (fun z => a⁻¹ * (realizedCorrectedVectorProcess F ω start t z k).re) := by
    have hm := (stronglyAdapted_realizedContinuousCorrectedProcess_joint
      k F ω start t).mono (le_completedFiltration
        (jointCorrectedNaturalFiltration F ω start)
        (independentQuenchedLaw ω start) t)
    simpa only [realizedCorrectedVectorProcess,
      completedJointCorrectedNaturalFiltration] using
      (Complex.continuous_re.comp_stronglyMeasurable hm).const_mul a⁻¹
  have hproduct : StronglyAdapted
      (completedJointCorrectedNaturalFiltration F ω start)
      (fun (t : ℝ≥0) z =>
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) *
          (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z j).re)) := by
    intro t
    exact (hY i t).mul (hY j t)
  refine hmart.congr (hproduct.sub hpred.stronglyAdapted) ?_
  intro t
  filter_upwards [
    normalizedRealCovariation_ae_eq_normalizedProjectedRealCovariation_completed
      a i j F ω start hproj t] with z hz
  rw [hz]

/-- Reconstruction alone gives the complete all-axis regular common
covariation package on the completed joint pasts.  The old null-visibility
hypothesis is absent, while the reality condition on the corrected coordinates
is retained exactly for the martingale conclusion. -/
theorem normalizedRealCovariation_regularCompleted_package_of_reconstruction
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction r F ω start s)
    (a : ℝ)
    (hreal : ∀ (t : ℝ≥0) (z : QuenchedSpace) (k : Axis),
      (realizedCorrectedVectorProcess F ω start t z k).im = 0) :
    ∀ i j : Axis,
      (∀ t : ℝ≥0, Integrable (normalizedRealCovariation a i j F ω start t)
        (completedIndependentQuenchedLaw ω start)) ∧
      IsStronglyPredictable (completedJointCorrectedNaturalFiltration F ω start)
        (normalizedRealCovariation a i j F ω start) ∧
      (∀ z : QuenchedSpace, LocallyBoundedVariationOn
        (fun t : ℝ≥0 => normalizedRealCovariation a i j F ω start t z) Set.univ) ∧
      (∀ z : QuenchedSpace, Continuous
        (fun t : ℝ≥0 => normalizedRealCovariation a i j F ω start t z)) ∧
      (∀ z : QuenchedSpace, normalizedRealCovariation a i j F ω start 0 z = 0) ∧
      (∀ t : ℝ≥0, normalizedRealCovariation a i j F ω start t =ᵐ[
        completedIndependentQuenchedLaw ω start]
        normalizedProjectedRealCovariation a i j F ω start t) ∧
      Martingale (fun (t : ℝ≥0) z =>
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) *
          (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z j).re) -
        normalizedRealCovariation a i j F ω start t z)
        (completedJointCorrectedNaturalFiltration F ω start)
        (completedIndependentQuenchedLaw ω start) := by
  have hproj : ∀ (i j : Axis) (t : ℝ≥0),
      jointNaturalHermitianOccupationProjection i j F ω start t =ᵐ[
        completedIndependentQuenchedLaw ω start]
        fixedTimeHermitianOccupation i j F ω start t := by
    intro i j t
    exact jointNaturalHermitianOccupationProjection_eq_fixedTime_completed_of_reconstruction
      R i j t
  intro i j
  obtain ⟨hint, hpred, hbv, hcont, hzero, hversion⟩ :=
    normalizedRealCovariation_regularCompleted_package_of_projection
      a F ω start hproj i j
  exact ⟨hint, hpred, hbv, hcont, hzero, hversion,
    martingale_normalizedRealCovariation_completed_of_projection
      F ω start a hreal hproj i j⟩

end

end SquareIce.FullPlaneWalk.CorrectedNaturalCompletedRegularCovariation
