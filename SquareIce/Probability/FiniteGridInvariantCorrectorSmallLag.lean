import SquareIce.Probability.FiniteGridSmallLagClockCorrector
import SquareIce.Analysis.RowBandPhysicalResponse
import SquareIce.Analysis.TwoTorusPhysicalSourceObstruction

/-!
# A nonconstant invariant-corrector finite-grid small-lag case

The Wave 70 finite-grid estimate retains the exact stopped corrector
oscillation.  This module identifies a bounded but genuinely nonconstant
special case in which that oscillation vanishes for a structural reason:
`F` is invariant under every spatial translation, hence is constant along
every environment-seen trajectory, although it need not be constant on the
full environment space.

The indicator of a fixed translation-period class is such an observable.  We
prove measurability, boundedness and translation invariance, and exhibit its
nonconstancy on the vertical-period-one class using the native all-forward
and four-row-band environments.  The resulting small-lag theorem applies to
this literal nonconstant bounded observable.  It remains a fixed-grid,
fixed-target result with the explicit cardinality budget; it is not a general
corrector limit, an Aldous/tightness assertion, or a QIP statement.
-/

open Filter Function MeasurableSpace MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open ProbabilityTheory

local instance : DecidableEq Environment := Classical.decEq _

/-- A spatially invariant observable has the same value at every stage of the
environment-seen trajectory.  The initial translation is retained. -/
private lemma toFun_environmentSeen_of_translate_invariant
    (F : BoundedObservable)
    (hF : ∀ z η, F.toFun (translate z η) = F.toFun η)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    F.toFun (environmentSeen ω start C n) = F.toFun (translate start ω) := by
  unfold environmentSeen
  rw [walkState_eq_start_add_displacement, add_comm start, ← translate_translate]
  exact hF _ _

/-- The literal realized corrector value is path-independent for a spatially
invariant bounded observable.  No constancy on distinct translation orbits is
assumed. -/
theorem realizedCorrectorValue_of_translate_invariant
    (F : BoundedObservable)
    (hF : ∀ z η, F.toFun (translate z η) = F.toFun η)
    (ω : Environment) (start : Lattice) (s : ℝ≥0) (z : QuenchedSpace) :
    realizedCorrectorValue F ω start s z = F.toFun (translate start ω) := by
  exact toFun_environmentSeen_of_translate_invariant F hF ω start z.2
    (realizedCount z.1 s)

/-- The exact Wave 70 stopped corrector increment vanishes under spatial
invariance, rather than under global constancy of `F.toFun`. -/
theorem correctedFiniteGridCorrectorIncrement_eq_zero_of_translate_invariant
    (i : Axis) (F : BoundedObservable)
    (hF : ∀ z η, F.toFun (translate z η) = F.toFun η)
    (ω : Environment) (start : Lattice) (A : Set ℂ) (S : ℝ≥0)
    (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    correctedFiniteGridCorrectorIncrement i F ω start A S grid δ = 0 := by
  funext z
  unfold correctedFiniteGridCorrectorIncrement stoppedValue
  rw [realizedCorrectorValue_of_translate_invariant F hF,
    realizedCorrectorValue_of_translate_invariant F hF]
  simp

/-- A nonconstant-corrector special case of the finite-grid stopped second
moment bound.  The corrector residual is discharged by a structural
invariance proof; the explicit clock and finite-grid cardinality terms remain
unchanged. -/
theorem integral_normSq_correctedFiniteGridStoppedIncrement_le_of_translate_invariant
    (i : Axis) (F : BoundedObservable)
    (hF : ∀ z η, F.toFun (translate z η) = F.toFun η)
    (ω : Environment) (start : Lattice) (A : Set ℂ) (hA : MeasurableSet A)
    (S : ℝ≥0) (grid : Finset ℝ≥0) (δ : ℝ≥0) :
    (∫ z, Complex.normSq (correctedFiniteGridStoppedIncrement
      i F ω start A S grid δ z) ∂independentQuenchedLaw ω start) ≤
    3 * (((insert S grid).card : ℝ) * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
      (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2) := by
  have hzero := correctedFiniteGridCorrectorIncrement_eq_zero_of_translate_invariant
    i F hF ω start A S grid δ
  have h := integral_normSq_correctedFiniteGridStoppedIncrement_le
    i F ω start A hA S grid δ
  rw [hzero] at h
  simpa using h

/-- The actual stopped corrected second moment tends to zero for every fixed
finite grid and target when the bounded observable is spatially invariant.
This does not assert uniformity in the grid or target. -/
theorem tendsto_integral_normSq_correctedFiniteGridStoppedIncrement_of_translate_invariant
    (i : Axis) (F : BoundedObservable)
    (hF : ∀ z η, F.toFun (translate z η) = F.toFun η)
    (ω : Environment) (start : Lattice) (A : Set ℂ) (hA : MeasurableSet A)
    (S : ℝ≥0) (grid : Finset ℝ≥0) :
    Tendsto (fun δ : ℝ≥0 => ∫ z, Complex.normSq (correctedFiniteGridStoppedIncrement
      i F ω start A S grid δ z) ∂independentQuenchedLaw ω start)
      (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero
    (fun δ => integral_nonneg (fun z => Complex.normSq_nonneg _))
    (fun δ => integral_normSq_correctedFiniteGridStoppedIncrement_le_of_translate_invariant
      i F hF ω start A hA S grid δ)
  have h := (by fun_prop : Continuous (fun δ : ℝ≥0 =>
    3 * (((insert S grid).card : ℝ) * ((2 * (δ : ℝ)) ^ 2 + 2 * (δ : ℝ)) +
      (1 + 8 * F.bound) ^ 2 * (δ : ℝ) ^ 2))).tendsto 0
  have hw := h.mono_left (show 𝓝[>] (0 : ℝ≥0) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simpa using hw

/-- The bounded observable charging exactly the environments with period `p`. -/
noncomputable def periodClassObservable (p : Lattice) : BoundedObservable where
  toFun ω := if translate p ω = ω then 1 else 0
  measurable := Measurable.ite
    (measurableSet_eq_fun (measurable_translate p) measurable_id)
    measurable_const measurable_const
  bound := 1
  norm_le ω := by
    split_ifs <;> simp

/-- Membership in a fixed period class is invariant under every spatial
translation.  Thus the genuinely global period-class observable is constant
along every walk trajectory without being constant on environment space. -/
theorem periodClassObservable_translate_invariant (p z : Lattice) (ω : Environment) :
    (periodClassObservable p).toFun (translate z ω) =
      (periodClassObservable p).toFun ω := by
  have hcomm : translate p (translate z ω) = translate z (translate p ω) := by
    rw [translate_translate, translate_translate, add_comm]
  change (if translate p (translate z ω) = translate z ω then (1 : ℂ) else 0) =
    if translate p ω = ω then 1 else 0
  rw [hcomm]
  by_cases h : translate p ω = ω
  · rw [h, if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg]
    intro heq
    exact h ((translateEquiv z).injective heq)

open SquareIce.Environment.Torus
open SquareIce.TorusLimit

private lemma periodClassObservable_vertical_allForward :
    (periodClassObservable (0, 1)).toFun
      (periodicLift Analysis.TwoTorusPhysicalSourceObstruction.allForwardEnvironment) = 1 := by
  change (if translate (0, 1)
      (periodicLift Analysis.TwoTorusPhysicalSourceObstruction.allForwardEnvironment) =
      periodicLift Analysis.TwoTorusPhysicalSourceObstruction.allForwardEnvironment
    then (1 : ℂ) else 0) = 1
  rw [if_pos]
  apply Environment.ext <;> funext x <;>
    simp [Analysis.TwoTorusPhysicalSourceObstruction.allForwardEnvironment,
      periodicLift, arrowIntValue, translate]

private lemma periodClassObservable_vertical_rowBand :
    (periodClassObservable (0, 1)).toFun
      (Analysis.RowBandPhysicalResponse.rowSampleEnv 0) = 0 := by
  change (if translate (0, 1) (Analysis.RowBandPhysicalResponse.rowSampleEnv 0) =
      Analysis.RowBandPhysicalResponse.rowSampleEnv 0 then (1 : ℂ) else 0) = 0
  rw [if_neg]
  intro h
  have ha := congrArg (fun η : Environment => arrow 0 η (0, 1)) h
  simp only [arrow_translate] at ha
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  norm_num [Analysis.RowBandPhysicalResponse.rowValue, vertexMod, h20, h21] at ha

/-- The vertical-period-class observable is proved nonconstant on two actual
square-ice environments: all-forward lies in the class and the four-row band
does not. -/
theorem periodClassObservable_vertical_nonconstant :
    ∃ η ξ : Environment,
      (periodClassObservable (0, 1)).toFun η ≠
        (periodClassObservable (0, 1)).toFun ξ := by
  refine ⟨periodicLift Analysis.TwoTorusPhysicalSourceObstruction.allForwardEnvironment,
    Analysis.RowBandPhysicalResponse.rowSampleEnv 0, ?_⟩
  rw [periodClassObservable_vertical_allForward, periodClassObservable_vertical_rowBand]
  exact one_ne_zero

/-- The nonconstant vertical-period-class observable is an explicit instance
of the invariant-corrector small-lag theorem. -/
theorem tendsto_integral_normSq_correctedFiniteGridStoppedIncrement_verticalPeriodClass
    (i : Axis) (ω : Environment) (start : Lattice)
    (A : Set ℂ) (hA : MeasurableSet A) (S : ℝ≥0) (grid : Finset ℝ≥0) :
    Tendsto (fun δ : ℝ≥0 => ∫ z, Complex.normSq (correctedFiniteGridStoppedIncrement
      i (periodClassObservable (0, 1)) ω start A S grid δ z)
      ∂independentQuenchedLaw ω start) (𝓝[>] 0) (𝓝 0) := by
  exact tendsto_integral_normSq_correctedFiniteGridStoppedIncrement_of_translate_invariant
    i (periodClassObservable (0, 1))
    (periodClassObservable_translate_invariant (0, 1)) ω start A hA S grid

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
