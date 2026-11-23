import SquareIce.TorusLimit.ZeroWindingCylinderDLRControl
import SquareIce.TorusLimit.CylinderUniquenessTransfer

/-!
# Local-limit control of the actual zero-winding exterior kernels

The finite exterior-height kernel is pushed forward by the original periodic
lift. Fixed-arrow-cylinder convergence of these pushed-forward laws implies
convergence of every bounded continuous fibre expectation. This isolates the
analytic input for a limiting fixed-cylinder DLR argument without asserting
that the input holds, constructing an infinite-volume kernel, or claiming DLR.

For the unrestricted domain `D = Set.univ`, the fibre law is exactly the full uniform
zero-winding law. Reversal symmetry then computes the conditional mean of
every fixed normalized-height difference and supplies a literal common
bounded continuous representative, namely zero.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- With no excluded domain, the exterior relation imposes no condition. -/
lemma sameZeroWindingExterior_univ {n : ℕ} [NeZero n]
    (ω η : ZeroWindingEnvironment n) :
    SameZeroWindingExterior (Set.univ : Set Lattice) ω η := by
  intro x hx
  simp at hx

/-- The unrestricted exterior fibre is equivalent to the whole finite state
space, so its normalization is the full zero-winding cardinality. -/
lemma zeroWindingExteriorFiber_univ_card {n : ℕ} [NeZero n]
    (ω : ZeroWindingEnvironment n) :
    Fintype.card (ZeroWindingExteriorFiber (Set.univ : Set Lattice) ω) =
      Fintype.card (ZeroWindingEnvironment n) := by
  apply Fintype.card_congr
  exact
    { toFun := Subtype.val
      invFun := fun η => ⟨η, sameZeroWindingExterior_univ ω η⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- At `D = Set.univ` the actual exterior conditional law is the original uniform
zero-winding law, independently of the revealed environment. -/
theorem zeroWindingExteriorConditionalLaw_univ {n : ℕ} [NeZero n]
    (ω : ZeroWindingEnvironment n) [Nonempty (ZeroWindingEnvironment n)] :
    zeroWindingExteriorConditionalLaw n (Set.univ : Set Lattice) ω =
      PMF.uniformOfFintype (ZeroWindingEnvironment n) := by
  classical
  apply PMF.ext
  intro η
  rw [zeroWindingExteriorConditionalLaw_apply,
    if_pos (sameZeroWindingExterior_univ η ω),
    zeroWindingExteriorFiber_univ_card, PMF.uniformOfFintype_apply]

/-- The actual exterior-height fibre law, pushed forward to the common
full-plane environment space by the original periodic lift. -/
noncomputable def zeroWindingExteriorConditionalEnvironmentMeasure
    (n : ℕ) [NeZero n] (D : Set Lattice) (ω : ZeroWindingEnvironment n) :
    Measure Environment :=
  Measure.map (fun η : ZeroWindingEnvironment n => periodicLift η.1)
    (zeroWindingExteriorConditionalLaw n D ω).toMeasure

instance zeroWindingExteriorConditionalEnvironmentMeasure_isProbability
    (n : ℕ) [NeZero n] (D : Set Lattice) (ω : ZeroWindingEnvironment n) :
    IsProbabilityMeasure (zeroWindingExteriorConditionalEnvironmentMeasure n D ω) :=
  Measure.isProbabilityMeasure_map (measurable_zeroWindingLift n).aemeasurable

/-- Probability-measure packaging of a lifted exterior-fibre law. -/
noncomputable def zeroWindingExteriorConditionalEnvironmentProbability
    (n : ℕ) [NeZero n] (D : Set Lattice) (ω : ZeroWindingEnvironment n) :
    ProbabilityMeasure Environment :=
  ⟨zeroWindingExteriorConditionalEnvironmentMeasure n D ω, inferInstance⟩

@[simp] lemma zeroWindingExteriorConditionalEnvironmentProbability_toMeasure
    (n : ℕ) [NeZero n] (D : Set Lattice) (ω : ZeroWindingEnvironment n) :
    (zeroWindingExteriorConditionalEnvironmentProbability n D ω : Measure Environment) =
      zeroWindingExteriorConditionalEnvironmentMeasure n D ω := rfl

/-- The lifted-kernel integral is literally the original normalized
exterior-height fibre expectation. -/
lemma integral_zeroWindingExteriorConditionalEnvironmentMeasure
    (n : ℕ) [NeZero n] (D : Set Lattice) (ω : ZeroWindingEnvironment n)
    (f : Environment → ℝ) (hf : Measurable f) :
    ∫ x, f x ∂zeroWindingExteriorConditionalEnvironmentMeasure n D ω =
      zeroWindingExteriorExpectation n D
        (fun η => f (periodicLift η.1)) ω := by
  unfold zeroWindingExteriorConditionalEnvironmentMeasure
    zeroWindingExteriorExpectation relationFiberExpectation
  exact integral_map (measurable_zeroWindingLift n).aemeasurable
    hf.aestronglyMeasurable

/-- In the unrestricted domain the lifted fibre law is exactly the original
zero-winding finite-volume law. -/
theorem zeroWindingExteriorConditionalEnvironmentMeasure_univ
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (ω : ZeroWindingEnvironment n) :
    zeroWindingExteriorConditionalEnvironmentMeasure n (Set.univ : Set Lattice) ω =
      zeroWindingFiniteVolumeMeasure n := by
  unfold zeroWindingExteriorConditionalEnvironmentMeasure
    zeroWindingFiniteVolumeMeasure zeroWindingMeasure
  rw [zeroWindingExteriorConditionalLaw_univ]

/-- Fixed-cylinder convergence of the actual lifted exterior kernels implies
weak convergence on the common compact environment space. -/
theorem tendsto_zeroWindingExteriorConditionalEnvironmentProbability
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (D : Set Lattice)
    (ω : ∀ k, ZeroWindingEnvironment (2 * (φ k + 1)))
    (h : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k =>
        ((zeroWindingExteriorConditionalEnvironmentProbability
          (2 * (φ k + 1)) D (ω k) : ProbabilityMeasure Environment) :
            Measure Environment).real C) atTop
        (𝓝 ((π : Measure Environment).real C))) :
    Tendsto (fun k => zeroWindingExteriorConditionalEnvironmentProbability
      (2 * (φ k + 1)) D (ω k)) atTop (𝓝 π) := by
  exact tendsto_of_finiteArrowCylinder_tendsto _ π h

/-- **Fixed-cylinder local-limit bridge for the original fibre expectations.**
The premise concerns only the actual lifted exterior-kernel probabilities on
fixed finite arrow cylinders. No common representative and no infinite-volume
DLR equation is assumed. -/
theorem tendsto_zeroWindingExteriorExpectation_of_finiteArrowCylinder_tendsto
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (D : Set Lattice)
    (ω : ∀ k, ZeroWindingEnvironment (2 * (φ k + 1)))
    (h : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k =>
        ((zeroWindingExteriorConditionalEnvironmentProbability
          (2 * (φ k + 1)) D (ω k) : ProbabilityMeasure Environment) :
            Measure Environment).real C) atTop
        (𝓝 ((π : Measure Environment).real C)))
    (f : Environment →ᵇ ℝ) :
    Tendsto (fun k => zeroWindingExteriorExpectation (2 * (φ k + 1)) D
      (fun η => f (periodicLift η.1)) (ω k)) atTop
      (𝓝 (∫ x, f x ∂(π : Measure Environment))) := by
  have hweak := tendsto_zeroWindingExteriorConditionalEnvironmentProbability D ω h
  have hi := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) f
  simpa only [zeroWindingExteriorConditionalEnvironmentProbability_toMeasure,
    integral_zeroWindingExteriorConditionalEnvironmentMeasure _ _ _ _
      f.continuous.measurable] using hi

/-- A fixed height difference as a bounded continuous observable on the
compact full-plane environment space. -/
noncomputable def zeroWindingHeightDifferenceObservable (x y : Lattice) :
    Environment →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    { toFun := heightDifferenceFunction x y
      continuous_toFun := continuous_heightDifferenceFunction x y }

@[simp] lemma zeroWindingHeightDifferenceObservable_apply
    (x y : Lattice) (ω : Environment) :
    zeroWindingHeightDifferenceObservable x y ω = heightDifferenceFunction x y ω := rfl

/-- **An exact nontrivial conditional observable.** With no frozen exterior,
reversal symmetry makes the normalized-height-difference fibre mean zero. -/
theorem zeroWindingExteriorExpectation_univ_heightDifference
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (x y : Lattice) (ω : ZeroWindingEnvironment n) :
    zeroWindingExteriorExpectation n (Set.univ : Set Lattice)
      (fun η => heightDifferenceFunction x y (periodicLift η.1)) ω = 0 := by
  rw [← integral_zeroWindingExteriorConditionalEnvironmentMeasure n (Set.univ : Set Lattice) ω _
    (continuous_heightDifferenceFunction x y).measurable,
    zeroWindingExteriorConditionalEnvironmentMeasure_univ]
  exact integral_heightDifference_eq_zero
    ⟨InfiniteVolume.measurable_reverse, zeroWindingFiniteVolumeMeasure_reverse n⟩ x y

/-- A single bounded continuous function, independent of torus size, represents
the unrestricted fibre expectation of a fixed height difference on every
positive even torus. This is the special `D = Set.univ` case, not a general DLR or
common-representative theorem. -/
theorem exists_commonRepresentative_univ_heightDifference (x y : Lattice) :
    ∃ F : Environment →ᵇ ℝ, ∀ (k : ℕ)
      (ω : ZeroWindingEnvironment (2 * (k + 1))),
      F (periodicLift ω.1) =
        zeroWindingExteriorExpectation (2 * (k + 1)) (Set.univ : Set Lattice)
          (fun η => zeroWindingHeightDifferenceObservable x y (periodicLift η.1)) ω := by
  refine ⟨0, fun k ω => ?_⟩
  simp only [zeroWindingHeightDifferenceObservable_apply]
  exact (zeroWindingExteriorExpectation_univ_heightDifference
    (2 * (k + 1)) x y ω).symm

end
end SquareIce.TorusLimit
