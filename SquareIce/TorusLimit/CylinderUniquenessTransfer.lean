import SquareIce.TorusLimit.CylinderWeakConvergence
import SquareIce.TorusLimit.BalancedWeakLimit

/-!
# Finite-cylinder convergence for square-torus laws

We apply weak convergence from finite arrow cylinders to the unrestricted,
balanced and both-zero-winding square-torus laws. Using the unrestricted
limit, we transfer finite-volume bounds on the second moment of height
differences to the plane.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Application to the genuine uniform square-torus sequence already defined
in `TorusWeakLimit`. -/
theorem torus_tendsto_of_finiteArrowCylinder_tendsto
    (π : ProbabilityMeasure Environment)
    (h : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun n => (torusProbability n : Measure Environment).real C) atTop
        (𝓝 ((π : Measure Environment).real C))) :
    Tendsto torusProbability atTop (𝓝 π) :=
  tendsto_of_finiteArrowCylinder_tendsto torusProbability π h

/-- Application to the genuine DKKLM-balanced positive-even torus sequence. -/
theorem balanced_tendsto_of_finiteArrowCylinder_tendsto
    (π : ProbabilityMeasure Environment)
    (h : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun n => (balancedProbability n : Measure Environment).real C) atTop
        (𝓝 ((π : Measure Environment).real C))) :
    Tendsto balancedProbability atTop (𝓝 π) :=
  tendsto_of_finiteArrowCylinder_tendsto balancedProbability π h

/-- Application to the genuine both-zero-winding positive-even torus sequence. -/
theorem zeroWinding_tendsto_of_finiteArrowCylinder_tendsto
    (π : ProbabilityMeasure Environment)
    (h : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun n => (zeroWindingProbability n : Measure Environment).real C) atTop
        (𝓝 ((π : Measure Environment).real C))) :
    Tendsto zeroWindingProbability atTop (𝓝 π) :=
  tendsto_of_finiteArrowCylinder_tendsto zeroWindingProbability π h

/-- Conditional full-plane logarithmic height variance.  The first premise is
exactly the fixed-cylinder content needed from DKKLM; the second is the actual
uniform-torus DCHLRR input.  Neither balanced-sector bounds nor a changing-
volume conditioning limit is smuggled into the statement. -/
theorem log_height_variance_of_finiteArrowCylinder_tendsto
    (π : ProbabilityMeasure Environment)
    (h : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun n => (torusProbability n : Measure Environment).real C) atTop
        (𝓝 ((π : Measure Environment).real C)))
    (C : ℝ)
    (hbounds : ∀ x y : Lattice, ∀ᶠ n in atTop,
      C⁻¹ * logL1Distance x y ≤ torusHeightSecondMoment n x y ∧
        torusHeightSecondMoment n x y ≤ C * logL1Distance x y) :
    ∀ x y : Lattice,
      C⁻¹ * logL1Distance x y ≤ heightSecondMoment (π : Measure Environment) x y ∧
        heightSecondMoment (π : Measure Environment) x y ≤ C * logL1Distance x y := by
  have hlim : Tendsto (torusProbability ∘ id) atTop (𝓝 π) := by
    simpa only [Function.comp_id] using
      torus_tendsto_of_finiteArrowCylinder_tendsto π h
  exact log_height_variance_of_cluster strictMono_id hlim C hbounds

end
end SquareIce.TorusLimit
