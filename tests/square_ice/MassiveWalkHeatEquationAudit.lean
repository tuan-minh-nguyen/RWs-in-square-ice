import SquareIce.Analysis.MassiveWalkHeatEquation

open scoped BigOperators Topology Real ENNReal
open Filter MeasureTheory Set
open SquareIce.MassiveHeat

/-- Independent statement-fidelity audit of the series summability result. -/
example (n : ℕ) (y : ℝ) :
    Summable (fun k => besselSeriesYDerivTerm n k y) :=
  summable_besselSeriesYDerivTerm n y

/-- Independent statement-fidelity audit of the two ordinary recurrences. -/
example (x : ℝ) : HasDerivAt (modifiedBesselI 0) (modifiedBesselI 1 x) x :=
  hasDerivAt_modifiedBesselI_zero x
example (n : ℕ) (x : ℝ) :
    HasDerivAt (modifiedBesselI (n + 1))
      ((modifiedBesselI n x + modifiedBesselI (n + 2) x) / 2) x :=
  hasDerivAt_modifiedBesselI_succ n x

/-- Independent statement-fidelity audit of the actual Skellam heat equation. -/
example (s : ℝ) (k : ℤ) :
    HasDerivAt (fun t => classicalWalkKernel t k)
      (classicalWalkKernel s (k - 1) - 2 * classicalWalkKernel s k +
        classicalWalkKernel s (k + 1)) s :=
  hasDerivAt_classicalWalkKernel s k

/-- Independent statement-fidelity audit of the actual massive resolvent. -/
example {μ : ℝ} (hμ : 0 < μ) (z : ℤ × ℤ) :
    μ * massiveWalkKernel μ z = walkLaplacian (massiveWalkKernel μ) z +
      (if z = (0, 0) then 1 else 0) :=
  massiveWalkKernel_resolventEquation hμ z

#print axioms summable_besselSeriesYDerivTerm
#print axioms hasDerivAt_besselSeriesY_tsum
#print axioms hasDerivAt_modifiedBesselI_zero
#print axioms hasDerivAt_modifiedBesselI_succ
#print axioms hasDerivAt_classicalWalkKernel
#print axioms deriv_classicalWalkKernel
#print axioms hasDerivAt_productKernel_classicalWalkKernel
#print axioms integral_damped_productKernel_deriv
#print axioms massiveWalkKernel_resolventEquation
