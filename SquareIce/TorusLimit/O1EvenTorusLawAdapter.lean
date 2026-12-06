import SquareIce.TorusLimit.CommonLimitConstruction

set_option warningAsError true

/-!
# The raw even-square limit as a diagonal E1 input

Given convergence of the actual positive-even unrestricted square-torus laws
and maximal-entropy colouring uniqueness, the existing common-limit
construction gives convergence of both conditioned diagonal families to that
same law.  Raw even-square convergence also supplies transposition.  The
resulting `BalancedPlaneLimit` therefore retains the intended law, rather than
an unidentified stationary cluster.  Neither raw convergence nor uniqueness
is proved here.
-/

open scoped ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.E1.BalancedPlaneLimit

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimitConstruction

noncomputable section

/-- Construct diagonal E1 from raw even-square convergence and the cited
maximal-entropy uniqueness input.  No rectangular-limit or DCHLRR premise is
needed. -/
noncomputable def of_evenTorusLimit
    (π : ProbabilityMeasure Environment)
    (hπ : Tendsto evenTorusProbability atTop (𝓝 π))
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    BalancedPlaneLimit := by
  apply of_balancedLimit_and_transpose π
    (balanced_zeroWinding_tendsto_of_evenTorus hπ U).1
  apply measurePreserving_transpose_of_torus_cluster
    (φ := fun k : ℕ => 2 * k + 1) (π := π)
  exact hπ.congr evenTorusProbability_eq_torusProbability

/-- The constructed E1 law is literally the supplied raw even-square limit. -/
@[simp] theorem of_evenTorusLimit_law
    (π : ProbabilityMeasure Environment)
    (hπ : Tendsto evenTorusProbability atTop (𝓝 π))
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    (of_evenTorusLimit π hπ U).law = π := rfl

/-- Both-zero-winding positive-even tori converge to that same law. -/
theorem of_evenTorusLimit_zeroWinding
    (π : ProbabilityMeasure Environment)
    (hπ : Tendsto evenTorusProbability atTop (𝓝 π))
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    Tendsto zeroWindingProbability atTop
      (𝓝 (of_evenTorusLimit π hπ U).law) :=
  (balanced_zeroWinding_tendsto_of_evenTorus hπ U).2

end

end SquareIce.TorusLimit.E1.BalancedPlaneLimit
