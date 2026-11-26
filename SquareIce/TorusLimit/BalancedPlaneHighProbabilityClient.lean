import SquareIce.TorusLimit.BalancedPlaneHighProbability
import SquareIce.TorusLimit.BalancedMaximalWindingComplement

/-!
# Clients for balanced reflection and high-probability conditioning

The first clients are unconditional: they use actual balanced two-torus laws,
realized balanced weak clusters, and an explicit balanced configuration whose
transpose is not balanced. The last client checks the reduced E1 constructor;
its full unconditioned limit and high-probability premises remain arguments.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.Client

open InfiniteVolume EnvironmentCompact SquareIce.CelisoReflection

noncomputable section

/-- A non-symmetric normalized-height observable on the actual balanced
two-torus has exactly the same integral at a point and its reflection. -/
theorem twoTorus_height_reflection :
    (∫ ω, (normalizedHeight ω (3, -2) : ℝ)
        ∂(balancedProbability 0 : Measure Environment)) =
      ∫ ω, (normalizedHeight ω (reflectPoint (3, -2)) : ℝ)
        ∂(balancedProbability 0 : Measure Environment) := by
  exact integral_normalizedHeight_reflect
    (measurePreserving_reflect_balancedFiniteVolume (2 * (0 + 1))) (3, -2)

/-- A genuine balanced weak cluster supports the same height reflection law,
together with its defining balanced-subsequence convergence. -/
theorem exists_cluster_height_reflection :
    ∃ D : StationaryModel, ∃ π : ProbabilityMeasure Environment, ∃ φ : ℕ → ℕ,
      D.π = (π : Measure Environment) ∧ StrictMono φ ∧
      Tendsto (balancedProbability ∘ φ) atTop (𝓝 π) ∧
      (∫ ω, (normalizedHeight ω (3, -2) : ℝ) ∂D.π) =
        ∫ ω, (normalizedHeight ω (reflectPoint (3, -2)) : ℝ) ∂D.π := by
  obtain ⟨D, π, φ, hD, hφ, hlim, -, hreflect⟩ :=
    exists_stationary_reversal_reflect_invariant_balanced_cluster
  refine ⟨D, π, φ, hD, hφ, hlim, ?_⟩
  exact integral_normalizedHeight_reflect hreflect (3, -2)

/-- The same realized cluster has the complete fair one-arrow marginal. The
non-symmetric test function rules out a proof by centering alone. -/
theorem exists_cluster_nonSymmetricArrow_observable :
    ∃ D : StationaryModel, ∃ π : ProbabilityMeasure Environment, ∃ φ : ℕ → ℕ,
      D.π = (π : Measure Environment) ∧ StrictMono φ ∧
      Tendsto (balancedProbability ∘ φ) atTop (𝓝 π) ∧
      (∫ ω, (if arrow 0 ω (3, -2) = 1 then (7 : ℝ) else -3) ∂D.π) = 2 := by
  obtain ⟨D, π, φ, hD, hφ, hlim, -, -⟩ :=
    exists_stationary_reversal_reflect_invariant_balanced_cluster
  refine ⟨D, π, φ, hD, hφ, hlim, ?_⟩
  let F : ℤ → ℝ := fun z => if z = 1 then 7 else -3
  have h := integral_arrow_test_of_balanced_cluster hlim 0 (3, -2) F
  rw [hD]
  change (∫ ω, F (arrow 0 ω (3, -2)) ∂(π : Measure Environment)) = 2
  norm_num [F] at h
  exact h

/-- Balancedness itself is not closed under finite torus transposition. This
is a semantic check on why the full E1 transposition step needs a limit
argument rather than the finite reflection argument above. -/
theorem exists_balanced_with_nonbalanced_transpose (k : ℕ) :
    ∃ ω : BalancedEnvironment (2 * (k + 1)),
      ¬ Balanced (transpose ω.1) := by
  obtain ⟨ω, hsum⟩ := exists_balanced_maximal_nonzero_winding (k + 1)
  refine ⟨ω, ?_⟩
  rw [balanced_transpose]
  intro hzero
  have hbase := (zeroHorizontalWinding_iff_base ω.1).1 hzero
  rw [hsum] at hbase
  have hm : (2 * (k + 1) : ℕ) ≠ 0 := NeZero.ne _
  have hmZ : (2 * (k + 1) : ℤ) ≠ 0 := by exact_mod_cast hm
  exact hmZ (neg_eq_zero.mp hbase)

/-- The reduced constructor has exactly the supplied full-plane law and the
actual complete balanced-sequence limit, not a cluster or a substituted model. -/
theorem highProbabilityModel_balanced_tendsto
    (π : ProbabilityMeasure Environment)
    (hfull : Tendsto torusProbability atTop (𝓝 π))
    (hq : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 1)) :
    let E := E1.BalancedPlaneLimit.of_fullTorusLimit_of_probability_tendsto_one π hfull hq
    E.law = π ∧ Tendsto balancedProbability atTop (𝓝 E.law) ∧
      MeasurePreserving reflectEnvironment E.model.π E.model.π ∧
      MeasurePreserving transposeEnvironment E.model.π E.model.π := by
  let E := E1.BalancedPlaneLimit.of_fullTorusLimit_of_probability_tendsto_one π hfull hq
  exact ⟨rfl, E.balanced_tendsto, E.measurePreserving_reflect,
    E.measurePreserving_transpose⟩

/-- The reduced constructor feeds the existing common-model arrow/height
interface, including its non-symmetric fair-marginal test. -/
theorem highProbabilityModel_nonSymmetricArrow_observable
    (π : ProbabilityMeasure Environment)
    (hfull : Tendsto torusProbability atTop (𝓝 π))
    (hq : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 1)) :
    let E := E1.BalancedPlaneLimit.of_fullTorusLimit_of_probability_tendsto_one π hfull hq
    (∫ ω, (if arrow 0 ω (3, -2) = 1 then (7 : ℝ) else -3) ∂E.model.π) = 2 := by
  let E := E1.BalancedPlaneLimit.of_fullTorusLimit_of_probability_tendsto_one π hfull hq
  let F : ℤ → ℝ := fun z => if z = 1 then 7 else -3
  have h := E.integral_arrow_test 0 (3, -2) F
  norm_num [F] at h
  exact h

end
end SquareIce.TorusLimit.Client
