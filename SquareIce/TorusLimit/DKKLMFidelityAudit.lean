import SquareIce.TorusLimit.ConditionalCylinderMixing
import SquareIce.TorusLimit.WindingSectorCardinalities
import SquareIce.TorusLimit.ZeroWindingExteriorIntegralLimit
import SquareIce.TorusLimit.ZeroWindingParityExteriorRepresentative
import SquareIce.TorusLimit.ZeroWindingDihedralInvariance
import SquareIce.Components.CrossingFirstMoment
import SquareIce.Components.N2CrossingFiniteEnergy
import SquareIce.TorusLimit.WiredEventualArmLimit

/-!
# Declaration-level DKKLM/DCHLRR fidelity checks

The first three theorems do not construct a full-plane limit.  They say that,
*if* a whole positive-even square-torus sequence converges, then every one of
its subsequential weak clusters is the same law.  Thus they isolate precisely
the uniqueness/convergence input which compactness alone does not provide.

The remaining declarations give an explicit non-zero-winding configuration on
every nonempty square torus and check both period-height normalizations.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

/-- A full raw square-torus limit identifies every raw weak cluster. -/
theorem torus_cluster_eq_of_torus_tendsto
    {π ν : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hfull : Tendsto torusProbability atTop (𝓝 π))
    (hcluster : Tendsto (torusProbability ∘ φ) atTop (𝓝 ν)) :
    ν = π := by
  exact (tendsto_nhds_unique (hfull.comp hφ.tendsto_atTop) hcluster).symm

/-- A full balanced square-torus limit identifies every balanced weak cluster. -/
theorem balanced_cluster_eq_of_balanced_tendsto
    {π ν : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hfull : Tendsto balancedProbability atTop (𝓝 π))
    (hcluster : Tendsto (balancedProbability ∘ φ) atTop (𝓝 ν)) :
    ν = π := by
  exact (tendsto_nhds_unique (hfull.comp hφ.tendsto_atTop) hcluster).symm

/-- A full both-zero-winding limit identifies every such weak cluster. -/
theorem zeroWinding_cluster_eq_of_zeroWinding_tendsto
    {π ν : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hfull : Tendsto zeroWindingProbability atTop (𝓝 π))
    (hcluster : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 ν)) :
    ν = π := by
  exact (tendsto_nhds_unique (hfull.comp hφ.tendsto_atTop) hcluster).symm

/-- The constant-forward arrow field on a finite square torus. -/
def allForwardConfiguration (n : ℕ) : Configuration n :=
  ⟨fun _ _ => .forward⟩

/-- The constant-forward arrow field satisfies the ice rule. -/
lemma ice_allForwardConfiguration (n : ℕ) :
    IceConfiguration (allForwardConfiguration n) := by
  intro x
  simp [IceAt, allForwardConfiguration, Torus.step, Arrow.value]

/-- The constant-forward arrow field as an actual six-vertex environment. -/
def allForwardEnvironment (n : ℕ) : IceEnvironment n :=
  ⟨allForwardConfiguration n, ice_allForwardConfiguration n⟩

/-- Every column has signed horizontal-arrow sum `n`. -/
lemma allForward_horizontal_columnSum (n : ℕ) [NeZero n] (a : ZMod n) :
    (∑ b : ZMod n,
      arrowIntValue ((allForwardEnvironment n).1.arrow (a, b) 0)) = (n : ℤ) := by
  simp [allForwardEnvironment, allForwardConfiguration, arrowIntValue]

/-- Every row has signed vertical-arrow sum `n`. -/
lemma allForward_vertical_rowSum (n : ℕ) [NeZero n] (b : ZMod n) :
    (∑ a : ZMod n,
      arrowIntValue ((allForwardEnvironment n).1.arrow (a, b) 1)) = (n : ℤ) := by
  simp [allForwardEnvironment, allForwardConfiguration, arrowIntValue]

/-- The constant-forward environment is not DKKLM-balanced. -/
theorem allForward_not_balanced (n : ℕ) [NeZero n] :
    ¬ Balanced (allForwardEnvironment n) := by
  intro h
  have hs := h 0
  rw [allForward_horizontal_columnSum] at hs
  have hn : n = 0 := by exact_mod_cast hs
  exact (NeZero.ne n) hn

/-- In particular the ambient finite torus contains a non-zero-winding state. -/
theorem allForward_not_zeroWinding (n : ℕ) [NeZero n] :
    ¬ ZeroWinding (allForwardEnvironment n) := by
  intro h
  exact allForward_not_balanced n h.1

/-- The canonical normalized height gains `n` over the vertical period. -/
theorem allForward_vertical_period (n : ℕ) [NeZero n] :
    normalizedHeight (periodicLift (allForwardEnvironment n)) (0, (n : ℤ)) = (n : ℤ) := by
  rw [periodicLift_vertical_period, allForward_horizontal_columnSum]

/-- The canonical normalized height gains `-n` over the horizontal period. -/
theorem allForward_horizontal_period (n : ℕ) [NeZero n] :
    normalizedHeight (periodicLift (allForwardEnvironment n)) ((n : ℤ), 0) = -(n : ℤ) := by
  rw [periodicLift_horizontal_period, allForward_vertical_rowSum]

end SquareIce.TorusLimit
