import Mathlib.Topology.Compactness.CountablyCompact
import SquareIce.TorusLimit.TorusLimit
import SquareIce.TorusLimit.EnvironmentCompact

/-!
# Weak cluster points of the actual torus square-ice laws

Compactness gives a convergent subsequence of the uniform torus laws pushed
forward to full-plane cylinder space.  Every such cluster point is stationary
and reversal-invariant by continuity of push-forward.  This is deliberately not
called *the* DKKLM zero-slope Gibbs measure: uniqueness of the full torus limit
(and its rectangular, zero-slope formulation) is a separate input.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- The uniform torus law on side `n+1`, packaged in the compact-metric
probability-measure space of full-plane cylinder laws. -/
noncomputable def torusProbability (n : ℕ) : ProbabilityMeasure Environment :=
  ⟨finiteVolumeMeasure (n + 1), inferInstance⟩

@[simp] lemma torusProbability_toMeasure (n : ℕ) :
    (torusProbability n : Measure Environment) = finiteVolumeMeasure (n + 1) := rfl

instance neZeroPositiveEven (k : ℕ) : NeZero (2 * (k + 1)) := ⟨by omega⟩

/-- The actual unconditioned torus law on the positive even square of side
`2*(k+1)`. -/
noncomputable def evenTorusProbability (k : ℕ) : ProbabilityMeasure Environment :=
  ⟨finiteVolumeMeasure (2 * (k + 1)), inferInstance⟩

@[simp] lemma evenTorusProbability_toMeasure (k : ℕ) :
    (evenTorusProbability k : Measure Environment) =
      finiteVolumeMeasure (2 * (k + 1)) := rfl

/-- The even square law agrees with the `torusProbability` indexing. -/
lemma evenTorusProbability_eq_torusProbability (k : ℕ) :
    evenTorusProbability k = torusProbability (2 * k + 1) := by
  apply ProbabilityMeasure.toMeasure_injective
  change finiteVolumeMeasure (2 * (k + 1)) = finiteVolumeMeasure (2 * k + 1 + 1)
  congr 2

/-- The even-square subsequence inherits a full uniform-square weak limit. -/
theorem tendsto_evenTorusProbability
    {π : ProbabilityMeasure Environment}
    (hfull : Tendsto torusProbability atTop (𝓝 π)) :
    Tendsto evenTorusProbability atTop (𝓝 π) := by
  have hidx : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with k hk
    omega
  have hcomp := hfull.comp hidx
  simpa only [Function.comp_def, ← evenTorusProbability_eq_torusProbability] using hcomp

/-- Every sequence of these finite-volume cylinder laws has a weakly
convergent subsequence, by Prokhorov compactness on the compact ice space. -/
theorem exists_torus_cluster :
    ∃ π : ProbabilityMeasure Environment, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (torusProbability ∘ φ) atTop (𝓝 π) := by
  exact SeqCompactSpace.tendsto_subseq torusProbability

@[simp] lemma torusProbability_map_translate (n : ℕ) (z : Lattice) :
    (torusProbability n).map (continuous_translate z).measurable.aemeasurable =
      torusProbability n := by
  apply ProbabilityMeasure.toMeasure_injective
  exact finiteVolumeMeasure_translate (n + 1) z

@[simp] lemma torusProbability_map_reverse (n : ℕ) :
    (torusProbability n).map continuous_reverse.measurable.aemeasurable =
      torusProbability n := by
  apply ProbabilityMeasure.toMeasure_injective
  exact finiteVolumeMeasure_reverse (n + 1)

/-- Translation invariance passes from the actual finite-volume torus laws to
any limit of a weakly convergent subsequence. -/
theorem measurePreserving_translate_of_torus_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (torusProbability ∘ φ) atTop (𝓝 π)) (z : Lattice) :
    MeasurePreserving (translate z) (π : Measure Environment) (π : Measure Environment) := by
  refine ⟨(InfiniteVolume.measurable_translate z), ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (torusProbability ∘ φ) π hlim (continuous_translate z)
  have hm' : Tendsto (torusProbability ∘ φ) atTop
      (𝓝 (π.map (continuous_translate z).measurable.aemeasurable)) := by
    simpa only [Function.comp_def, torusProbability_map_translate] using hm
  have heq := tendsto_nhds_unique hm' hlim
  exact congrArg ProbabilityMeasure.toMeasure heq

/-- Global reversal invariance passes to every weak torus cluster point. -/
theorem measurePreserving_reverse_of_torus_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (torusProbability ∘ φ) atTop (𝓝 π)) :
    MeasurePreserving SquareIce.reverse (π : Measure Environment) (π : Measure Environment) := by
  refine ⟨InfiniteVolume.measurable_reverse, ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (torusProbability ∘ φ) π hlim continuous_reverse
  have hm' : Tendsto (torusProbability ∘ φ) atTop
      (𝓝 (π.map continuous_reverse.measurable.aemeasurable)) := by
    simpa only [Function.comp_def, torusProbability_map_reverse] using hm
  have heq := tendsto_nhds_unique hm' hlim
  exact congrArg ProbabilityMeasure.toMeasure heq

/-- A weak torus cluster point yields an actual `StationaryModel`; unlike an
arbitrary member of that structure, this law is explicitly the limit of the
uniform square-ice torus laws. -/
noncomputable def stationaryModelOfCluster
    (π : ProbabilityMeasure Environment) (φ : ℕ → ℕ)
    (hlim : Tendsto (torusProbability ∘ φ) atTop (𝓝 π)) : StationaryModel where
  π := (π : Measure Environment)
  probability := inferInstance
  stationary z := measurePreserving_translate_of_torus_cluster hlim z

/-- There is a stationary, reversal-invariant weak cluster point of the actual
uniform torus square-ice measures, together with a strictly monotone
subsequence realizing it. -/
theorem exists_stationary_reversal_invariant_torus_cluster :
    ∃ D : StationaryModel, ∃ π : ProbabilityMeasure Environment, ∃ φ : ℕ → ℕ,
      D.π = (π : Measure Environment) ∧ StrictMono φ ∧
      Tendsto (torusProbability ∘ φ) atTop (𝓝 π) ∧
      MeasurePreserving SquareIce.reverse D.π D.π := by
  obtain ⟨π, φ, hφ, hlim⟩ := exists_torus_cluster
  let D := stationaryModelOfCluster π φ hlim
  refine ⟨D, π, φ, rfl, hφ, hlim, ?_⟩
  exact measurePreserving_reverse_of_torus_cluster hlim

end
end SquareIce.TorusLimit
