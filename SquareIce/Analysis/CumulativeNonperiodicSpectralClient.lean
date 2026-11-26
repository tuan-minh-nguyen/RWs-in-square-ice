import SquareIce.Analysis.CumulativeNonperiodicSpectral
import SquareIce.Components.ActualSingletonBandSignClient

/-!
# Nonzero square-ice client of the cumulative cutoff

The explicit sixteen-sample orbit contains a singleton component at the chosen
sample. Its radius is one and its normalized potential is nonzero, so the
literal level-zero cumulative cutoff retains it. The one-marked cutoff cylinder
is therefore nonzero on a genuine square-ice environment. This is a local
Nonzero client, not a Gibbs law, a global sign law, or a spectral-measure
construction.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Classical

namespace SquareIce.Analysis.CumulativeNonperiodicSpectral

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.FiniteOrbitExample
open SquareIce.Environment SquareIce.Environment.Torus
open CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

/-- One sample whose marked component is a singleton. -/
def goodOrbitSample : Vertex 4 := (0, 1)

lemma goodOrbitSample_not_nonSingleton : ¬ nonSingleton goodOrbitSample := by
  decide +kernel

/-- The marked component at this sample is retained by the literal level-zero
cutoff `dualRadius ≤ 2^0 = 1`. -/
theorem goodOrbitSample_cutoffActiveAt_zero :
    CutoffActiveAt 0 ⟨seed, odd_seed⟩ seed (sampleEnv goodOrbitSample) := by
  let hC := component_finite_sampleEnv goodOrbitSample
  have hcomp : complementComponent (normalizedHeight (sampleEnv goodOrbitSample)) seed =
      {seed} := by
    rw [normalizedHeight_sampleEnv]
    exact component_eq_singleton_of_not_nonSingleton goodOrbitSample_not_nonSingleton
  have hr : dualRadius (normalizedHeight (sampleEnv goodOrbitSample)) seed hC = 1 :=
    SingletonComponent.dualRadius_singleton odd_seed hcomp hC
  have hp : componentPotential (normalizedHeight (sampleEnv goodOrbitSample))
      seed hC seed ≠ 0 := by
    have ho := odd_componentPotential_of_mem (normalizedHeight (sampleEnv goodOrbitSample))
      odd_seed hC (seed_mem_complementComponent _ _)
    intro hzero
    rw [hzero] at ho
    norm_num at ho
  refine ⟨hC, hp, ?_⟩
  rw [hr]
  norm_num

/-- The retained one-copy summand is nonzero on the actual square-ice sample. -/
theorem goodOrbitSample_normalizedSummand_ne_zero :
    normalizedSummand ⟨seed, odd_seed⟩ seed (sampleEnv goodOrbitSample) ≠ 0 :=
  normalizedSummand_ne_zero_of_cutoffActiveAt goodOrbitSample_cutoffActiveAt_zero

/-- The singleton cutoff cylinder is exactly that summand. -/
theorem goodOrbitSample_normalizedCutoffCylinder_singleton :
    normalizedCutoffCylinder FiniteOrbitExample.model 0 {⟨seed, odd_seed⟩}
      seed (sampleEnv goodOrbitSample) =
    normalizedSummand ⟨seed, odd_seed⟩ seed (sampleEnv goodOrbitSample) := by
  classical
  simp [normalizedCutoffCylinder, goodOrbitSample_cutoffActiveAt_zero]

/-- Hence the actual normalized level-zero cutoff cylinder is nonzero. -/
theorem goodOrbitSample_normalizedCutoffCylinder_ne_zero :
    normalizedCutoffCylinder FiniteOrbitExample.model 0 {⟨seed, odd_seed⟩}
      seed (sampleEnv goodOrbitSample) ≠ 0 := by
  rw [goodOrbitSample_normalizedCutoffCylinder_singleton]
  exact goodOrbitSample_normalizedSummand_ne_zero

/-- Nesting preserves this concrete nonzero contribution at every later cutoff. -/
theorem goodOrbitSample_cutoffActiveAt_any (N : ℕ) :
    CutoffActiveAt N ⟨seed, odd_seed⟩ seed (sampleEnv goodOrbitSample) :=
  goodOrbitSample_cutoffActiveAt_zero.mono (Nat.zero_le N)

end
end SquareIce.Analysis.CumulativeNonperiodicSpectral
