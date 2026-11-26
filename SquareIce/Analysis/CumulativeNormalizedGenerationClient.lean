import SquareIce.Analysis.CumulativeNormalizedGeneration
import SquareIce.Analysis.CumulativeNonperiodicSpectralClient
import SquareIce.Components.ActualSingletonBandSign

/-!
# A nonzero square-ice client of cumulative height generation

On the explicit full-plane environment from the sixteen-sample four-torus
translation orbit, the marked component is a singleton of radius one.  The
cumulative one-copy gradient from its eastern even neighbour is fixed at the
original height increment from level zero onward, and that increment is
nonzero.  The one-edge path client checks the same value through the new path
construction.  This is a local geometric client, not a Gibbs identification or
a global conditional-sign theorem.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.Analysis.CumulativeNormalizedGeneration

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.FiniteOrbitExample
open SquareIce.Environment SquareIce.Environment.Torus
open CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

/-- The marked singleton component generates its original height increment at
level zero, without an asymptotic remainder. -/
theorem goodOrbitSample_cumulativeNormalizedGradient_zero :
    cumulativeNormalizedGradient 0 (eastFace seed) seed
        (sampleEnv goodOrbitSample) =
      ((normalizedHeight (sampleEnv goodOrbitSample) seed -
        normalizedHeight (sampleEnv goodOrbitSample) (eastFace seed) : ℤ) : ℝ) := by
  rw [cumulativeNormalizedGradient_eq_masked_height
    (adjacent_eastFace seed) (evenFace_eastFace odd_seed)
    (component_finite_sampleEnv goodOrbitSample)]
  exact if_pos goodOrbitSample_cutoffActiveAt_zero

/-- Nesting retains the exact original edge increment at every later level. -/
theorem goodOrbitSample_cumulativeNormalizedGradient_any (N : ℕ) :
    cumulativeNormalizedGradient N (eastFace seed) seed
        (sampleEnv goodOrbitSample) =
      ((normalizedHeight (sampleEnv goodOrbitSample) seed -
        normalizedHeight (sampleEnv goodOrbitSample) (eastFace seed) : ℤ) : ℝ) := by
  rw [cumulativeNormalizedGradient_eq_masked_height
    (adjacent_eastFace seed) (evenFace_eastFace odd_seed)
    (component_finite_sampleEnv goodOrbitSample)]
  exact if_pos (goodOrbitSample_cutoffActiveAt_any N)

/-- The actual level-zero cumulative gradient is nonzero. -/
theorem goodOrbitSample_cumulativeNormalizedGradient_ne_zero :
    cumulativeNormalizedGradient 0 (eastFace seed) seed
      (sampleEnv goodOrbitSample) ≠ 0 := by
  rw [goodOrbitSample_cumulativeNormalizedGradient_zero]
  rcases height_step_pm (normalizedHeight_oneLipschitz (sampleEnv goodOrbitSample))
    (adjacent_eastFace seed) with h | h
  · rw [h]
    norm_num
  · rw [h]
    norm_num

/-- The concrete field is eventually (indeed, identically) the original height
increment; this checks the generation statement on an actual environment. -/
theorem goodOrbitSample_tendsto_cumulativeNormalizedGradient :
    Tendsto
      (fun N => cumulativeNormalizedGradient N (eastFace seed) seed
        (sampleEnv goodOrbitSample)) atTop
      (𝓝 ((normalizedHeight (sampleEnv goodOrbitSample) seed -
        normalizedHeight (sampleEnv goodOrbitSample) (eastFace seed) : ℤ) : ℝ)) := by
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [] with N
  exact goodOrbitSample_cumulativeNormalizedGradient_any N

/-- The eastern edge as a one-step native component path. -/
def goodOrbitSampleEastPath :
    ComponentFacePath (eastFace seed) seed :=
  .tail (.refl _) (adjacent_eastFace seed)

/-- The new path sum computes the same nonzero physical edge on the explicit
square-ice environment. -/
theorem goodOrbitSample_cumulativePathSum_any (N : ℕ) :
    cumulativeNormalizedPathSum N (sampleEnv goodOrbitSample)
        goodOrbitSampleEastPath =
      ((normalizedHeight (sampleEnv goodOrbitSample) seed -
        normalizedHeight (sampleEnv goodOrbitSample) (eastFace seed) : ℤ) : ℝ) := by
  simp [goodOrbitSampleEastPath, cumulativeNormalizedPathSum,
    cumulativeFaceGradient, evenFace_eastFace odd_seed,
    goodOrbitSample_cumulativeNormalizedGradient_any]

end
end SquareIce.Analysis.CumulativeNormalizedGeneration
