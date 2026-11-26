import SquareIce.Components.CompatibleSquareIceUnsignedCovariance
import SquareIce.Analysis.CumulativeNonperiodicSpectralClient

/-!
# Native singleton client of the unsigned covariance kernel

On the existing sixteen-sample square-ice orbit, the chosen component is a
radius-one singleton.  At dyadic level zero the unsigned covariance kernel is
therefore exactly the square of its unsigned one-copy summand, and that square
is strictly positive.  This is a local non-vacuity calculation, not a claimed
Gibbs, E3, E4 or E5 input and not a global variance formula.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open SquareIce.TorusLimit
open SquareIce.FiniteOrbitExample
open SquareIce.Environment SquareIce.Environment.Torus
open CrossingFirstMoment.OrbitFiniteEnergy.FourData
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- The active odd-face mark in the native singleton orbit sample. -/
def goodUnsignedIndex : OddFaceIndex := ⟨seed, odd_seed⟩

/-- The one-mark cylinder is good at the explicit orbit sample. -/
theorem goodOrbitSample_goodSeeds_singleton :
    GoodSeeds {goodUnsignedIndex} (sampleEnv goodOrbitSample) := by
  intro j hj
  have hji : j = goodUnsignedIndex := by simpa using hj
  subst j
  exact component_finite_sampleEnv goodOrbitSample

/-- The radius-one singleton belongs to the literal zero dyadic band
`(1/2, 1]`. -/
theorem goodOrbitSample_radiusActive_zero :
    RadiusActiveAt (dyadicScale 0) goodUnsignedIndex seed
      (sampleEnv goodOrbitSample) := by
  obtain ⟨hC, hp, hr⟩ := goodOrbitSample_cutoffActiveAt_zero
  refine ⟨hC, hp, ?_, ?_⟩
  · rw [dyadicScale_zero]
    calc
      (1 / 2 : ℝ) < 1 := by norm_num
      _ ≤ dualRadius (normalizedHeight (sampleEnv goodOrbitSample))
        goodUnsignedIndex.1 hC := one_le_dualRadius _ _ _
  · rw [dyadicScale_zero]
    calc
      dualRadius (normalizedHeight (sampleEnv goodOrbitSample))
          goodUnsignedIndex.1 hC ≤ 1 := by
        change dualRadius (normalizedHeight (sampleEnv goodOrbitSample)) seed hC ≤ 1
        simpa using hr
      _ = 2 * (1 / 2 : ℝ) := by norm_num

/-- The unsigned singleton covariance is nonzero in the actual native sample,
not merely nonnegative by a formal square. -/
theorem goodOrbitSample_unsignedNormalizedSummand_ne_zero :
    unsignedNormalizedSummand goodUnsignedIndex seed
      (sampleEnv goodOrbitSample) ≠ 0 := by
  intro hzero
  apply goodOrbitSample_normalizedSummand_ne_zero
  change normalizedSummand goodUnsignedIndex seed (sampleEnv goodOrbitSample) = 0
  rw [show normalizedSummand goodUnsignedIndex seed
      (sampleEnv goodOrbitSample) =
      (oddSpin (normalizedHeight (sampleEnv goodOrbitSample))
        goodUnsignedIndex.1 : ℝ) *
        unsignedNormalizedSummand goodUnsignedIndex seed
          (sampleEnv goodOrbitSample) by
    unfold normalizedSummand unsignedNormalizedSummand
      AEActualBandData.saturatedSummand
    ring]
  rw [hzero, mul_zero]

/-- Exact nontrivial diagonal value of the new unsigned covariance kernel on
the literal square-ice environment. -/
theorem goodOrbitSample_unsignedCrossKernel_singleton :
    unsignedCrossKernel (dyadicScale 0) (dyadicScale 0)
      {goodUnsignedIndex} goodOrbitSample_goodSeeds_singleton seed seed =
      unsignedNormalizedSummand goodUnsignedIndex seed
        (sampleEnv goodOrbitSample) ^ 2 := by
  have hunique : ∀ j ∈ ({goodUnsignedIndex} : Finset OddFaceIndex),
      j ≠ goodUnsignedIndex → ¬ RadiusActiveAt (dyadicScale 0) j seed
        (sampleEnv goodOrbitSample) := by
    intro j hj hne
    exact (hne (by simpa using hj)).elim
  rw [unsignedCrossKernel_eq_single (dyadicScale 0) (dyadicScale 0)
    goodOrbitSample_goodSeeds_singleton seed seed (Finset.mem_singleton_self _)
    goodOrbitSample_radiusActive_zero goodOrbitSample_radiusActive_zero
    hunique hunique]
  exact (pow_two _).symm

/-- Strict positivity of the same diagonal physical covariance contribution. -/
theorem goodOrbitSample_unsignedCrossKernel_singleton_pos :
    0 < unsignedCrossKernel (dyadicScale 0) (dyadicScale 0)
      {goodUnsignedIndex} goodOrbitSample_goodSeeds_singleton seed seed := by
  rw [goodOrbitSample_unsignedCrossKernel_singleton]
  exact sq_pos_of_ne_zero goodOrbitSample_unsignedNormalizedSummand_ne_zero

end

end SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance
