import SquareIce.Components.ActualNormalizedSourceEnergy
import SquareIce.Components.CompatibleSquareIceUnsignedCovarianceClient

/-!
# Client for the normalized-band/source-energy dictionary

The numerical part checks the two initial envelopes.  The nonconstant part
uses the existing native orbit singleton and proves that the rooted shell
energy identified with its physical-component moment is strictly positive.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments CompatibleO1
open SquareIce.TorusLimit
open SquareIce.FiniteOrbitExample
open SquareIce.Environment SquareIce.Environment.Torus
open CrossingFirstMoment.OrbitFiniteEnergy.FourData
open CompatibleO1.UnsignedCovariance
open SquareIce.Analysis.CumulativeNonperiodicSpectral

set_option maxHeartbeats 800000

noncomputable section

/-- The initial envelopes are nonconstant and their squares sum to `325`. -/
theorem numeric_initial_envelopes (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    (AEActualBandData.dyadicBand D hfinite 0).sameScaleValueBound = 1 ∧
    (AEActualBandData.dyadicBand D hfinite 1).sameScaleValueBound = 18 ∧
    (AEActualBandData.dyadicBand D hfinite 0).sameScaleValueBound ^ 2 +
      (AEActualBandData.dyadicBand D hfinite 1).sameScaleValueBound ^ 2 = 325 := by
  rw [dyadicBand_sameScaleValueBound_zero, dyadicBand_sameScaleValueBound_one]
  norm_num

private lemma singleton_candidate_image :
    ({goodUnsignedIndex} : Finset OddFaceIndex).image
        (fun i : OddFaceIndex => i.1) =
      rootedSeedCandidates seed (2 * dyadicScale 0) := by
  ext z
  simp [rootedSeedCandidates, centeredFaceBox, goodUnsignedIndex, dyadicScale_zero]
  intro h
  subst z
  exact odd_seed

private lemma singleton_componentMoment_pos :
    0 < componentMoment (dyadicScale 0) {goodUnsignedIndex}
      goodOrbitSample_goodSeeds_singleton seed seed := by
  have hmoment : componentMoment (dyadicScale 0) {goodUnsignedIndex}
      goodOrbitSample_goodSeeds_singleton seed seed =
      unsignedNormalizedSummand goodUnsignedIndex seed
        (sampleEnv goodOrbitSample) ^ 2 := by
    calc
      componentMoment (dyadicScale 0) {goodUnsignedIndex}
          goodOrbitSample_goodSeeds_singleton seed seed =
          unsignedCrossKernel (dyadicScale 0) (dyadicScale 0)
            {goodUnsignedIndex} goodOrbitSample_goodSeeds_singleton seed seed := by
        rw [← expect_conditionalNormalizedBand_mul,
          ← expect_conditionalNormalizedBand_mul_eq_unsignedCrossKernel]
      _ = unsignedNormalizedSummand goodUnsignedIndex seed
          (sampleEnv goodOrbitSample) ^ 2 :=
        goodOrbitSample_unsignedCrossKernel_singleton
  rw [hmoment]
  exact sq_pos_of_ne_zero goodOrbitSample_unsignedNormalizedSummand_ne_zero

/-- The actual nonconstant orbit sample has strictly positive rooted shell
energy, transported through the new quotient/multiplicity theorem. -/
theorem goodOrbitSample_rootedShellEnergy_pos :
    0 < rootedShellEnergy (normalizedHeight (sampleEnv goodOrbitSample))
      (rootedSeedCandidates seed (2 * dyadicScale 0)) seed
      (dyadicScale 0) (2 * dyadicScale 0) := by
  rw [← componentMoment_eq_rootedShellEnergy singleton_candidate_image rfl
    goodOrbitSample_goodSeeds_singleton]
  exact singleton_componentMoment_pos

end
end SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
