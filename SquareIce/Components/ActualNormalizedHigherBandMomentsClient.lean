import SquareIce.Components.ActualNormalizedHigherBandMoments
import SquareIce.Components.CompatibleSquareIceUnsignedCovarianceClient

/-!
# Nonconstant native client of grouped higher band moments

The numerical declaration fixes the fourth-order Khintchine constant.  The
other declarations evaluate the grouped conditional mechanism on the existing
nonconstant square-ice orbit singleton: its band is nonzero for every physical
sign, so its conditional fourth moment and the new fourth-moment budget are
strictly positive.  This is a native non-vacuity check, not an E3/E5 instance.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open SquareIce.FiniteOrbitExample
open CrossingFirstMoment.OrbitFiniteEnergy.FourData
open SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CompatibleO1.UnsignedCovariance

noncomputable section

/-- `(2*2-1)!! = 3`, the fourth-moment constant used by the new estimate. -/
theorem oddDF_two : (ComponentSigns.oddDF 2 : ℝ) = 3 := by
  rfl

/-- The native orbit singleton has a nonzero grouped band for every physical
component sign. -/
theorem goodOrbitSample_conditionalBand_ne_zero
    (ε : physicalComponents {goodUnsignedIndex}
      goodOrbitSample_goodSeeds_singleton → Bool) :
    conditionalNormalizedBand (dyadicScale 0) {goodUnsignedIndex}
      goodOrbitSample_goodSeeds_singleton seed ε ≠ 0 := by
  have hspin : ComponentSigns.spin
      (ε (componentIndex goodOrbitSample_goodSeeds_singleton
        ⟨goodUnsignedIndex, by simp⟩)) ≠ 0 := by
    cases ε (componentIndex goodOrbitSample_goodSeeds_singleton
      ⟨goodUnsignedIndex, by simp⟩) <;> simp [ComponentSigns.spin]
  rw [show conditionalNormalizedBand (dyadicScale 0) {goodUnsignedIndex}
      goodOrbitSample_goodSeeds_singleton seed ε =
      unsignedNormalizedSummand goodUnsignedIndex seed (sampleEnv goodOrbitSample) *
        ComponentSigns.spin (ε (componentIndex goodOrbitSample_goodSeeds_singleton
          ⟨goodUnsignedIndex, by simp⟩)) by
    classical
    have ha : RadiusActiveAt (2⁻¹ : ℝ) goodUnsignedIndex seed
        (sampleEnv goodOrbitSample) := by
      simpa only [dyadicScale_zero, one_div] using goodOrbitSample_radiusActive_zero
    simp [conditionalNormalizedBand]
    rw [if_pos ha]
    have hd : (default : ↥({goodUnsignedIndex} : Finset OddFaceIndex)) =
        ⟨goodUnsignedIndex, by simp⟩ := by
      apply Subtype.ext
      simp
    rw [hd]]
  exact mul_ne_zero goodOrbitSample_unsignedNormalizedSummand_ne_zero hspin

/-- The conditional fourth moment is strictly positive on the actual native
nonconstant sample. -/
theorem goodOrbitSample_conditionalFourthMoment_pos :
    0 < (𝔼 ε : physicalComponents {goodUnsignedIndex}
        goodOrbitSample_goodSeeds_singleton → Bool,
      (conditionalNormalizedBand (dyadicScale 0) {goodUnsignedIndex}
        goodOrbitSample_goodSeeds_singleton seed ε) ^ (2 * 2)) := by
  classical
  apply Finset.expect_pos
  · intro ε _hε
    exact Even.pow_pos ⟨2, by omega⟩ (goodOrbitSample_conditionalBand_ne_zero ε)
  · exact Finset.univ_nonempty

/-- Consequently the grouped Khintchine fourth-moment budget is itself
strictly positive on the native sample; the imported estimate is not tested
on an identically zero component. -/
theorem goodOrbitSample_groupedFourthBudget_pos :
    0 < (ComponentSigns.oddDF 2 : ℝ) *
      (componentMoment (dyadicScale 0) {goodUnsignedIndex}
        goodOrbitSample_goodSeeds_singleton seed seed) ^ 2 := by
  exact lt_of_lt_of_le goodOrbitSample_conditionalFourthMoment_pos
    (expect_conditionalNormalizedBand_pow_two_mul_le (dyadicScale 0)
      {goodUnsignedIndex} goodOrbitSample_goodSeeds_singleton seed 2)

end
end SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
