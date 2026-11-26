import SquareIce.Components.ActualNormalizedArbitraryBandMoments
import SquareIce.Components.NonSingletonActualComponentSignsClient
import SquareIce.Components.CompatibleSquareIceUnsignedCovarianceClient

/-!
# Nonconstant arbitrary-radius client

The explicit four-point component of the genuine finite-orbit sample has
radius strictly larger than one.  Taking its actual dual radius as the real
upper endpoint puts it in `(1,L]`.  Its new literal field and grouped
conditional fourth moment are nonzero.  This is a local non-vacuity check,
not an E3, E5, Gibbs-law or global moment-bound instantiation.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open SquareIce.TorusLimit
open SquareIce.FiniteOrbitExample
open SquareIce.Environment SquareIce.Environment.Torus
open CrossingFirstMoment.OrbitFiniteEnergy.FourData
open CompatibleO1.UnsignedCovariance

noncomputable section

/-- The actual radius of the marked four-point component. -/
noncomputable def defectUpperRadius : ℝ :=
  dualRadius (normalizedHeight (sampleEnv (0 : Vertex 4))) seed
    (component_finite_sampleEnv (0 : Vertex 4))

/-- The upper endpoint is arbitrary real data and is strictly above `R=1`. -/
theorem one_lt_defectUpperRadius : 1 < defectUpperRadius := by
  apply SingletonComponent.one_lt_dualRadius_of_mem_ne odd_seed
    (component_finite_sampleEnv (0 : Vertex 4))
    sampleEnv_zero_component_nonSingleton.1
  exact sampleEnv_zero_component_nonSingleton.2

/-- Goodness of the explicit one-mark cylinder on the four-point sample. -/
theorem goodDefectSample_goodSeeds_singleton :
    GoodSeeds {goodUnsignedIndex} (sampleEnv (0 : Vertex 4)) := by
  intro i hi
  have hii : i = goodUnsignedIndex := by simpa using hi
  subst i
  exact component_finite_sampleEnv (0 : Vertex 4)

/-- The marked component is actually retained by `(1,defectUpperRadius]`. -/
theorem goodDefectSample_radiusActiveBetween :
    RadiusActiveBetween 1 defectUpperRadius goodUnsignedIndex seed
      (sampleEnv (0 : Vertex 4)) := by
  let hC := component_finite_sampleEnv (0 : Vertex 4)
  have hp : componentPotential (normalizedHeight (sampleEnv (0 : Vertex 4)))
      goodUnsignedIndex.1 hC seed ≠ 0 := by
    change componentPotential (normalizedHeight (sampleEnv (0 : Vertex 4)))
      seed hC seed ≠ 0
    have ho := odd_componentPotential_of_mem
      (normalizedHeight (sampleEnv (0 : Vertex 4))) goodUnsignedIndex.2 hC
      (seed_mem_complementComponent _ _)
    change Odd (componentPotential (normalizedHeight (sampleEnv (0 : Vertex 4)))
      seed hC seed) at ho
    intro hz
    rw [hz] at ho
    norm_num at ho
  exact ⟨hC, hp, one_lt_defectUpperRadius, le_rfl⟩

/-- The new literal arbitrary-real interval field is nonconstant and nonzero
on the actual square-ice sample. -/
theorem goodDefectSample_normalizedBandBetween_ne_zero :
    normalizedBandBetween 1 defectUpperRadius {goodUnsignedIndex} seed
      (sampleEnv (0 : Vertex 4)) ≠ 0 := by
  rw [show normalizedBandBetween 1 defectUpperRadius {goodUnsignedIndex} seed
      (sampleEnv (0 : Vertex 4)) =
      normalizedSummand goodUnsignedIndex seed (sampleEnv (0 : Vertex 4)) by
    simp [normalizedBandBetween, goodDefectSample_radiusActiveBetween]]
  exact normalizedSummand_ne_zero_of_radiusActiveBetween
    goodDefectSample_radiusActiveBetween

/-- The active four-point component also has nonzero grouped conditional
fourth moment: the test does not collapse to zero physical signs. -/
theorem goodDefectSample_conditionalFourthMoment_pos :
    0 < (𝔼 ε : physicalComponents {goodUnsignedIndex}
        goodDefectSample_goodSeeds_singleton → Bool,
      (conditionalNormalizedBandBetween 1 defectUpperRadius {goodUnsignedIndex}
        goodDefectSample_goodSeeds_singleton seed ε) ^ (2 * 2)) := by
  classical
  apply Finset.expect_pos
  · intro ε _hε
    apply Even.pow_pos ⟨2, by omega⟩
    rw [show conditionalNormalizedBandBetween 1 defectUpperRadius
        {goodUnsignedIndex} goodDefectSample_goodSeeds_singleton seed ε =
        unsignedNormalizedSummand goodUnsignedIndex seed (sampleEnv (0 : Vertex 4)) *
          ComponentSigns.spin (ε (componentIndex goodDefectSample_goodSeeds_singleton
            ⟨goodUnsignedIndex, by simp⟩)) by
      have hd : (default : ↥({goodUnsignedIndex} : Finset OddFaceIndex)) =
          ⟨goodUnsignedIndex, by simp⟩ := by
        apply Subtype.ext
        simp
      simp [conditionalNormalizedBandBetween, markedTermBetween,
        goodDefectSample_radiusActiveBetween, hd]]
    apply mul_ne_zero
    · exact unsignedNormalizedSummand_ne_zero_of_radiusActiveBetween
        goodDefectSample_radiusActiveBetween
    · cases ε (componentIndex goodDefectSample_goodSeeds_singleton
        ⟨goodUnsignedIndex, by simp⟩) <;> simp [ComponentSigns.spin]
  · exact Finset.univ_nonempty

/-- A separate arithmetic check of the real-indexed count at `R=1,L=2`. -/
theorem numeric_bandJ_one_two : BandMoments.bandJ 1 2 = 3 := by
  unfold BandMoments.bandJ
  rw [show (2 : ℝ) / 1 = 2 by norm_num,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- The constructed common candidate cylinder really contains this active
mark, independently of which supplied stationary model carries it. -/
theorem goodUnsignedIndex_mem_defect_intervalCylinder (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    goodUnsignedIndex ∈ intervalCylinder D hfinite 1 defectUpperRadius seed :=
  mem_intervalCylinder_of_between D hfinite (by norm_num)
    goodDefectSample_radiusActiveBetween

end
end SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments
