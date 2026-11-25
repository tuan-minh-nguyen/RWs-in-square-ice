import SquareIce.SixVertexBothWindingNormalizedBridge
import SquareIce.Components.N2CrossingFiniteEnergy

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.Environment.Torus.SixVertexWindingDictionary
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.TorusLimit

open SquareIce.CrossingFirstMoment.TwoTorus

noncomputable section

open Classical

/-- Explicit positive-even witness at native size two. -/
noncomputable instance horizontalZeroWinding_two_nonempty_client :
    Nonempty (HorizontalZeroWindingEnvironment 2) := by
  simpa using horizontalZeroWindingPositiveEvenNonempty 0

/-- The square of the actual normalized centre height on a two-torus arrow
configuration. -/
def twoTorusCentreSq (ω : IceEnvironment 2) : ℝ :=
  ((normalizedHeight (periodicLift ω) (1, 1) : ℤ) : ℝ) ^ 2

/-- The native two-torus height classification gives six both-zero-winding
arrow configurations. -/
lemma card_zeroWindingEnvironment_two :
    Fintype.card (ZeroWindingEnvironment 2) = 6 := by
  rw [Fintype.card_congr (zeroWindingHeightEquiv 2)]
  exact card_torusHeightTwo

/-- The centre-height squares on the six native states are
`0, 4, 0, 4, 0, 0`, in the computational pattern enumeration. -/
lemma sum_twoTorusCentreSq :
    (∑ ω : ZeroWindingEnvironment 2, twoTorusCentreSq ω.1) = 8 := by
  let F : TorusHeight 2 → ℝ := fun h => ((h.1.1 (1, 1) : ℤ) : ℝ) ^ 2
  change (∑ ω : ZeroWindingEnvironment 2, F (zeroWindingHeightEquiv 2 ω)) = 8
  rw [Equiv.sum_comp (zeroWindingHeightEquiv 2) F]
  change (∑ h : TorusHeight 2, ((h.1.1 (1, 1) : ℤ) : ℝ) ^ 2) = 8
  have hcenter (h : TorusHeight 2) :
      ((h.1.1 (1, 1) : ℤ) : ℝ) ^ 2 = ((torusHeightTwoEquiv h).d : ℝ) ^ 2 := by
    rw [← patternHeight_d (torusHeightTwoEquiv h), pattern_heightTwoEquiv]
  simp_rw [hcenter]
  rw [Equiv.sum_comp torusHeightTwoEquiv (fun p : Pattern => (p.d : ℝ) ^ 2)]
  rw [← Equiv.sum_comp patternEquivFinSix.symm (fun p : Pattern => (p.d : ℝ) ^ 2)]
  norm_num [Fin.sum_univ_six, patternEquivFinSix, Pattern.d]

/-- Exact nonconstant two-torus evaluation under the actual uniform
both-zero-winding law. -/
theorem twoTorusCentreSq_expectation :
    ∫ ω, twoTorusCentreSq ω.1 ∂zeroWindingMeasure 2 = 4 / 3 := by
  unfold zeroWindingMeasure
  rw [integral_uniformPmfMeasure, sum_twoTorusCentreSq,
    card_zeroWindingEnvironment_two]
  norm_num

/-- The same exact value is obtained by integrating the new source-normalized
weight against the horizontal-zero-winding law. -/
theorem twoTorusCentreSq_horizontal_reweighting :
    ∫ ω, bothWindingHorizontalWeight 2 ω * twoTorusCentreSq ω.1
        ∂horizontalZeroWindingMeasure 2 = 4 / 3 := by
  rw [integral_bothWindingHorizontalWeight 2 (by decide) twoTorusCentreSq,
    twoTorusCentreSq_expectation]

end

end SquareIce.TorusLimit

#check @SquareIce.TorusLimit.horizontalZeroWinding_two_nonempty_client
#check @SquareIce.TorusLimit.twoTorusCentreSq
#check @SquareIce.TorusLimit.card_zeroWindingEnvironment_two
#check @SquareIce.TorusLimit.sum_twoTorusCentreSq
#check @SquareIce.TorusLimit.twoTorusCentreSq_expectation
#check @SquareIce.TorusLimit.twoTorusCentreSq_horizontal_reweighting

#print axioms SquareIce.TorusLimit.horizontalZeroWinding_two_nonempty_client
#print axioms SquareIce.TorusLimit.twoTorusCentreSq
#print axioms SquareIce.TorusLimit.card_zeroWindingEnvironment_two
#print axioms SquareIce.TorusLimit.sum_twoTorusCentreSq
#print axioms SquareIce.TorusLimit.twoTorusCentreSq_expectation
#print axioms SquareIce.TorusLimit.twoTorusCentreSq_horizontal_reweighting
