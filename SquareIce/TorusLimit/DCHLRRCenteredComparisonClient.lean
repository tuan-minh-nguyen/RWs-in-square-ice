import SquareIce.TorusLimit.DCHLRRCenteredComparison
import SquareIce.SixVertexBothWindingTwoPointCovariance
import SquareIce.SixVertexBothWindingConditionalReversal

/-!
# Nonzero two-torus clients for centred DCHLRR comparisons

The antipodal pair has distance two.  Its six-state law gives exact second
and fourth moments, while fixed-east conditioning gives a different centred
moment.  The client thereby checks both the new reversal calculation and why
it must not be reinterpreted as an arbitrary conditional-fibre theorem.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact
open Classical

noncomputable section

/-- Base face for the antipodal client. -/
def centeredTwoTorusOrigin : Vertex 2 := (0, 0)

/-- Genuine distance-two face on the same two-torus. -/
def centeredTwoTorusAntipode : Vertex 2 := (1, 1)

/-- The complete uniform fourth moment of the antipodal signed increment. -/
noncomputable def twoTorusAntipodalFourthAverage : ℝ :=
  (∑ ω : ZeroWindingEnvironment 2,
    torusHeightFirstFunction 2 ω.1 centeredTwoTorusOrigin centeredTwoTorusAntipode ^ 4) /
    Fintype.card (ZeroWindingEnvironment 2)

/-- Centred second moment on the nonempty east-height-one fibre. -/
noncomputable def twoTorusAntipodalEastOneCenteredSecond : ℝ :=
  twoTorusEastFibreExpectation 1 (fun _c d =>
    ((d : ℝ) - twoTorusEastFibreExpectation 1 (fun _c d => (d : ℝ))) ^ 2)

/-- The client uses an actual distance-two pair. -/
theorem centeredTwoTorusAntipodalDistance :
    torusL1Distance 2 centeredTwoTorusOrigin centeredTwoTorusAntipode = 2 := by
  decide

/-- The global antipodal mean vanishes by actual reversal reindexing. -/
theorem centeredTwoTorusAntipodalMean :
    torusHeightFirstAverage 2 centeredTwoTorusOrigin centeredTwoTorusAntipode = 0 := by
  exact torusHeightFirstAverage_eq_zero 2 _ _

private lemma antipodalSecond_integrand (ω : ZeroWindingEnvironment 2) :
    torusHeightSecondFunction 2 ω.1 centeredTwoTorusOrigin centeredTwoTorusAntipode =
      ((normalizedHeight (periodicLift ω.1) (1, 1) : ℤ) : ℝ) ^ 2 := by
  change (((0 : ℤ) - normalizedHeight (periodicLift ω.1) (1, 1) : ℤ) : ℝ) ^ 2 =
    ((normalizedHeight (periodicLift ω.1) (1, 1) : ℤ) : ℝ) ^ 2
  norm_num

private lemma antipodalFirst_integrand (ω : ZeroWindingEnvironment 2) :
    torusHeightFirstFunction 2 ω.1 centeredTwoTorusOrigin centeredTwoTorusAntipode =
      -((normalizedHeight (periodicLift ω.1) (1, 1) : ℤ) : ℝ) := by
  change (((0 : ℤ) - normalizedHeight (periodicLift ω.1) (1, 1) : ℤ) : ℝ) =
    -((normalizedHeight (periodicLift ω.1) (1, 1) : ℤ) : ℝ)
  norm_num

/-- Exact global antipodal second moment: the six diagonal heights are
`0, 2, 0, -2, 0, 0`. -/
theorem twoTorusAntipodalSecondAverage :
    torusHeightSecondAverage 2 centeredTwoTorusOrigin centeredTwoTorusAntipode = 4 / 3 := by
  rw [torusHeightSecondAverage_eq_integral]
  simp_rw [antipodalSecond_integrand]
  have h := integral_twoTorusHeightTriple (fun _b _c d => (d : ℝ) ^ 2)
  norm_num at h ⊢
  exact h

/-- The same value is obtained after centering by the actual mean. -/
theorem twoTorusAntipodalCenteredSecondAverage :
    torusHeightCenteredSecondAverage 2 centeredTwoTorusOrigin centeredTwoTorusAntipode =
      4 / 3 := by
  rw [torusHeightCenteredSecondAverage_eq_raw]
  exact twoTorusAntipodalSecondAverage

/-- The complete fourth moment is nonzero and exact. -/
theorem twoTorusAntipodalFourthAverage_eq :
    twoTorusAntipodalFourthAverage = 16 / 3 := by
  have hint :
      (∫ ω : ZeroWindingEnvironment 2,
        torusHeightFirstFunction 2 ω.1 centeredTwoTorusOrigin centeredTwoTorusAntipode ^ 4
        ∂zeroWindingMeasure 2) = twoTorusAntipodalFourthAverage := by
    unfold twoTorusAntipodalFourthAverage zeroWindingMeasure
    rw [integral_uniformPmfMeasure]
  rw [← hint]
  simp_rw [antipodalFirst_integrand]
  have h := integral_twoTorusHeightTriple (fun _b _c d => (d : ℝ) ^ 4)
  norm_num at h ⊢
  exact h

/-- The fourth-to-squared-second ratio at the antipode is exactly three. -/
theorem twoTorusAntipodalMomentRatio :
    twoTorusAntipodalFourthAverage /
      (torusHeightSecondAverage 2 centeredTwoTorusOrigin centeredTwoTorusAntipode) ^ 2 = 3 := by
  rw [twoTorusAntipodalFourthAverage_eq, twoTorusAntipodalSecondAverage]
  norm_num

/-- The raw second moment on the east-one fibre coincidentally equals the
global second moment; this is not a variance identity on that fibre. -/
theorem twoTorusAntipodalEastOneRawSecond :
    twoTorusEastFibreExpectation 1 (fun _c d => (d : ℝ) ^ 2) = 4 / 3 := by
  rw [twoTorusEastFibreExpectation_one]
  norm_num

/-- Centering by the actual east-one conditional mean `2/3` gives `8/9`. -/
theorem twoTorusAntipodalEastOneCenteredSecond_eq :
    twoTorusAntipodalEastOneCenteredSecond = 8 / 9 := by
  unfold twoTorusAntipodalEastOneCenteredSecond
  rw [twoTorusEastFibre_diagonal_mean_one, twoTorusEastFibreExpectation_one]
  norm_num

/-- A concrete strict distinction between the global and conditional centred
moments; no conditional logarithmic estimate is inferred. -/
theorem twoTorusAntipodalEastOneCenteredSecond_lt_global :
    twoTorusAntipodalEastOneCenteredSecond <
      torusHeightCenteredSecondAverage 2 centeredTwoTorusOrigin centeredTwoTorusAntipode := by
  rw [twoTorusAntipodalEastOneCenteredSecond_eq,
    twoTorusAntipodalCenteredSecondAverage]
  norm_num

/-- Any uniform positive-log source input must respect this exact bounded-
distance instance as well as the previously established unit-distance repair. -/
theorem twoTorusAntipodal_dchlrr_constant_constraints
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      c * Real.log 2 ≤ 4 / 3 ∧ 4 / 3 ≤ C * Real.log 2 := by
  rcases hinput with ⟨c, C, hc, hC, h⟩
  have hb := h 2 centeredTwoTorusOrigin centeredTwoTorusAntipode (by decide)
  rw [twoTorusAntipodalSecondAverage] at hb
  norm_num [centeredTwoTorusAntipodalDistance] at hb
  exact ⟨c, C, hc, hC, hb.1, hb.2⟩

end
end SquareIce.TorusLimit
