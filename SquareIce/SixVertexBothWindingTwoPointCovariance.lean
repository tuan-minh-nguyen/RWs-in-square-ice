import SquareIce.SixVertexBothWindingNormalizedBridge
import SquareIce.Components.N2CrossingFiniteEnergy

/-!
# Exact two-point covariances on the both-zero-winding two-torus

The six normalized periodic heights on the two-torus give an exact, nonconstant
three-coordinate cylinder law. This module evaluates every expectation of a
function of the heights at `(1,0)`, `(0,1)` and `(1,1)`, and then computes the
three centred covariances between those distinct coordinates.

The expectation is taken with respect to the literal uniform both-zero-winding
law. The companion client transports the same centred observables through the
`Z6Vn`-normalized horizontal-sector weight. These are finite-volume
computations; no independence, torus limit or full-plane Gibbs covariance is
asserted.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.Environment.Torus.SixVertexWindingDictionary
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.TorusLimit

open SquareIce.CrossingFirstMoment.TwoTorus

noncomputable section

open Classical

/-- The normalized height at `(1,0)`, viewed as a real cylinder observable on
an actual two-torus arrow configuration. -/
def twoTorusEastHeight (ω : IceEnvironment 2) : ℝ :=
  ((normalizedHeight (periodicLift ω) (1, 0) : ℤ) : ℝ)

/-- The normalized height at `(0,1)`, viewed as a real cylinder observable on
an actual two-torus arrow configuration. -/
def twoTorusNorthHeight (ω : IceEnvironment 2) : ℝ :=
  ((normalizedHeight (periodicLift ω) (0, 1) : ℤ) : ℝ)

/-- The normalized height at `(1,1)`, viewed as a real cylinder observable on
an actual two-torus arrow configuration. -/
def twoTorusDiagonalHeight (ω : IceEnvironment 2) : ℝ :=
  ((normalizedHeight (periodicLift ω) (1, 1) : ℤ) : ℝ)

private lemma card_zeroWindingEnvironment_two_covariance_aux :
    Fintype.card (ZeroWindingEnvironment 2) = 6 := by
  rw [Fintype.card_congr (zeroWindingHeightEquiv 2)]
  exact card_torusHeightTwo

/-- Reindex an arbitrary real function of the three non-base height values by
the six exact periodic-height patterns. -/
private lemma sum_twoTorusHeightTriple (F : ℤ → ℤ → ℤ → ℝ) :
    (∑ ω : ZeroWindingEnvironment 2,
      F (normalizedHeight (periodicLift ω.1) (1, 0))
        (normalizedHeight (periodicLift ω.1) (0, 1))
        (normalizedHeight (periodicLift ω.1) (1, 1))) =
      ∑ p : Pattern, F p.b p.c p.d := by
  let G : TorusHeight 2 → ℝ := fun h =>
    F (h.1.1 (1, 0)) (h.1.1 (0, 1)) (h.1.1 (1, 1))
  change (∑ ω : ZeroWindingEnvironment 2, G (zeroWindingHeightEquiv 2 ω)) = _
  rw [Equiv.sum_comp (zeroWindingHeightEquiv 2) G]
  change (∑ h : TorusHeight 2,
    F (h.1.1 (1, 0)) (h.1.1 (0, 1)) (h.1.1 (1, 1))) = _
  have hb (h : TorusHeight 2) :
      h.1.1 (1, 0) = (torusHeightTwoEquiv h).b := by
    rw [← patternHeight_b (torusHeightTwoEquiv h), pattern_heightTwoEquiv]
  have hc (h : TorusHeight 2) :
      h.1.1 (0, 1) = (torusHeightTwoEquiv h).c := by
    rw [← patternHeight_c (torusHeightTwoEquiv h), pattern_heightTwoEquiv]
  have hd (h : TorusHeight 2) :
      h.1.1 (1, 1) = (torusHeightTwoEquiv h).d := by
    rw [← patternHeight_d (torusHeightTwoEquiv h), pattern_heightTwoEquiv]
  simp_rw [hb, hc, hd]
  rw [Equiv.sum_comp torusHeightTwoEquiv (fun p : Pattern => F p.b p.c p.d)]

/-- The complete joint cylinder expectation at the three non-base faces. The
six terms are in the native order `pp0, pp2, mm0, mm2, pm0, mp0`; every term
has weight `1/6`. -/
theorem integral_twoTorusHeightTriple (F : ℤ → ℤ → ℤ → ℝ) :
    (∫ ω : ZeroWindingEnvironment 2,
      F (normalizedHeight (periodicLift ω.1) (1, 0))
        (normalizedHeight (periodicLift ω.1) (0, 1))
        (normalizedHeight (periodicLift ω.1) (1, 1))
      ∂zeroWindingMeasure 2) =
      (F 1 1 0 + F 1 1 2 + F (-1) (-1) 0 + F (-1) (-1) (-2) +
        F 1 (-1) 0 + F (-1) 1 0) / 6 := by
  unfold zeroWindingMeasure
  rw [integral_uniformPmfMeasure, sum_twoTorusHeightTriple,
    card_zeroWindingEnvironment_two_covariance_aux]
  rw [← Equiv.sum_comp patternEquivFinSix.symm (fun p : Pattern => F p.b p.c p.d)]
  norm_num [Fin.sum_univ_six, patternEquivFinSix, Pattern.b, Pattern.c, Pattern.d]

/-- The east-face normalized height is centred under the both-zero-winding
law. -/
theorem twoTorusEastHeight_mean :
    (∫ ω : ZeroWindingEnvironment 2, twoTorusEastHeight ω.1
      ∂zeroWindingMeasure 2) = 0 := by
  have h := integral_twoTorusHeightTriple (fun b _c _d => (b : ℝ))
  norm_num at h
  exact h

/-- The north-face normalized height is centred under the both-zero-winding
law. -/
theorem twoTorusNorthHeight_mean :
    (∫ ω : ZeroWindingEnvironment 2, twoTorusNorthHeight ω.1
      ∂zeroWindingMeasure 2) = 0 := by
  have h := integral_twoTorusHeightTriple (fun _b c _d => (c : ℝ))
  norm_num at h
  exact h

/-- The diagonal-face normalized height is centred under the
both-zero-winding law. -/
theorem twoTorusDiagonalHeight_mean :
    (∫ ω : ZeroWindingEnvironment 2, twoTorusDiagonalHeight ω.1
      ∂zeroWindingMeasure 2) = 0 := by
  have h := integral_twoTorusHeightTriple (fun _b _c d => (d : ℝ))
  norm_num at h
  exact h

/-- The exact east/north second moment is nonzero: four of the six states have
product `1` and the two mixed-sign states have product `-1`. -/
theorem twoTorusEastNorth_moment :
    (∫ ω : ZeroWindingEnvironment 2,
      twoTorusEastHeight ω.1 * twoTorusNorthHeight ω.1
      ∂zeroWindingMeasure 2) = 1 / 3 := by
  have h := integral_twoTorusHeightTriple (fun b c _d => (b : ℝ) * (c : ℝ))
  norm_num at h
  exact h

/-- The exact east/diagonal second moment: only `pp2` and `mm2` contribute,
each with product `2`. -/
theorem twoTorusEastDiagonal_moment :
    (∫ ω : ZeroWindingEnvironment 2,
      twoTorusEastHeight ω.1 * twoTorusDiagonalHeight ω.1
      ∂zeroWindingMeasure 2) = 2 / 3 := by
  have h := integral_twoTorusHeightTriple (fun b _c d => (b : ℝ) * (d : ℝ))
  norm_num at h
  exact h

/-- The exact north/diagonal second moment: only `pp2` and `mm2` contribute,
each with product `2`. -/
theorem twoTorusNorthDiagonal_moment :
    (∫ ω : ZeroWindingEnvironment 2,
      twoTorusNorthHeight ω.1 * twoTorusDiagonalHeight ω.1
      ∂zeroWindingMeasure 2) = 2 / 3 := by
  have h := integral_twoTorusHeightTriple (fun _b c d => (c : ℝ) * (d : ℝ))
  norm_num at h
  exact h

/-- The centred covariance of the distinct east and north cylinder
observables, with the means retained explicitly in the statement. -/
theorem twoTorusEastNorth_covariance :
    (∫ ω : ZeroWindingEnvironment 2,
      (twoTorusEastHeight ω.1 -
        ∫ v : ZeroWindingEnvironment 2, twoTorusEastHeight v.1
          ∂zeroWindingMeasure 2) *
      (twoTorusNorthHeight ω.1 -
        ∫ v : ZeroWindingEnvironment 2, twoTorusNorthHeight v.1
          ∂zeroWindingMeasure 2)
      ∂zeroWindingMeasure 2) = 1 / 3 := by
  rw [twoTorusEastHeight_mean, twoTorusNorthHeight_mean]
  simpa only [sub_zero] using twoTorusEastNorth_moment

/-- The centred covariance of the distinct east and diagonal cylinder
observables, including the actual means rather than a raw-moment renaming. -/
theorem twoTorusEastDiagonal_covariance :
    (∫ ω : ZeroWindingEnvironment 2,
      (twoTorusEastHeight ω.1 -
        ∫ v : ZeroWindingEnvironment 2, twoTorusEastHeight v.1
          ∂zeroWindingMeasure 2) *
      (twoTorusDiagonalHeight ω.1 -
        ∫ v : ZeroWindingEnvironment 2, twoTorusDiagonalHeight v.1
          ∂zeroWindingMeasure 2)
      ∂zeroWindingMeasure 2) = 2 / 3 := by
  rw [twoTorusEastHeight_mean, twoTorusDiagonalHeight_mean]
  simpa only [sub_zero] using twoTorusEastDiagonal_moment

/-- The centred covariance of the distinct north and diagonal cylinder
observables, including the actual means rather than a raw-moment renaming. -/
theorem twoTorusNorthDiagonal_covariance :
    (∫ ω : ZeroWindingEnvironment 2,
      (twoTorusNorthHeight ω.1 -
        ∫ v : ZeroWindingEnvironment 2, twoTorusNorthHeight v.1
          ∂zeroWindingMeasure 2) *
      (twoTorusDiagonalHeight ω.1 -
        ∫ v : ZeroWindingEnvironment 2, twoTorusDiagonalHeight v.1
          ∂zeroWindingMeasure 2)
      ∂zeroWindingMeasure 2) = 2 / 3 := by
  rw [twoTorusNorthHeight_mean, twoTorusDiagonalHeight_mean]
  simpa only [sub_zero] using twoTorusNorthDiagonal_moment

end

end SquareIce.TorusLimit
