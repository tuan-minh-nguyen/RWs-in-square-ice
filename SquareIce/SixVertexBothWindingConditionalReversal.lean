import SquareIce.SixVertexBothWindingTwoPointCovariance

/-!
# Fixed-east conditional cylinders and reversal on the two-torus

The three non-base normalized heights have six exact patterns on the
both-zero-winding two-torus.  Fixing the east height to `1` leaves the three
north/diagonal patterns `(1,0)`, `(1,2)` and `(-1,0)`.  Fixing it to `-1`
leaves their global negations.  This module normalizes each fibre by its own
mass and records the resulting reversal identity for every real test function.

The fixed-east uncentred north/diagonal product has conditional mean `2/3`,
whereas its covariance about the two *conditional* means is `4/9`.  This is a
finite fixed-position computation, distinct from the three unconditionally
centred covariances proved in the imported module.  No torus limit,
full-plane Gibbs law, independence or spatial covariance conclusion is made.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.Environment.Torus.SixVertexWindingDictionary
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.TorusLimit

noncomputable section

open Classical

/-- Unnormalized expectation on the fibre where the east normalized height
has the prescribed integer value.  The north and diagonal coordinates remain
uncentred and arbitrary real test functions are allowed. -/
def twoTorusEastFibreIntegral (a : ℤ) (F : ℤ → ℤ → ℝ) : ℝ :=
  ∫ ω : ZeroWindingEnvironment 2,
    (if normalizedHeight (periodicLift ω.1) (1, 0) = a then
      F (normalizedHeight (periodicLift ω.1) (0, 1))
        (normalizedHeight (periodicLift ω.1) (1, 1))
    else 0) ∂zeroWindingMeasure 2

/-- Conditional expectation on a fixed-east fibre, defined as the fibre
integral divided by the integral of the constant one on that same fibre.  The
denominator is evaluated explicitly in the two nonzero fibres below. -/
def twoTorusEastFibreExpectation (a : ℤ) (F : ℤ → ℤ → ℝ) : ℝ :=
  twoTorusEastFibreIntegral a F / twoTorusEastFibreIntegral a (fun _ _ => 1)

/-- On east height `1`, exactly `pp0`, `pp2` and `pm0` contribute. -/
theorem twoTorusEastFibreIntegral_one (F : ℤ → ℤ → ℝ) :
    twoTorusEastFibreIntegral 1 F =
      (F 1 0 + F 1 2 + F (-1) 0) / 6 := by
  unfold twoTorusEastFibreIntegral
  have h := integral_twoTorusHeightTriple
    (fun b c d => if b = 1 then F c d else 0)
  norm_num at h
  exact h

/-- On east height `-1`, exactly `mm0`, `mm2` and `mp0` contribute. -/
theorem twoTorusEastFibreIntegral_neg_one (F : ℤ → ℤ → ℝ) :
    twoTorusEastFibreIntegral (-1) F =
      (F (-1) 0 + F (-1) (-2) + F 1 0) / 6 := by
  unfold twoTorusEastFibreIntegral
  have h := integral_twoTorusHeightTriple
    (fun b c d => if b = -1 then F c d else 0)
  norm_num at h
  exact h

/-- The east-height-one fibre has mass `1/2`. -/
theorem twoTorusEastFibreIntegral_one_mass :
    twoTorusEastFibreIntegral 1 (fun _ _ => (1 : ℝ)) = 1 / 2 := by
  rw [twoTorusEastFibreIntegral_one]
  norm_num

/-- The east-height-minus-one fibre has the same mass `1/2`. -/
theorem twoTorusEastFibreIntegral_neg_one_mass :
    twoTorusEastFibreIntegral (-1) (fun _ _ => (1 : ℝ)) = 1 / 2 := by
  rw [twoTorusEastFibreIntegral_neg_one]
  norm_num

/-- The normalized east-one conditional cylinder law: each of the three
remaining patterns has weight `1/3`. -/
theorem twoTorusEastFibreExpectation_one (F : ℤ → ℤ → ℝ) :
    twoTorusEastFibreExpectation 1 F =
      (F 1 0 + F 1 2 + F (-1) 0) / 3 := by
  unfold twoTorusEastFibreExpectation
  rw [twoTorusEastFibreIntegral_one, twoTorusEastFibreIntegral_one_mass]
  ring

/-- Fixed-position reversal: the east-minus-one conditional law of `(c,d)` is
the east-one conditional law of `(-c,-d)`. -/
theorem twoTorusEastFibreExpectation_reversal (F : ℤ → ℤ → ℝ) :
    twoTorusEastFibreExpectation (-1) F =
      twoTorusEastFibreExpectation 1 (fun c d => F (-c) (-d)) := by
  unfold twoTorusEastFibreExpectation
  rw [twoTorusEastFibreIntegral_neg_one,
    twoTorusEastFibreIntegral_neg_one_mass,
    twoTorusEastFibreIntegral_one, twoTorusEastFibreIntegral_one_mass]
  norm_num

/-- The uncentred north height has fixed-east conditional mean `1/3`. -/
theorem twoTorusEastFibre_north_mean_one :
    twoTorusEastFibreExpectation 1 (fun c _d => (c : ℝ)) = 1 / 3 := by
  rw [twoTorusEastFibreExpectation_one]
  norm_num

/-- The uncentred diagonal height has fixed-east conditional mean `2/3`. -/
theorem twoTorusEastFibre_diagonal_mean_one :
    twoTorusEastFibreExpectation 1 (fun _c d => (d : ℝ)) = 2 / 3 := by
  rw [twoTorusEastFibreExpectation_one]
  norm_num

/-- The uncentred conditional north/diagonal cross moment is `2/3`. -/
theorem twoTorusEastFibre_uncentred_cross_moment_one :
    twoTorusEastFibreExpectation 1
      (fun c d => (c : ℝ) * (d : ℝ)) = 2 / 3 := by
  rw [twoTorusEastFibreExpectation_one]
  norm_num

/-- Centring by the actual fixed-east conditional means, rather than by the
unconditional means, gives the nonzero conditional covariance `4/9`. -/
theorem twoTorusEastFibre_centred_cross_covariance_one :
    twoTorusEastFibreExpectation 1 (fun c d =>
      ((c : ℝ) - twoTorusEastFibreExpectation 1 (fun c _d => (c : ℝ))) *
      ((d : ℝ) - twoTorusEastFibreExpectation 1 (fun _c d => (d : ℝ)))) =
        4 / 9 := by
  rw [twoTorusEastFibre_north_mean_one, twoTorusEastFibre_diagonal_mean_one,
    twoTorusEastFibreExpectation_one]
  norm_num

end

end SquareIce.TorusLimit
