import SquareIce.SixVertexBothWindingConditionalReversal

/-!
# Horizontal-sector client for fixed-east conditional reversal

Every fixed-east fibre integral below is taken under the actual horizontal
zero-winding law with the balanced-indicator `Z6Vn` density.  The proved
weight bridge identifies it with the corresponding both-zero-winding fibre
integral.  The normalized conditional law, reversal, uncentred moment and
conditionally centred covariance therefore retain the exact horizontal and
balanced normalization rather than introducing a product or limiting law.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.Environment.Torus.SixVertexWindingDictionary
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.TorusLimit

noncomputable section

open Classical

/-- A separately named size-two horizontal-sector witness for this client. -/
noncomputable instance horizontalZeroWinding_two_nonempty_conditional_reversal_client :
    Nonempty (HorizontalZeroWindingEnvironment 2) := by
  simpa using horizontalZeroWindingPositiveEvenNonempty 0

/-- Fixed-east fibre integral under the horizontal law, with the literal
balanced-indicator `Z6Vn` weight selecting the both-zero-winding sector. -/
def twoTorusEastHorizontalFibreIntegral (a : ℤ) (F : ℤ → ℤ → ℝ) : ℝ :=
  ∫ ω : HorizontalZeroWindingEnvironment 2,
    bothWindingHorizontalWeight 2 ω *
      (if normalizedHeight (periodicLift ω.1) (1, 0) = a then
        F (normalizedHeight (periodicLift ω.1) (0, 1))
          (normalizedHeight (periodicLift ω.1) (1, 1))
      else 0) ∂horizontalZeroWindingMeasure 2

/-- Fixed-east conditional expectation under the normalized horizontal
`Z6Vn`-weighted law.  The denominator is the weighted mass of the same fibre. -/
def twoTorusEastHorizontalFibreExpectation (a : ℤ) (F : ℤ → ℤ → ℝ) : ℝ :=
  twoTorusEastHorizontalFibreIntegral a F /
    twoTorusEastHorizontalFibreIntegral a (fun _ _ => 1)

/-- The horizontal weighted fibre integral is exactly the both-zero-winding
fibre integral, by the actual balanced conditioning bridge. -/
theorem twoTorusEastHorizontalFibreIntegral_eq (a : ℤ) (F : ℤ → ℤ → ℝ) :
    twoTorusEastHorizontalFibreIntegral a F = twoTorusEastFibreIntegral a F := by
  unfold twoTorusEastHorizontalFibreIntegral twoTorusEastFibreIntegral
  exact integral_bothWindingHorizontalWeight 2 (by decide)
    (fun x => if normalizedHeight (periodicLift x) (1, 0) = a then
      F (normalizedHeight (periodicLift x) (0, 1))
        (normalizedHeight (periodicLift x) (1, 1)) else 0)

/-- Consequently the horizontal weighted and both-zero-winding normalized
fibre expectations are identical for every east value and test function. -/
theorem twoTorusEastHorizontalFibreExpectation_eq (a : ℤ) (F : ℤ → ℤ → ℝ) :
    twoTorusEastHorizontalFibreExpectation a F =
      twoTorusEastFibreExpectation a F := by
  unfold twoTorusEastHorizontalFibreExpectation twoTorusEastFibreExpectation
  rw [twoTorusEastHorizontalFibreIntegral_eq,
    twoTorusEastHorizontalFibreIntegral_eq]

/-- The horizontally weighted east-one fibre has mass `1/2`. -/
theorem twoTorusEastHorizontalFibreIntegral_one_mass :
    twoTorusEastHorizontalFibreIntegral 1 (fun _ _ => (1 : ℝ)) = 1 / 2 := by
  rw [twoTorusEastHorizontalFibreIntegral_eq, twoTorusEastFibreIntegral_one_mass]

/-- The three-state fixed-east conditional cylinder law, expressed entirely
with the horizontal measure and its literal normalized `Z6Vn` weight. -/
theorem twoTorusEastHorizontalFibreExpectation_one (F : ℤ → ℤ → ℝ) :
    twoTorusEastHorizontalFibreExpectation 1 F =
      (F 1 0 + F 1 2 + F (-1) 0) / 3 := by
  rw [twoTorusEastHorizontalFibreExpectation_eq, twoTorusEastFibreExpectation_one]

/-- Horizontal-law reversal on the two opposite fixed-east fibres. -/
theorem twoTorusEastHorizontalFibreExpectation_reversal (F : ℤ → ℤ → ℝ) :
    twoTorusEastHorizontalFibreExpectation (-1) F =
      twoTorusEastHorizontalFibreExpectation 1 (fun c d => F (-c) (-d)) := by
  rw [twoTorusEastHorizontalFibreExpectation_eq,
    twoTorusEastHorizontalFibreExpectation_eq]
  exact twoTorusEastFibreExpectation_reversal F

/-- The concrete north/diagonal event `(1,2)` has conditional probability
`1/3` on the east-one fibre under the horizontal weighted law. -/
theorem twoTorusEastHorizontalFibre_pp2_probability :
    twoTorusEastHorizontalFibreExpectation 1 (fun c d =>
      if c = 1 ∧ d = 2 then (1 : ℝ) else 0) = 1 / 3 := by
  rw [twoTorusEastHorizontalFibreExpectation_one]
  norm_num

/-- The uncentred north/diagonal conditional cross moment remains `2/3` under
the horizontal `Z6Vn`-weighted law. -/
theorem twoTorusEastHorizontalFibre_uncentred_cross_moment_one :
    twoTorusEastHorizontalFibreExpectation 1
      (fun c d => (c : ℝ) * (d : ℝ)) = 2 / 3 := by
  rw [twoTorusEastHorizontalFibreExpectation_eq]
  exact twoTorusEastFibre_uncentred_cross_moment_one

/-- The horizontal fixed-east covariance about the two actual horizontal
conditional means is `4/9`, distinct from the uncentred moment above. -/
theorem twoTorusEastHorizontalFibre_centred_cross_covariance_one :
    twoTorusEastHorizontalFibreExpectation 1 (fun c d =>
      ((c : ℝ) - twoTorusEastHorizontalFibreExpectation 1
        (fun c _d => (c : ℝ))) *
      ((d : ℝ) - twoTorusEastHorizontalFibreExpectation 1
        (fun _c d => (d : ℝ)))) = 4 / 9 := by
  simp only [twoTorusEastHorizontalFibreExpectation_eq]
  exact twoTorusEastFibre_centred_cross_covariance_one

end

end SquareIce.TorusLimit
