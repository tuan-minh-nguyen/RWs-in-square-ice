import SquareIce.SixVertexBothWindingConditionalCovariance

/-!
# Conditional laws on the three fixed-diagonal fibres

On the uniform both-zero-winding two-torus, the diagonal normalized height has
three nonempty fibres. The fibres at `2` and `-2` are singletons, of mass
`1/6`, while the fibre at `0` consists of four east/north patterns and has mass
`2/3`. This module normalizes each fibre and evaluates its complete law.

The zero-diagonal conditional law is genuinely different from the fixed-east
fibre law: east and north range over all four sign pairs and their arbitrary
product expectations factor. This is a proved finite conditional product law,
not an independence hypothesis. It is not asserted on the original
unconditioned law, for arbitrary regions, or in any torus limit.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.Environment.Torus.SixVertexWindingDictionary
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.TorusLimit

noncomputable section

open Classical

/-- Unnormalized expectation on the fibre where the diagonal normalized height
has the prescribed integer value. The east and north coordinates remain
uncentred and arbitrary real test functions are allowed. -/
def twoTorusDiagonalFibreIntegral (a : ℤ) (F : ℤ → ℤ → ℝ) : ℝ :=
  ∫ ω : ZeroWindingEnvironment 2,
    (if normalizedHeight (periodicLift ω.1) (1, 1) = a then
      F (normalizedHeight (periodicLift ω.1) (1, 0))
        (normalizedHeight (periodicLift ω.1) (0, 1))
    else 0) ∂zeroWindingMeasure 2

/-- Conditional expectation on a fixed-diagonal fibre, normalized by the
integral of one on that same fibre. The three nonempty denominators are
computed below; no convention for an empty fibre is used in the results. -/
def twoTorusDiagonalFibreExpectation (a : ℤ) (F : ℤ → ℤ → ℝ) : ℝ :=
  twoTorusDiagonalFibreIntegral a F / twoTorusDiagonalFibreIntegral a (fun _ _ => 1)

/-- On diagonal height `2`, only the pattern `(b,c,d)=(1,1,2)` contributes. -/
theorem twoTorusDiagonalFibreIntegral_two (F : ℤ → ℤ → ℝ) :
    twoTorusDiagonalFibreIntegral 2 F = F 1 1 / 6 := by
  unfold twoTorusDiagonalFibreIntegral
  have h := integral_twoTorusHeightTriple
    (fun b c d => if d = 2 then F b c else 0)
  norm_num at h
  exact h

/-- On diagonal height `0`, exactly the four flat-diagonal patterns
contribute, including both mixed east/north signs. -/
theorem twoTorusDiagonalFibreIntegral_zero (F : ℤ → ℤ → ℝ) :
    twoTorusDiagonalFibreIntegral 0 F =
      (F 1 1 + F (-1) (-1) + F 1 (-1) + F (-1) 1) / 6 := by
  unfold twoTorusDiagonalFibreIntegral
  have h := integral_twoTorusHeightTriple
    (fun b c d => if d = 0 then F b c else 0)
  norm_num at h
  exact h

/-- On diagonal height `-2`, only `(b,c,d)=(-1,-1,-2)` contributes. -/
theorem twoTorusDiagonalFibreIntegral_neg_two (F : ℤ → ℤ → ℝ) :
    twoTorusDiagonalFibreIntegral (-2) F = F (-1) (-1) / 6 := by
  unfold twoTorusDiagonalFibreIntegral
  have h := integral_twoTorusHeightTriple
    (fun b c d => if d = -2 then F b c else 0)
  norm_num at h
  exact h

/-- The upper singleton diagonal fibre has actual probability `1/6`. -/
theorem twoTorusDiagonalFibreIntegral_two_mass :
    twoTorusDiagonalFibreIntegral 2 (fun _ _ => (1 : ℝ)) = 1 / 6 := by
  rw [twoTorusDiagonalFibreIntegral_two]

/-- The four-state zero-diagonal fibre has actual probability `2/3`. -/
theorem twoTorusDiagonalFibreIntegral_zero_mass :
    twoTorusDiagonalFibreIntegral 0 (fun _ _ => (1 : ℝ)) = 2 / 3 := by
  rw [twoTorusDiagonalFibreIntegral_zero]
  norm_num

/-- The lower singleton diagonal fibre has actual probability `1/6`. -/
theorem twoTorusDiagonalFibreIntegral_neg_two_mass :
    twoTorusDiagonalFibreIntegral (-2) (fun _ _ => (1 : ℝ)) = 1 / 6 := by
  rw [twoTorusDiagonalFibreIntegral_neg_two]

/-- The normalized diagonal-two law is the point mass at east/north `(1,1)`. -/
theorem twoTorusDiagonalFibreExpectation_two (F : ℤ → ℤ → ℝ) :
    twoTorusDiagonalFibreExpectation 2 F = F 1 1 := by
  unfold twoTorusDiagonalFibreExpectation
  rw [twoTorusDiagonalFibreIntegral_two, twoTorusDiagonalFibreIntegral_two_mass]
  ring

/-- The normalized zero-diagonal law gives each of the four east/north sign
patterns weight `1/4`. -/
theorem twoTorusDiagonalFibreExpectation_zero (F : ℤ → ℤ → ℝ) :
    twoTorusDiagonalFibreExpectation 0 F =
      (F 1 1 + F (-1) (-1) + F 1 (-1) + F (-1) 1) / 4 := by
  unfold twoTorusDiagonalFibreExpectation
  rw [twoTorusDiagonalFibreIntegral_zero, twoTorusDiagonalFibreIntegral_zero_mass]
  ring

/-- The normalized diagonal-minus-two law is the point mass at `(-1,-1)`. -/
theorem twoTorusDiagonalFibreExpectation_neg_two (F : ℤ → ℤ → ℝ) :
    twoTorusDiagonalFibreExpectation (-2) F = F (-1) (-1) := by
  unfold twoTorusDiagonalFibreExpectation
  rw [twoTorusDiagonalFibreIntegral_neg_two,
    twoTorusDiagonalFibreIntegral_neg_two_mass]
  ring

/-- Diagonal reversal on the four-state fibre: global negation of east and
north leaves its normalized law invariant. -/
theorem twoTorusDiagonalFibreExpectation_zero_reversal (F : ℤ → ℤ → ℝ) :
    twoTorusDiagonalFibreExpectation 0 F =
      twoTorusDiagonalFibreExpectation 0 (fun b c => F (-b) (-c)) := by
  rw [twoTorusDiagonalFibreExpectation_zero,
    twoTorusDiagonalFibreExpectation_zero]
  norm_num
  ring

/-- The two singleton diagonal laws are exchanged by global reversal. -/
theorem twoTorusDiagonalFibreExpectation_neg_two_reversal (F : ℤ → ℤ → ℝ) :
    twoTorusDiagonalFibreExpectation (-2) F =
      twoTorusDiagonalFibreExpectation 2 (fun b c => F (-b) (-c)) := by
  rw [twoTorusDiagonalFibreExpectation_neg_two,
    twoTorusDiagonalFibreExpectation_two]

/-- Complete iterated-conditioning tower on the three diagonal fibres. The
actual masses `1/6`, `2/3`, `1/6` multiply the normalized fibre expectations;
all six states are retained. -/
theorem integral_twoTorusHeightTriple_eq_diagonalFibreExpectations
    (G : ℤ → ℤ → ℤ → ℝ) :
    (∫ ω : ZeroWindingEnvironment 2,
      G (normalizedHeight (periodicLift ω.1) (1, 0))
        (normalizedHeight (periodicLift ω.1) (0, 1))
        (normalizedHeight (periodicLift ω.1) (1, 1))
      ∂zeroWindingMeasure 2) =
      (1 / 6 : ℝ) * twoTorusDiagonalFibreExpectation 2 (fun b c => G b c 2) +
      (2 / 3 : ℝ) * twoTorusDiagonalFibreExpectation 0 (fun b c => G b c 0) +
      (1 / 6 : ℝ) * twoTorusDiagonalFibreExpectation (-2) (fun b c => G b c (-2)) := by
  rw [integral_twoTorusHeightTriple,
    twoTorusDiagonalFibreExpectation_two,
    twoTorusDiagonalFibreExpectation_zero,
    twoTorusDiagonalFibreExpectation_neg_two]
  ring

/-- **Proved conditional product law on the zero-diagonal fibre.** For every
pair of real test functions, the conditional joint expectation factors into
the two actual conditional marginal expectations. The proof enumerates all
four sign pairs; independence is not a premise. -/
theorem twoTorusDiagonalFibreExpectation_zero_mul (f g : ℤ → ℝ) :
    twoTorusDiagonalFibreExpectation 0 (fun b c => f b * g c) =
      twoTorusDiagonalFibreExpectation 0 (fun b _c => f b) *
        twoTorusDiagonalFibreExpectation 0 (fun _b c => g c) := by
  rw [twoTorusDiagonalFibreExpectation_zero,
    twoTorusDiagonalFibreExpectation_zero,
    twoTorusDiagonalFibreExpectation_zero]
  ring

/-- The conditional east mean on the zero-diagonal fibre vanishes. -/
theorem twoTorusDiagonalFibreExpectation_zero_east_mean :
    twoTorusDiagonalFibreExpectation 0 (fun b _c => (b : ℝ)) = 0 := by
  rw [twoTorusDiagonalFibreExpectation_zero]
  norm_num

/-- The conditional north mean on the zero-diagonal fibre vanishes. -/
theorem twoTorusDiagonalFibreExpectation_zero_north_mean :
    twoTorusDiagonalFibreExpectation 0 (fun _b c => (c : ℝ)) = 0 := by
  rw [twoTorusDiagonalFibreExpectation_zero]
  norm_num

/-- The joint east/north second moment is zero on this fibre, although the
unconditioned joint second moment is not zero. -/
theorem twoTorusDiagonalFibreExpectation_zero_eastNorth_moment :
    twoTorusDiagonalFibreExpectation 0 (fun b c => (b : ℝ) * (c : ℝ)) = 0 := by
  rw [twoTorusDiagonalFibreExpectation_zero]
  norm_num

/-- A nonzero conditional second moment: the sum of the east and north squares
is identically `2` on the zero-diagonal fibre. -/
theorem twoTorusDiagonalFibreExpectation_zero_sumSquares :
    twoTorusDiagonalFibreExpectation 0
      (fun b c => (b : ℝ) ^ 2 + (c : ℝ) ^ 2) = 2 := by
  rw [twoTorusDiagonalFibreExpectation_zero]
  norm_num

end

end SquareIce.TorusLimit
