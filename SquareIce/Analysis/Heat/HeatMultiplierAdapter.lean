import SquareIce.Analysis.Heat.HeatMultiplier
import SquareIce.Analysis.Heat.BesselNormalization

/-!
# Consumption of the Bessel normalization by the integrated heat estimates

Only order monotonicity, the central-value Fourier identity, and the
convolution-square identity remain as hypotheses below.  They are deliberately
not asserted here.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveHeat

noncomputable section

lemma summable_productKernel_classicalWalkKernel (s : ℝ) :
    Summable (productKernel (classicalWalkKernel s)) :=
  summable_productKernel (summable_classicalWalkKernel s)

/-- Exact mass of the actual two-dimensional product kernel. -/
theorem tsum_productKernel_classicalWalkKernel (s : ℝ) :
    ∑' z : ℤ × ℤ, productKernel (classicalWalkKernel s) z = 1 := by
  unfold productKernel
  rw [← tsum_mul_tsum_of_summable_norm (summable_classicalWalkKernel s).norm
    (summable_classicalWalkKernel s).norm]
  rw [tsum_classicalWalkKernel]
  norm_num

/-- The exact total-variation identity, now with every premise except order
monotonicity proved for the actual Bessel walk. -/
theorem tsum_abs_product_difference_direction_classicalWalkKernel
    {s : ℝ} (hs : 0 ≤ s)
    (hmono : ∀ n : ℕ, classicalWalkKernel s ((n : ℤ) + 1) ≤ classicalWalkKernel s (n : ℤ))
    (a : CardinalDirection) :
    (∑' z : ℤ × ℤ, |difference (directionVector a)
      (productKernel (classicalWalkKernel s)) z|) = 2 * classicalWalkKernel s 0 :=
  tsum_abs_product_difference_direction (summable_classicalWalkKernel s)
    (classicalWalkKernel_neg s) hmono (classicalWalkKernel_nonneg hs)
    (tsum_classicalWalkKernel s) a

/-- Instantiation of the integrated first-difference bound.  The two named
hypotheses are precisely the remaining monotonicity and center identities. -/
theorem tsum_abs_product_difference_direction_le_classicalWalkKernel
    {s : ℝ} (hs : 0 ≤ s)
    (hmono : ∀ n : ℕ, classicalWalkKernel s ((n : ℤ) + 1) ≤ classicalWalkKernel s (n : ℤ))
    (hcenter : classicalWalkKernel s 0 = returnAmplitude s)
    (a : CardinalDirection) :
    (∑' z : ℤ × ℤ, |difference (directionVector a)
      (productKernel (classicalWalkKernel s)) z|) ≤ 4 / √(1 + s) :=
  tsum_abs_product_difference_direction_le hs (summable_classicalWalkKernel s)
    (classicalWalkKernel_neg s) hmono (classicalWalkKernel_nonneg hs)
    (tsum_classicalWalkKernel s) hcenter a

/-- Instantiation of the integrated second-difference bound.  Besides order
monotonicity and the center identity, `hP` is the exact half-time
convolution-square identity left open in the source development. -/
theorem summable_and_tsum_abs_double_product_difference_le_classicalWalkKernel
    {s : ℝ} (hs : 0 ≤ s) {P : (ℤ × ℤ) → ℝ}
    (hP : P = discreteConv (productKernel (classicalWalkKernel (s / 2)))
      (productKernel (classicalWalkKernel (s / 2))))
    (hmono : ∀ n : ℕ, classicalWalkKernel (s / 2) ((n : ℤ) + 1) ≤
      classicalWalkKernel (s / 2) (n : ℤ))
    (hcenter : classicalWalkKernel (s / 2) 0 = returnAmplitude (s / 2))
    (a b : CardinalDirection) :
    Summable (fun z => |difference (directionVector b)
        (difference (directionVector a) P) z|) ∧
      (∑' z : ℤ × ℤ, |difference (directionVector b)
        (difference (directionVector a) P) z|) ≤ 32 / (1 + s) := by
  exact summable_and_tsum_abs_double_product_difference_le hs hP
    (summable_classicalWalkKernel (s / 2)) (classicalWalkKernel_neg (s / 2)) hmono
    (classicalWalkKernel_nonneg (by positivity)) (tsum_classicalWalkKernel (s / 2)) hcenter a b

end
end MassiveHeat
end SquareIce
