import SquareIce.Analysis.HeatMultiplier
import SquareIce.Analysis.ModifiedBesselOrder

namespace SquareIce.MassiveHeat

/-- The new result is definitionally the one-dimensional monotonicity premise
used by all four product-kernel first-difference estimates. -/
example {s : ℝ} (hs : 0 ≤ s) :
    ∀ n : ℕ, classicalWalkKernel s ((n : ℤ) + 1) ≤ classicalWalkKernel s (n : ℤ) :=
  classicalWalkKernel_succ_le_nat hs

#check tsum_product_diffs_same_le_four
#print axioms classicalWalkKernel_succ_le_nat

end SquareIce.MassiveHeat
