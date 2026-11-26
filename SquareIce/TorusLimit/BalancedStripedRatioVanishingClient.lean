import SquareIce.TorusLimit.BalancedStripedRatioVanishing
import SquareIce.TorusLimit.BalancedMaximalWindingComplementClient

/-!
# Finite clients for the vanishing striped-ratio bound

The size-two striped ratio is still the exact value `2/5`.  At size four the
new independent checkerboard-face construction already supplies sixteen
both-zero-winding configurations.  This is a lower bound, not an exact finite
enumeration.  These finite checks do not alter the asymptotic conclusion for
the old striped lower bound and do not estimate the full complement.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

noncomputable section

/-- The new named ratio agrees with the sharp Wave-95 size-two value. -/
theorem twoTorus_stripedWindingRatio : stripedWindingRatio 1 = 2 / 5 := by
  exact twoTorus_maximalWindingRatio

/-- Independent even--even face reversals supply at least sixteen actual
both-zero-winding four-torus configurations. -/
theorem fourTorus_sixteen_le_card_zeroWinding :
    16 ≤ Fintype.card (ZeroWindingEnvironment 4) := by
  have h := two_pow_sq_le_card_zeroWinding 2
  norm_num at h ⊢
  exact h

/-- The simple exponential majorant at `m=3` evaluates to `1/4`. -/
theorem sixTorus_stripedWindingRatio_le_quarter :
    stripedWindingRatio 3 ≤ 1 / 4 := by
  have h := stripedWindingRatio_le_two_mul_half_pow 3 (by omega)
  norm_num at h ⊢
  exact h

end

end SquareIce.TorusLimit
