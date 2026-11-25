import SquareIce.Analysis.SingularSawtoothBand

open scoped BigOperators Topology Real ComplexConjugate ContDiff
open Filter MeasureTheory Set
open Complex

namespace DiscreteMikhlin

#check @DiscreteMikhlin.smoothSawtoothBand
#print axioms DiscreteMikhlin.smoothSawtoothBand
#check @DiscreteMikhlin.smoothSawtoothBandD1
#print axioms DiscreteMikhlin.smoothSawtoothBandD1
#check @DiscreteMikhlin.smoothSawtoothBandD2
#print axioms DiscreteMikhlin.smoothSawtoothBandD2
#check @DiscreteMikhlin.hasDerivAt_smoothSawtoothBand
#print axioms DiscreteMikhlin.hasDerivAt_smoothSawtoothBand
#check @DiscreteMikhlin.hasDerivAt_smoothSawtoothBandD1
#print axioms DiscreteMikhlin.hasDerivAt_smoothSawtoothBandD1
#check @DiscreteMikhlin.continuous_smoothSawtoothBandD2
#print axioms DiscreteMikhlin.continuous_smoothSawtoothBandD2
#check @DiscreteMikhlin.norm_smoothSawtoothBandD2_le
#print axioms DiscreteMikhlin.norm_smoothSawtoothBandD2_le
#check @DiscreteMikhlin.norm_periodicKernel_smoothSawtoothBand_le
#print axioms DiscreteMikhlin.norm_periodicKernel_smoothSawtoothBand_le
#check @DiscreteMikhlin.summable_periodicKernel_smoothSawtoothBand
#print axioms DiscreteMikhlin.summable_periodicKernel_smoothSawtoothBand
#check @DiscreteMikhlin.smoothSawtoothBand_one_quarter_ne_zero
#print axioms DiscreteMikhlin.smoothSawtoothBand_one_quarter_ne_zero

/-- Direct client at the first nonzero frequency. -/
example : ‖periodicKernel smoothSawtoothBand 1‖ ≤
    (54 * Real.pi) / (2 * Real.pi * |((1 : ℤ) : ℝ)|) ^ 2 :=
  norm_periodicKernel_smoothSawtoothBand_le (n := 1) (by norm_num)

/-- The summable band is genuinely nonzero, not a zero-symbol convention. -/
example : Summable (periodicKernel smoothSawtoothBand) ∧
    smoothSawtoothBand (1 / 4 : ℝ) ≠ 0 :=
  ⟨summable_periodicKernel_smoothSawtoothBand,
    smoothSawtoothBand_one_quarter_ne_zero⟩

end DiscreteMikhlin
