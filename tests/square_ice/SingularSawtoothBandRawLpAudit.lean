import SquareIce.Analysis.SingularSawtoothBandRawLp

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal
open Filter MeasureTheory Set
open Complex

namespace DiscreteMikhlin

#check @DiscreteMikhlin.periodicKernel_smoothSawtoothBand_zero
#print axioms DiscreteMikhlin.periodicKernel_smoothSawtoothBand_zero
#check @DiscreteMikhlin.tsum_norm_periodicKernel_smoothSawtoothBand_le
#print axioms DiscreteMikhlin.tsum_norm_periodicKernel_smoothSawtoothBand_le
#check @DiscreteMikhlin.smoothSawtoothBandConvolution
#print axioms DiscreteMikhlin.smoothSawtoothBandConvolution
#check @DiscreteMikhlin.smoothSawtoothBandOperator
#print axioms DiscreteMikhlin.smoothSawtoothBandOperator
#check @DiscreteMikhlin.smoothSawtoothBandOperator_apply
#print axioms DiscreteMikhlin.smoothSawtoothBandOperator_apply
#check @DiscreteMikhlin.norm_smoothSawtoothBandOperator_le
#print axioms DiscreteMikhlin.norm_smoothSawtoothBandOperator_le
#check @DiscreteMikhlin.norm_smoothSawtoothBandOperator_apply_le
#print axioms DiscreteMikhlin.norm_smoothSawtoothBandOperator_apply_le
#check @DiscreteMikhlin.hasStrongType_smoothSawtoothBandConvolution
#print axioms DiscreteMikhlin.hasStrongType_smoothSawtoothBandConvolution

/-- Direct client: the explicit operator bound at `L²`, with no package-level
or aggregate-only premises. -/
example : ‖smoothSawtoothBandOperator 2‖ ≤ 9 * Real.pi / 2 :=
  norm_smoothSawtoothBandOperator_le 2

/-- Direct client at the genuinely infinite exponent. -/
example (v : Lp ℂ ∞ (Measure.count : Measure ℤ)) :
    ‖smoothSawtoothBandOperator ∞ v‖ ≤ (9 * Real.pi / 2) * ‖v‖ :=
  norm_smoothSawtoothBandOperator_apply_le ∞ v

/-- Direct client at `L¹`, in the raw `HasStrongType` interface. -/
example : HasStrongType smoothSawtoothBandConvolution 1 1 Measure.count Measure.count
    (ENNReal.ofReal (9 * Real.pi / 2)) :=
  hasStrongType_smoothSawtoothBandConvolution 1

/-- The pointwise formula uses exactly `K (n - m) * v m`, including `n = m`. -/
example (v : Lp ℂ 2 (Measure.count : Measure ℤ)) (n : ℤ) :
    smoothSawtoothBandOperator 2 v n =
      ∑' m : ℤ, periodicKernel smoothSawtoothBand (n - m) * v m := by
  rw [smoothSawtoothBandOperator_apply]
  rfl

/-- The zero mode is not silently replaced by an arbitrary cutoff value. -/
example : periodicKernel smoothSawtoothBand 0 = 0 ∧
    (∑' n : ℤ, ‖periodicKernel smoothSawtoothBand n‖) ≤ 9 * Real.pi / 2 :=
  ⟨periodicKernel_smoothSawtoothBand_zero,
    tsum_norm_periodicKernel_smoothSawtoothBand_le⟩

end DiscreteMikhlin
