/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeCelmass2N2xiBridge
import SquareIce.Components.NativeNormalizedOmittedL2TailClient

/-!
# Nonzero native client of the complexified `celmass2` tail vocabulary

The existing sixteen-environment square-ice orbit has a native normalized
increment of exact second moment `3/4`.  We transport that value through the
same isometric complexification used for the three omitted faces.  This is a
native non-vacuity check for the new scalar bridge, not a torus-limit model for
`hN2`, a changing-cell estimate, or a QIP input.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client

open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.FiniteOrbitExample
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi

noncomputable section

/-- The exact native orbit second moment is unchanged by complexification. -/
theorem complexified_nativeIncrement_norm_sq :
    ‖complexifyLp (normalizedIncrementLp actualBand seed)‖ ^ 2 = 3 / 4 := by
  rw [norm_complexifyLp]
  exact ProtectiveTail.NativeOmittedL2.Client.norm_normalizedIncrementLp_actualBand_sq

/-- The actual complexified native representative is nonzero. -/
theorem complexified_nativeIncrement_ne_zero :
    complexifyLp (normalizedIncrementLp actualBand seed) ≠ 0 := by
  intro hzero
  have hs := complexified_nativeIncrement_norm_sq
  rw [hzero] at hs
  norm_num at hs

/-- Its representative is the complexification of the literal one-copy native
normalized increment almost everywhere, with no renamed surrogate field. -/
theorem coeFn_complexified_nativeIncrement :
    complexifyLp (normalizedIncrementLp actualBand seed) =ᵐ[model.π]
      fun ω => (normalizedIncrement actualBand seed ω : ℂ) := by
  filter_upwards [coeFn_complexifyLp (normalizedIncrementLp actualBand seed),
    coeFn_normalizedIncrementLp actualBand seed] with ω hcomplex hn
  rw [hcomplex, hn]

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client

#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client.complexified_nativeIncrement_norm_sq
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client.complexified_nativeIncrement_ne_zero
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client.coeFn_complexified_nativeIncrement

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client.complexified_nativeIncrement_norm_sq
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client.complexified_nativeIncrement_ne_zero
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client.coeFn_complexified_nativeIncrement
