/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeCelmass2N4Bridge
import SquareIce.Components.NativeNormalizedOmittedL4TailClient

/-!
# Nonzero native client of the `L⁴` omitted-tail bridge

The existing sixteen-environment square-ice orbit has a literal native
normalized increment of fourth moment `3/4`.  Complexification preserves its
`L⁴` norm exactly, so the new bridge scalar type is inhabited by a nonzero
actual native element.  This is not an instance of the crossing-arm interface,
a changing-cell cutoff dictionary, an `hN4` proof, or a full-plane model.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.Client

open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open SquareIce.FiniteOrbitExample
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4

noncomputable section

local instance nativeCelmass2N4ClientFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) :=
  ⟨by norm_num⟩

/-- The exact native orbit fourth moment is unchanged by complexification. -/
theorem complexified_nativeIncrementLp4_norm_pow_four :
    ‖complexifyLp4 (normalizedIncrementLp4 actualBand seed)‖ ^ 4 = 3 / 4 := by
  rw [norm_complexifyLp4]
  exact ProtectiveTail.NativeOmittedL4.Client.norm_normalizedIncrementLp4_actualBand_pow_four

/-- The actual complexified native `L⁴` element is nonzero. -/
theorem complexified_nativeIncrementLp4_ne_zero :
    complexifyLp4 (normalizedIncrementLp4 actualBand seed) ≠ 0 := by
  intro hzero
  have hs := complexified_nativeIncrementLp4_norm_pow_four
  rw [hzero] at hs
  norm_num at hs

/-- Its representative is the complexification of the literal one-copy native
normalized increment almost everywhere, not a surrogate stationary field. -/
theorem coeFn_complexified_nativeIncrementLp4 :
    complexifyLp4 (normalizedIncrementLp4 actualBand seed) =ᵐ[model.π]
      fun ω => (normalizedIncrement actualBand seed ω : ℂ) := by
  filter_upwards [coeFn_complexifyLp4 (normalizedIncrementLp4 actualBand seed),
    coeFn_normalizedIncrementLp4 actualBand seed] with ω hcomplex hn
  rw [hcomplex, hn]

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.Client

#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.Client.complexified_nativeIncrementLp4_norm_pow_four
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.Client.complexified_nativeIncrementLp4_ne_zero
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.Client.coeFn_complexified_nativeIncrementLp4

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.Client.complexified_nativeIncrementLp4_norm_pow_four
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.Client.complexified_nativeIncrementLp4_ne_zero
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.Client.coeFn_complexified_nativeIncrementLp4
