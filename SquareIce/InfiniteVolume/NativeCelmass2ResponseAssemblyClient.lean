/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeCelmass2ResponseAssembly
import SquareIce.Probability.BoundedCovariantFiniteRangeBridgeClient

/-! # Nonzero bounded-covariance client and exact carrier obstruction -/

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2Response.Client

open SquareIce SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.FiniteOrbitExample

/-- The actual east-arrow field is nonzero on a genuine square-ice environment. -/
theorem eastArrowStreamPerturbation_verticalFold_zero_ne_zero :
    eastArrowStreamPerturbation.toFun verticalFoldEnvironment 0 ≠ 0 := by
  rw [eastArrowStreamPerturbation_verticalFold_zero]
  norm_num

/-- The bounded cutoff operator really accepts the non-finite-range witness. -/
noncomputable def eastArrowNativeResponseCutoff : StreamBoundedFace model :=
  boundedCutoffFace eastArrowStreamPerturbation

@[simp] theorem eastArrowNativeResponseCutoff_apply :
    eastArrowNativeResponseCutoff.toFun verticalFoldEnvironment = -1 := by
  exact eastArrowStreamPerturbation_verticalFold_zero

/-- In particular the client has a nonzero cutoff face and lies outside every
value-preserving finite-range implementation of the old response operator. -/
theorem eastArrowNativeResponseCutoff_ne_zero_at_client :
    eastArrowNativeResponseCutoff.toFun verticalFoldEnvironment ≠ 0 := by
  rw [eastArrowNativeResponseCutoff_apply]
  norm_num

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2Response.Client
