/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce
import SquareIce.InfiniteVolume.NativeAugmentedBoundedCellResponseClient

/-! Full-root import audit for the bounded augmented native cell response. -/

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.Client

#check @augmentedCellFaceData
#check @augmentedCellFaceData_translate
#check @memLp_augmentedCellFaceData_apply
#check @integrable_augmentedCellFaceData_mul
#check @measurable_augmentedLocalPrimalMinimizer
#check @measurable_augmentedDirichletGradient
#check @integral_augmentedDirichletGradient_four_le

#check @balancedPlane_cutoffOne_nativeCellGradient_four_le
#check @balancedPlane_cutoffOne_localFlux_mean
#check @integral_alternatingAugmentedCell_sq

#print axioms augmentedCellFaceData_translate
#print axioms measurable_augmentedDirichletGradient
#print axioms integral_augmentedDirichletGradient_four_le
#print axioms balancedPlane_cutoffOne_nativeCellGradient_four_le
#print axioms balancedPlane_cutoffOne_localFlux_mean
#print axioms integral_alternatingAugmentedCell_sq
