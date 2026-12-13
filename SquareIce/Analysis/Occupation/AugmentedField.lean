import SquareIce.Components.Locality.RadiusCutoffCellLocality
import SquareIce.InfiniteVolume.NativeAugmentedBoundedCellTrial

/-! # The real-radius cutoff with a uniform phase and a uniform cell offset -/

set_option autoImplicit false

open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.RealRadiusCutoff

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- We retain the checkerboard phase of the cutoff in Proposition 6.9. -/
def planarAugmentedFaceField (R : ℝ) : AugmentedBoundedCovariantFaceField :=
  toAugmentedBoundedCovariantFaceField (phaseField (Iic (R - 2)) ⌈R⌉₊
    (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])))

theorem planarAugmentedFaceField_finite_range (R : ℝ) (σ : Phase) (x : Lattice) :
    (range (fun ω => (planarAugmentedFaceField R).toFun (ω, σ) x)).Finite := by
  apply (finite_range_phaseField (Iic (R - 2)) ⌈R⌉₊
    (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) x).subset
  rintro _ ⟨ω, rfl⟩
  exact ⟨(ω, σ), rfl⟩

theorem planarAugmentedFaceField_cellData (R : ℝ) (U : Rect)
    (a : Ω × GridOffset U) (x : Lattice) :
    augmentedCellFaceData (planarAugmentedFaceField R) U a x =
      (cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R]))
        U (cellAnchor U a.2 x)).toFun a.1 := rfl

end
end SquareIce.FiniteCell.ShortInterval
