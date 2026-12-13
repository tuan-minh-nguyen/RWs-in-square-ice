import SquareIce.Components.Radius.RadiusCutoffCellData

/-! # The massive equation in coordinates -/

set_option autoImplicit false

open MeasureTheory Set
open SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.ComponentBandBridge.RealRadiusCutoff

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- The value at the origin of the planar stream of radius at most $L$. -/
def massiveHeight (L : ℝ) (b : Ω) : ℝ :=
  (phaseField (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L]))).toFun b.2 b.1 0

/-- The equation for the massive corrector at one vertex, with the two
terms from the datum written separately. -/
def massiveStencil (m ν : ℝ) (p : Fin 2 → ℝ) (L : ℝ) (v : Ω → ℝ) (b : Ω) : ℝ :=
  let h := fun x => massiveHeight L (augTranslate x b)
  let V := fun x => v (augTranslate x b)
  let x := step 0
  let y := step 1
  m * v b + ν * (4 * v b - V x - V y - V (-x) - V (-y)) +
    ((h (-y) - h 0) * V x + (h 0 - h (-x)) * V y +
      (h (-(x + y)) - h (-y)) * V (-y) + (h (-x) - h (-(x + y))) * V (-x)) +
    ((p 0 + p 1) * (h (-y) - h (-x)) + (p 0 - p 1) * (h (-(x + y)) - h 0))

end
end SquareIce.FiniteCell.ShortInterval
