/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedReflectedEnergy

/-! A nonzero boundary client showing that the horizontal reflected-energy
bound `18` is nonvacuous: the exact boundary ratio is `15`. -/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
noncomputable section

/-- The smallest nondegenerate rectangle, with two vertices in each axis. -/
abbrev reflectedEnergyUnitCell : Rect where
  m := 1
  n := 1
  hm := by norm_num
  hn := by norm_num

/-- The numeric reflected copy of the unit cell. -/
abbrev reflectedEnergyTripleCell : Rect where
  m := 5
  n := 5
  hm := by norm_num
  hn := by norm_num

/-- The abstract triple construction is literally this numeric rectangle. -/
theorem reflectedEnergyUnitCell_reflectedTriple :
    reflectedTriple reflectedEnergyUnitCell = reflectedEnergyTripleCell := by
  rfl

/-- A nonconstant corner-supported function.  Only its horizontal gradient
along the bottom boundary is nonzero among horizontal bonds. -/
def reflectedEnergyCorner (x : Vertex reflectedEnergyUnitCell) : ℝ :=
  if x.1.val = 1 ∧ x.2.val = 0 then 1 else 0

/-- The single active base horizontal bond has transverse endpoint weight
`1/2`, so its contribution is exactly `1/2`. -/
theorem reflectedEnergyUnitCell_base_horizontalEnergy :
    horizontalEnergy reflectedEnergyUnitCell
      (gradient reflectedEnergyUnitCell reflectedEnergyCorner) = 1 / 2 := by
  unfold horizontalEnergy
  simp only [gradient_h]
  rw [Fintype.sum_prod_type]
  simp only [reflectedEnergyUnitCell]
  norm_num [reflectedEnergyUnitCell, reflectedEnergyCorner, coordWeight, Fin.sum_univ_succ,
    Fin.sum_univ_one, Fin.sum_univ_two, Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Nine noncollapsed preimages of that bond occur.  Their transverse weights
are `1, 1, 1/2` in each of three gradient copies; every other horizontal
reflected gradient vanishes. -/
theorem reflectedEnergyUnitCell_reflected_horizontalEnergy :
    horizontalEnergy (reflectedTriple reflectedEnergyUnitCell)
      (gradient (reflectedTriple reflectedEnergyUnitCell)
        (fun x => reflectedEnergyCorner (foldVertex reflectedEnergyUnitCell x))) = 15 / 2 := by
  change horizontalEnergy reflectedEnergyTripleCell
    (gradient reflectedEnergyTripleCell
      (fun x => reflectedEnergyCorner (foldVertex reflectedEnergyUnitCell x))) = 15 / 2
  unfold horizontalEnergy
  simp only [gradient_h]
  rw [Fintype.sum_prod_type]
  simp only [reflectedEnergyTripleCell]
  norm_num [reflectedEnergyUnitCell, reflectedEnergyCorner, reflectedEnergyTripleCell,
    foldVertex, foldCoord, coordWeight, Fin.sum_univ_succ, Prod.mk.injEq, Prod.ext_iff,
    Fin.mk.injEq]

/-- The exact nonzero boundary-horizontal ratio is `15`, hence below the proved
general upper constant `18`. -/
theorem reflectedEnergyUnitCell_horizontal_factor_15 :
    horizontalEnergy (reflectedTriple reflectedEnergyUnitCell)
      (gradient (reflectedTriple reflectedEnergyUnitCell)
        (fun x => reflectedEnergyCorner (foldVertex reflectedEnergyUnitCell x))) =
      15 * horizontalEnergy reflectedEnergyUnitCell
        (gradient reflectedEnergyUnitCell reflectedEnergyCorner) := by
  rw [reflectedEnergyUnitCell_reflected_horizontalEnergy,
    reflectedEnergyUnitCell_base_horizontalEnergy]
  norm_num

/-- Every constant satisfying the horizontal estimate on this fixed cell must
therefore be at least `15`.  This client alone does not prove that `15`
suffices universally. -/
theorem reflectedEnergyUnitCell_horizontal_constant_least_15 (C : ℝ)
    (h : ∀ f : Vertex reflectedEnergyUnitCell → ℝ,
      horizontalEnergy (reflectedTriple reflectedEnergyUnitCell)
        (gradient (reflectedTriple reflectedEnergyUnitCell)
          (fun x => f (foldVertex reflectedEnergyUnitCell x))) ≤
        C * horizontalEnergy reflectedEnergyUnitCell (gradient reflectedEnergyUnitCell f)) :
    15 ≤ C := by
  have hh := h reflectedEnergyCorner
  rw [reflectedEnergyUnitCell_reflected_horizontalEnergy,
    reflectedEnergyUnitCell_base_horizontalEnergy] at hh
  norm_num at hh ⊢
  linarith

/-- The general full-energy estimate also specializes to the same nonzero
client without discarding its vertical or seam terms. -/
theorem reflectedEnergyUnitCell_full_bound :
    unnormalizedEnergy (reflectedTriple reflectedEnergyUnitCell)
      (gradient (reflectedTriple reflectedEnergyUnitCell)
        (fun x => reflectedEnergyCorner (foldVertex reflectedEnergyUnitCell x))) ≤
      18 * unnormalizedEnergy reflectedEnergyUnitCell
        (gradient reflectedEnergyUnitCell reflectedEnergyCorner) :=
  unnormalizedEnergy_fold_le_18 reflectedEnergyUnitCell reflectedEnergyCorner

end

end SquareIce.CellGrid.Rect
