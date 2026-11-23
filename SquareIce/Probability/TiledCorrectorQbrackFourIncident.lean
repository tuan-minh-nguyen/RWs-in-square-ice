import SquareIce.Probability.TiledCorrectorQbrackFourCell

/-!
# Pointwise four-incident-cell `qbrack` bridge

At a grid vertex, the east, west, north and south bracket bonds belong to four
actual cells: northeast, northwest, southeast and southwest. For each cell we
retain the horizontal and vertical edge at that corner. The half at a seam and
the two cells sharing a bond produce the exact weight `1/4` in the symmetric
bracket.

The corner residual vectors below are only pairs of actual local residual edge
values; no extra globally glued residual is defined. `cellBracketError` is used
on those literal two-edge pairs. Together with the symmetric/arrow-divergence
identity for the literal one-step bracket, this gives a pointwise four-cell
residual/error assembly.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance fourIncidentNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance fourIncidentNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

/-- Face data of the northeast, northwest, southeast and southwest cells
incident to a grid vertex `x`. -/
def fourIncidentCellFaceData (U : Rect) (θ : GridOffset U) (x : Lattice)
    (H : Lattice → ℝ) : Fin 4 → (Rect.Face U → ℝ)
  | 0 => cellFaceData U θ x H
  | 1 => cellFaceData U θ (x - step 0) H
  | 2 => cellFaceData U θ (x - step 1) H
  | 3 => cellFaceData U θ (x - step 0 - step 1) H

/-- Horizontal corner edges of the four incident cells, in the same order.
They alternate between outgoing and incoming horizontal bracket bonds. -/
def fourIncidentCellHEdge (U : Rect) (θ : GridOffset U) (x : Lattice) :
    Fin 4 → Rect.HEdge U
  | 0 => gridHEdge U θ x
  | 1 => gridHEdge U θ (x - step 0)
  | 2 => cellTopHEdge U θ x
  | 3 => cellTopHEdge U θ (x - step 0)

/-- Vertical corner edges of the four incident cells, in the same order.
They alternate between outgoing and incoming vertical bracket bonds. -/
def fourIncidentCellVEdge (U : Rect) (θ : GridOffset U) (x : Lattice) :
    Fin 4 → Rect.VEdge U
  | 0 => gridVEdge U θ x
  | 1 => cellRightVEdge U θ x
  | 2 => gridVEdge U θ (x - step 1)
  | 3 => cellRightVEdge U θ (x - step 1)

/-- The literal two-edge vector at one of the four incident corners, for any
cell field `F` (the minimizing gradient or its stream residual). -/
def fourIncidentCornerVector (U : Rect) (θ : GridOffset U) (x : Lattice)
    (H : Lattice → ℝ) (F : (Rect.Face U → ℝ) → Rect.EdgeField U) (c : Fin 4) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    F (fourIncidentCellFaceData U θ x H c) (Sum.inl (fourIncidentCellHEdge U θ x c)),
    F (fourIncidentCellFaceData U θ x H c) (Sum.inr (fourIncidentCellVEdge U θ x c))]

/-- On a horizontal seam, the full horizontal minimizing field is the
horizontal datum. -/
theorem tiledMinimizingValue_zero_of_horizontalSeam (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice)
    (hx : localCoordinate a.2.2 x.2 = 0) :
    tiledMinimizingValue G U ν hν P 0 a x = (WithLp.fst P).ofLp 0 := by
  change tiledGradientData U ν hν P (G.data.toFun a.1) 0 a.2 x = _
  rw [tiledGradientData_horizontal_current]
  exact localGradient_horizontal_boundary U ν hν (cellFaceData U a.2 x (G.data.toFun a.1)) P
    (gridHEdge U a.2 x) (Or.inl hx)

/-- On a vertical seam, the full vertical minimizing field is the vertical
datum. -/
theorem tiledMinimizingValue_one_of_verticalSeam (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice)
    (hx : localCoordinate a.2.1 x.1 = 0) :
    tiledMinimizingValue G U ν hν P 1 a x = (WithLp.fst P).ofLp 1 := by
  change tiledGradientData U ν hν P (G.data.toFun a.1) 1 a.2 x = _
  rw [tiledGradientData_vertical_current]
  exact localGradient_vertical_boundary U ν hν (cellFaceData U a.2 x (G.data.toFun a.1)) P
    (gridVEdge U a.2 x) (Or.inl hx)

/-- At a grid vertex all four symmetric-bracket bond values are datum values. -/
theorem tiledSymmetricBracketDensity_of_gridVertex (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice)
    (hx0 : localCoordinate a.2.1 x.1 = 0)
    (hx1 : localCoordinate a.2.2 x.2 = 0) :
    tiledSymmetricBracketDensity G U ν hν P a x =
      (WithLp.fst P).ofLp 0 ^ 2 + (WithLp.fst P).ofLp 1 ^ 2 := by
  have hx1w : localCoordinate a.2.2 (x - step 0).2 = 0 := by simpa using hx1
  have hx0s : localCoordinate a.2.1 (x - step 1).1 = 0 := by simpa using hx0
  unfold tiledSymmetricBracketDensity
  rw [Fin.sum_univ_two, tiledMinimizingValue_zero_of_horizontalSeam G U ν hν P a x hx1,
    tiledMinimizingValue_zero_of_horizontalSeam G U ν hν P a (x - step 0) hx1w,
    tiledMinimizingValue_one_of_verticalSeam G U ν hν P a x hx0,
    tiledMinimizingValue_one_of_verticalSeam G U ν hν P a (x - step 1) hx0s]
  ring

/-- The four corner-gradient energy is four times the symmetric one-step
bracket. Every factor comes from the two incident cells and seam halves. -/
theorem sum_fourIncidentCornerGradient_sq (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice)
    (hx0 : localCoordinate a.2.1 x.1 = 0)
    (hx1 : localCoordinate a.2.2 x.2 = 0) :
    (∑ c : Fin 4, ‖fourIncidentCornerVector U a.2 x (G.data.toFun a.1)
        (fun g => localGradient U ν hν g P) c‖ ^ 2) =
      4 * tiledSymmetricBracketDensity G U ν hν P a x := by
  have hH (c : Fin 4) :
      localGradient U ν hν (fourIncidentCellFaceData U a.2 x (G.data.toFun a.1) c) P
        (Sum.inl (fourIncidentCellHEdge U a.2 x c)) = (WithLp.fst P).ofLp 0 := by
    apply localGradient_horizontal_boundary
    fin_cases c
    · exact Or.inl hx1
    · exact Or.inl (by
        simpa [fourIncidentCellHEdge, gridHEdge, localVertexCoordinate] using hx1)
    · exact Or.inr rfl
    · exact Or.inr rfl
  have hV (c : Fin 4) :
      localGradient U ν hν (fourIncidentCellFaceData U a.2 x (G.data.toFun a.1) c) P
        (Sum.inr (fourIncidentCellVEdge U a.2 x c)) = (WithLp.fst P).ofLp 1 := by
    apply localGradient_vertical_boundary
    fin_cases c
    · exact Or.inl hx0
    · exact Or.inr rfl
    · exact Or.inl (by
        simpa [fourIncidentCellVEdge, gridVEdge, localVertexCoordinate] using hx0)
    · exact Or.inr rfl
  have hsq (c : Fin 4) :
      ‖fourIncidentCornerVector U a.2 x (G.data.toFun a.1)
        (fun g => localGradient U ν hν g P) c‖ ^ 2 =
        (WithLp.fst P).ofLp 0 ^ 2 + (WithLp.fst P).ofLp 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (localGradient U ν hν (fourIncidentCellFaceData U a.2 x (G.data.toFun a.1) c) P
      (Sum.inl (fourIncidentCellHEdge U a.2 x c))) ^ 2 +
      (localGradient U ν hν (fourIncidentCellFaceData U a.2 x (G.data.toFun a.1) c) P
        (Sum.inr (fourIncidentCellVEdge U a.2 x c))) ^ 2 = _
    rw [hH, hV]
  rw [tiledSymmetricBracketDensity_of_gridVertex G U ν hν P a x hx0 hx1]
  simp_rw [hsq]
  rw [Fin.sum_univ_four]
  ring

/-- **Pointwise four-incident-cell `qbrack` assembly.** The first sum uses the
actual local residual on the two edges of each corner. The second is the sum
of the accepted bracket errors on those same literal two-edge pairs. -/
theorem tiledPredictableBracketDensity_eq_fourIncident_residual_add_error
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice)
    (hx0 : localCoordinate a.2.1 x.1 = 0)
    (hx1 : localCoordinate a.2.2 x.2 = 0) :
    tiledPredictableBracketDensity G U ν hν P a x =
      (1 / 4 : ℝ) * ∑ c : Fin 4, ‖fourIncidentCornerVector U a.2 x (G.data.toFun a.1)
          (fun g => localResidual U ν hν g P) c‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ c : Fin 4, cellBracketError
          (fourIncidentCornerVector U a.2 x (G.data.toFun a.1)
            (fun g => localGradient U ν hν g P) c)
          (fourIncidentCornerVector U a.2 x (G.data.toFun a.1)
            (fun g => localResidual U ν hν g P) c) -
        (1 / 2 : ℝ) * currentDivergenceData
          (fun i => tiledArrowWeightedSquare G U ν hν P i a) x := by
  have hsplit : tiledPredictableBracketDensity G U ν hν P a x =
      tiledSymmetricBracketDensity G U ν hν P a x -
        (1 / 2 : ℝ) * currentDivergenceData
          (fun i => tiledArrowWeightedSquare G U ν hν P i a) x := by
    rw [show (fun i => tiledArrowWeightedSquare G U ν hν P i a) =
      (fun i y => (arrow i a.1 y : ℝ) *
        (tiledMinimizingValue G U ν hν P i a y) ^ 2) from rfl]
    simpa only [tiledSymmetricBracketDensity] using
      tiledPredictableBracketDensity_eq_symmetric_sub_divergence G U ν hν P a x
  have hE :
      (∑ c : Fin 4, cellBracketError
        (fourIncidentCornerVector U a.2 x (G.data.toFun a.1)
          (fun g => localGradient U ν hν g P) c)
        (fourIncidentCornerVector U a.2 x (G.data.toFun a.1)
          (fun g => localResidual U ν hν g P) c)) =
        (1 / 2 : ℝ) *
          ((∑ c : Fin 4, ‖fourIncidentCornerVector U a.2 x (G.data.toFun a.1)
              (fun g => localGradient U ν hν g P) c‖ ^ 2) -
            ∑ c : Fin 4, ‖fourIncidentCornerVector U a.2 x (G.data.toFun a.1)
              (fun g => localResidual U ν hν g P) c‖ ^ 2) := by
    simp_rw [cellBracketError_eq_half_sq_sub]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hF := sum_fourIncidentCornerGradient_sq G U ν hν P a x hx0 hx1
  rw [hsplit]
  linarith

end

end SquareIce.InfiniteVolume.StationaryCellTrial
