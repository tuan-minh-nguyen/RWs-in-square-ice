import SquareIce.Analysis.O3PrimalGap

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.FiniteCell.SignSymmetry
open SquareIce.FiniteCell.Response.Grid
open scoped BigOperators InnerProductSpace
noncomputable section

example (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    celmassF U (-g) ν hν (fluxReflection _ P) = celmassF U g ν hν P := by
  exact celmassF_streamNeg_fluxReflection U g ν hν P

example (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    celmassR U (-g) ν hν (fluxReflection _ P) = -celmassR U g ν hν P := by
  exact celmassR_streamNeg_fluxReflection U g ν hν P

example (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    cellDualGradient U (-g) ν hν (fluxReflection _ P) =
      -(celmassF U g ν hν P + celmassR U g ν hν P) := by
  exact cellDualGradient_streamNeg_fluxReflection U g ν hν P

example (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    inner ℝ (fluxReflection _ P) (coarseOperator ν hν (streamOperator U (-g))
      (datumConstant U) (potZero U) (solZero U) (fluxReflection _ P)) =
      inner ℝ P (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U) P) := by
  exact coarseQuadratic_streamNeg_fluxReflection U g ν hν P

example (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (g : Face (largeSquare N r hN hr) → ℝ) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let F := celmassF U g ν hν P
    let R := celmassR U g ν hν P
    let Fq := fun q => celmassF Q (restrictTileFace N r hN hr q g) ν hν P
    let Rq := fun q => celmassR Q (restrictTileFace N r hN hr q g) ν hν P
    (∑ q : Fin N × Fin N, tileMass N r hN hr *
      inner ℝ P (coarseOperator ν hν
        (streamOperator Q (restrictTileFace N r hN hr q g))
        (datumConstant Q) (potZero Q) (solZero Q) P)) -
      inner ℝ P (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U) P) =
      ν * ∑ q : Fin N × Fin N, tileMass N r hN hr *
        (‖restrictTileEdge N r hN hr q F - Fq q‖ ^ 2 +
         ‖restrictTileEdge N r hN hr q R - Rq q‖ ^ 2) := by
  exact tile_primal_quadratic_gap N r hN hr g ν hν P

end
end SquareIce.FiniteCell.Grid
