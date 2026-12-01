import SquareIce.Analysis.O3TileOscillation

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

/-- Verbatim downstream `sum_tileMean_centered_pairing` client statement. -/
example (N r : ℕ) (hN : 0<N) (hr : 0<r)
    (F G : EdgeField (largeSquare N r hN hr)) :
    inner ℝ F G =
      (∑ q : Fin N × Fin N,tileMass N r hN hr*
        inner ℝ (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q F))
          (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q G)))+
      ∑ q : Fin N × Fin N,tileMass N r hN hr*
        inner ℝ (centeredEdge (smallSquare r hr) (restrictTileEdge N r hN hr q F))
          (centeredEdge (smallSquare r hr) (restrictTileEdge N r hN hr q G)) := by
  rw [← sum_tileInner N r hN hr F G]
  calc
    _ = ∑ q : Fin N × Fin N,tileMass N r hN hr*
        (inner ℝ (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q F))
            (datumMean (smallSquare r hr) (restrictTileEdge N r hN hr q G))+
          inner ℝ (centeredEdge (smallSquare r hr) (restrictTileEdge N r hN hr q F))
            (centeredEdge (smallSquare r hr) (restrictTileEdge N r hN hr q G))) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [cellInner_mean_centered]
    _ = _ := by simp only [mul_add,Finset.sum_add_distrib]

/-- Verbatim final oscillation estimate consumed by `O3ActualCellPoincare`. -/
example (N r : ℕ) (hN : 0<N) (hr : 0<r)
    (φ f : Vertex (largeSquare N r hN hr) → ℝ)
    (hsolve : cellNeumann (largeSquare N r hN hr) φ=f) :
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      ‖centeredEdge (smallSquare r hr)
        (restrictTileEdge N r hN hr q (gradient (largeSquare N r hN hr) φ))‖^2) ≤
      (r:ℝ)^2*vertexInner (largeSquare N r hN hr) f f :=
  sum_tile_gradient_oscillation_le r hr N hN φ f hsolve

end
end SquareIce.FiniteCell.Grid
