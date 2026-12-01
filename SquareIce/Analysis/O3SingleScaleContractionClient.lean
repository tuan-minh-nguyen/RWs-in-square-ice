import SquareIce.Analysis.O3SingleScaleContraction

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

/- Anonymous downstream clients: their statements are mechanically copied
from the originals, apart from the required `ν≤s` lexer repair. -/
variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

example
    (ν : ℝ) (hν : 0≤ν)
    (g : Face (largeSquare N r hN hr) → ℝ)
    (V F : EdgeField (largeSquare N r hN hr)) {H : ℝ}
    (hH : 0≤H) (hg : ∀ z, |g z|≤H) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let J := fun q => adjointFlux ν (streamOperator Q (restrictTileFace N r hN hr q g))
      (restrictTileEdge N r hN hr q F)
    |inner ℝ V (adjointFlux ν (streamOperator U g) F)|≤
      ‖V‖*Real.sqrt (∑ q : Fin N × Fin N,tileMass N r hN hr*‖datumMean Q (J q)‖^2)+
      Real.sqrt (∑ q : Fin N × Fin N,tileMass N r hN hr*
        ‖centeredEdge Q (restrictTileEdge N r hN hr q V)‖^2)*
        ((ν+2*H)*‖F‖) := by
  exact abs_adjointPairing_singleScale_le N r hN hr ν hν g V F hH hg

example
    (ν : ℝ) (hν : 0<ν) {s H C δ : ℝ}
    (hs : ν ≤ s) (hH : 0≤H) (hC : 0≤C) (hδ : 0≤δ)
    (g : Face (largeSquare N r hN hr) → ℝ)
    (hg : ∀ z, |g z|≤H)
    (V F : EdgeField (largeSquare N r hN hr))
    (hV : s*‖V‖^2≤C^2*ν*‖F‖^2)
    (hosc : s*(∑ q : Fin N × Fin N,tileMass N r hN hr*
      ‖centeredEdge (smallSquare r hr) (restrictTileEdge N r hN hr q V)‖^2)≤
      C^2*δ^2*ν*‖F‖^2) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let J := fun q => adjointFlux ν (streamOperator Q (restrictTileFace N r hN hr q g))
      (restrictTileEdge N r hN hr q F)
    |inner ℝ V (adjointFlux ν (streamOperator U g) F)|≤
      C*Real.sqrt (ν*‖F‖^2)*Real.sqrt
        (s⁻¹*(∑ q : Fin N × Fin N,tileMass N r hN hr*‖datumMean Q (J q)‖^2))+
      C*δ*(1+2*H/ν)*ν*‖F‖^2 := by
  exact abs_adjointPairing_singleScale_normalized_le N r hN hr ν hν hs hH hC hδ g hg V F hV hosc

end
end SquareIce.FiniteCell.Grid
