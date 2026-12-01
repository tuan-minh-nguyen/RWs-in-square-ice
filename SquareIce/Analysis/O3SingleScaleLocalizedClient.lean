import SquareIce.Analysis.O3SingleScaleLocalized

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

example
    (hL : 2≤N*r) (ν : ℝ) (hν : 0<ν) {s C : ℝ}
    (hs : ν ≤ s) (hC : 0≤C)
    (z : Vertex (largeSquare N r hN hr) → ℝ)
    (hglobal : vertexInner (largeSquare N r hN hr) z z≤
      C^2*((N*r:ℕ):ℝ)^2*(ν/s)*‖gradient (largeSquare N r hN hr) z‖^2)
    (hlocal : (∑ q : Fin N × Fin N,tileMass N r hN hr*
      vertexInner (smallSquare r hr)
        (fun x => restrictTileVertex N r hN hr q z x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q z))
        (fun x => restrictTileVertex N r hN hr q z x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q z)))≤
      C^2*(r:ℝ)^2*(ν/s)*‖gradient (largeSquare N r hN hr) z‖^2) :
    let U := largeSquare N r hN hr
    let F := gradient U z
    let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
    let V := cellAverageMul U z (gradient U χ)
    s*‖V‖^2≤(200*C)^2*ν*‖F‖^2 ∧
    s*(∑ q : Fin N × Fin N,tileMass N r hN hr*
      ‖centeredEdge (smallSquare r hr) (restrictTileEdge N r hN hr q V)‖^2)≤
      (200*C)^2*((r:ℝ)/((N*r:ℕ):ℝ))^2*ν*‖F‖^2 := by
  exact polynomial_cutoff_oscillation N r hN hr hL ν hν hs hC z hglobal hlocal

example
    (hL : 2≤N*r) (ν : ℝ) (hν : 0<ν) {s C H : ℝ}
    (hs : ν ≤ s) (hC : 0≤C) (hH : 0≤H)
    (g : Face (largeSquare N r hN hr) → ℝ)
    (hg : ∀ x, |g x|≤H)
    (z : Vertex (largeSquare N r hN hr) → ℝ)
    (hw : gradient (largeSquare N r hN hr) z ∈
      adjointHarmonic ν (streamOperator (largeSquare N r hN hr) g)
        (pot (largeSquare N r hN hr)) (potZero (largeSquare N r hN hr)))
    (hglobal : vertexInner (largeSquare N r hN hr) z z≤
      C^2*((N*r:ℕ):ℝ)^2*(ν/s)*‖gradient (largeSquare N r hN hr) z‖^2)
    (hlocal : (∑ q : Fin N × Fin N,tileMass N r hN hr*
      vertexInner (smallSquare r hr)
        (fun x => restrictTileVertex N r hN hr q z x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q z))
        (fun x => restrictTileVertex N r hN hr q z x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q z)))≤
      C^2*(r:ℝ)^2*(ν/s)*‖gradient (largeSquare N r hN hr) z‖^2) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let F := gradient U z
    let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
    let J := fun q => adjointFlux ν (streamOperator Q (restrictTileFace N r hN hr q g))
      (restrictTileEdge N r hN hr q F)
    ν*localizedEdgeEnergy U χ F≤
      200*C*Real.sqrt (ν*‖F‖^2)*Real.sqrt
        (s⁻¹*(∑ q : Fin N × Fin N,tileMass N r hN hr*‖datumMean Q (J q)‖^2))+
      (200*C+64)*((r:ℝ)/((N*r:ℕ):ℝ))*(1+2*H/ν)*ν*‖F‖^2 := by
  exact polynomial_cutoff_localized_adjoint_le N r hN hr hL ν hν hs hC hH g hg z hw hglobal hlocal

end
end SquareIce.FiniteCell.Grid
