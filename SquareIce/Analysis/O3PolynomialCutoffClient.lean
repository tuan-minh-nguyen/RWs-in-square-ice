import SquareIce.Analysis.O3PolynomialCutoff

set_option warningAsError true

namespace SquareIce.CellGrid.Rect
open SquareIce.FiniteCell.Grid
open scoped BigOperators InnerProductSpace
noncomputable section

/- Literal downstream uses of the concrete definitions and public statements. -/
example : cutoffBump = fun (L x : ℝ) => x*(L-x)/L^2 := rfl
example : cutoffMeanFactor = fun (L : ℝ) => (L^2-1)/(6*L^2) := rfl
example : cutoffSlope = fun (L x : ℝ) => (L-2*x-1)/L^2 := rfl

example (L x : ℝ) :
    cutoffBump L (x+1)-cutoffBump L x=cutoffSlope L x := by
  exact cutoffBump_succ_sub L x

example (L : ℕ) (hL : 0<L) :
    (∑ i : Fin (L+1),coordWeight L i*cutoffBump L i.val)=
      (L:ℝ)*cutoffMeanFactor L := by
  exact cutoffBump_weighted_sum L hL

example (L : ℕ) (hL : 0<L)
    (x : Vertex (partitionSquare L hL)) (hx : onBoundary (partitionSquare L hL) x) :
    squareCutoff L hL x=0 := by
  exact squareCutoff_boundary L hL x hx

example (L : ℕ) (hL : 0<L) (hL2 : 2≤L) :
    vertexMean (partitionSquare L hL) (squareCutoff L hL)=1 := by
  exact squareCutoff_mean L hL hL2

example (L : ℕ) (hL : 0<L) (hL2 : 2≤L)
    (x : Vertex (partitionSquare L hL)) :
    0 ≤ squareCutoff L hL x ∧ squareCutoff L hL x≤4 := by
  exact squareCutoff_bounds L hL hL2 x

example (L : ℕ) (hL : 0<L)
    (e : HEdge (partitionSquare L hL)) :
    gradient (partitionSquare L hL) (squareCutoff L hL) (Sum.inl e) =
      cutoffSlope L e.1.val*cutoffBump L e.2.val/(cutoffMeanFactor L)^2 := by
  exact squareCutoff_gradient_horizontal L hL e

example (L : ℕ) (hL : 0<L)
    (e : VEdge (partitionSquare L hL)) :
    gradient (partitionSquare L hL) (squareCutoff L hL) (Sum.inr e) =
      cutoffSlope L e.2.val*cutoffBump L e.1.val/(cutoffMeanFactor L)^2 := by
  exact squareCutoff_gradient_vertical L hL e

example (L : ℕ) (hL : 0<L) (hL2 : 2≤L)
    (e : Edge (partitionSquare L hL)) :
    |gradient (partitionSquare L hL) (squareCutoff L hL) e|≤16/(L:ℝ) := by
  exact abs_squareCutoff_gradient_le L hL hL2 e

example {L x y u v r : ℝ} (hL : 2≤L)
    (hx : 0≤x) (hxL : x+1≤L) (hu : 0≤u) (huL : u+1≤L)
    (hy : 0≤y) (hyL : y≤L) (hv : 0≤v) (hvL : v≤L)
    (hr : 0≤r) (hxu : |x-u|≤r) (hyv : |y-v|≤r) :
    |cutoffSlope L x*cutoffBump L y/(cutoffMeanFactor L)^2-
      cutoffSlope L u*cutoffBump L v/(cutoffMeanFactor L)^2|≤96*r/L^2 := by
  exact abs_cutoff_product_slope_sub_le hL hx hxL hu huL hy hyL hv hvL hr hxu hyv

example {L x y u v r : ℝ} (hL : 2≤L)
    (hx : 0≤x) (hxL : x≤L) (hu : 0≤u) (huL : u≤L)
    (hy : 0≤y) (hyL : y≤L) (hv : 0≤v) (hvL : v≤L)
    (hr : 0≤r) (hxu : |x-u|≤r) (hyv : |y-v|≤r) :
    |cutoffBump L x*cutoffBump L y/(cutoffMeanFactor L)^2-
      cutoffBump L u*cutoffBump L v/(cutoffMeanFactor L)^2|≤32*r/L := by
  exact abs_cutoff_product_sub_le hL hx hxL hu huL hy hyL hv hvL hr hxu hyv

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

example (q : Fin N × Fin N) :
    tileCutoffDatum N r q 0 =
      cutoffSlope (N*r:ℕ) (q.1.val*r:ℕ)*cutoffBump (N*r:ℕ) (q.2.val*r:ℕ)/
        (cutoffMeanFactor (N*r:ℕ))^2 := rfl

example (q : Fin N × Fin N) :
    tileCutoffDatum N r q 1 =
      cutoffSlope (N*r:ℕ) (q.2.val*r:ℕ)*cutoffBump (N*r:ℕ) (q.1.val*r:ℕ)/
        (cutoffMeanFactor (N*r:ℕ))^2 := rfl

example (q : Fin N × Fin N) : tileCutoffValue N r q =
    cutoffBump (N*r:ℕ) (q.1.val*r:ℕ)*cutoffBump (N*r:ℕ) (q.2.val*r:ℕ)/
      (cutoffMeanFactor (N*r:ℕ))^2 := rfl

example (hL : 2≤N*r)
    (q : Fin N × Fin N) (e : Edge (smallSquare r hr)) :
    |restrictTileEdge N r hN hr q
      (gradient (largeSquare N r hN hr) (squareCutoff (N*r) (Nat.mul_pos hN hr))) e-
      datumConstant (smallSquare r hr) (tileCutoffDatum N r q) e|≤
      96*(r:ℝ)/((N*r:ℕ):ℝ)^2 := by
  exact abs_restrictTile_cutoffGradient_sub_le N r hN hr hL q e

example (hL : 2≤N*r)
    (q : Fin N × Fin N) (x : Vertex (smallSquare r hr)) :
    |restrictTileVertex N r hN hr q (squareCutoff (N*r) (Nat.mul_pos hN hr)) x-
      tileCutoffValue N r q|≤32*(r:ℝ)/((N*r:ℕ):ℝ) := by
  exact abs_restrictTile_cutoff_sub_le N r hN hr hL q x

example (hL : 2≤N*r)
    (q : Fin N × Fin N) (e : Edge (smallSquare r hr)) :
    |cellEdgeAverage (smallSquare r hr)
      (restrictTileVertex N r hN hr q (squareCutoff (N*r) (Nat.mul_pos hN hr))) e-
      tileCutoffValue N r q|≤32*(r:ℝ)/((N*r:ℕ):ℝ) := by
  exact abs_tileCutoff_edgeAverage_sub_le N r hN hr hL q e

end
end SquareIce.CellGrid.Rect
