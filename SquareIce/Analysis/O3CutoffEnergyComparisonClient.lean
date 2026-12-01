import SquareIce.Analysis.O3CutoffEnergyComparison

set_option warningAsError true

namespace SquareIce.CellGrid.Rect
open SquareIce.FiniteCell.Grid
open scoped BigOperators InnerProductSpace
noncomputable section

example (U : Rect) (f : Vertex U → ℝ)
    {c E : ℝ} (hE : 0≤E) (hf : ∀ x, |f x-c|≤E) :
    |vertexMean U f-c|≤E := by
  exact abs_vertexMean_sub_le_of_pointwise U f hE hf

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

example (f : Vertex (largeSquare N r hN hr) → ℝ) :
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q f)) =
      vertexMean (largeSquare N r hN hr) f := by
  exact sum_tileVertexMean N r hN hr f

example (hL : 2≤N*r) :
    |(∑ q : Fin N × Fin N,tileMass N r hN hr*tileCutoffValue N r q)-1|≤
      32*(r:ℝ)/((N*r:ℕ):ℝ) := by
  exact abs_sum_tileCutoffValue_sub_one_le N r hN hr hL

end
end SquareIce.CellGrid.Rect

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

example (U : Rect) (χ : Vertex U → ℝ) (F : EdgeField U) :
    localizedEdgeEnergy U χ F = inner ℝ (cellAverageMul U χ F) F := rfl

example (U : Rect) (χ : Vertex U → ℝ) (F : EdgeField U) :
    localizedEdgeEnergy U χ F=(area U)⁻¹*
      ∑ e : Edge U,edgeWeight U e*cellEdgeAverage U χ e*(F e)^2 := by
  exact localizedEdgeEnergy_eq U χ F

example (U : Rect) (χ : Vertex U → ℝ)
    (F : EdgeField U) {M : ℝ} (hχ : ∀ x,0≤χ x ∧ χ x≤M) :
    0≤localizedEdgeEnergy U χ F := by
  exact localizedEdgeEnergy_nonneg U χ F hχ

example (U : Rect) (χ : Vertex U → ℝ)
    (F : EdgeField U) {M : ℝ} (hχ : ∀ x,0≤χ x ∧ χ x≤M) :
    localizedEdgeEnergy U χ F≤M*‖F‖^2 := by
  exact localizedEdgeEnergy_le U χ F hχ

example (U : Rect) (χ : Vertex U → ℝ)
    (F G : EdgeField U) {M : ℝ} (hχ : ∀ x,0≤χ x ∧ χ x≤M) :
    localizedEdgeEnergy U χ F≤2*localizedEdgeEnergy U χ G+2*M*‖F-G‖^2 := by
  exact localizedEdgeEnergy_compare U χ F G hχ

example (U : Rect) (χ : Vertex U → ℝ)
    (F : EdgeField U) {c E : ℝ}
    (hχ : ∀ e, |cellEdgeAverage U χ e-c|≤E) :
    c*‖F‖^2≤localizedEdgeEnergy U χ F+E*‖F‖^2 := by
  exact const_mul_edgeEnergy_le_localized_add U χ F hχ

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

example (χ : Vertex (largeSquare N r hN hr) → ℝ)
    (F : EdgeField (largeSquare N r hN hr)) :
    (∑ q : Fin N × Fin N,tileMass N r hN hr*
      localizedEdgeEnergy (smallSquare r hr)
        (restrictTileVertex N r hN hr q χ) (restrictTileEdge N r hN hr q F))=
      localizedEdgeEnergy (largeSquare N r hN hr) χ F := by
  exact sum_tileLocalizedEdgeEnergy N r hN hr χ F

example (hL : 2≤N*r)
    (F : EdgeField (largeSquare N r hN hr))
    (G : Fin N × Fin N → EdgeField (smallSquare r hr)) :
    let U := largeSquare N r hN hr
    let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
    let m := tileMass N r hN hr
    (∑ q : Fin N × Fin N,m*tileCutoffValue N r q*‖G q‖^2)≤
      2*localizedEdgeEnergy U χ F+
      8*(∑ q : Fin N × Fin N,m*‖restrictTileEdge N r hN hr q F-G q‖^2)+
      (32*(r:ℝ)/((N*r:ℕ):ℝ))*(∑ q : Fin N × Fin N,m*‖G q‖^2) := by
  exact polynomial_cutoff_localization_compare N r hN hr hL F G

/-- The literal dual-gradient client uses the same accepted quadratic-gap API
as the expected one-scale estimate; it does not postulate the gap equality. -/
example (hL : 2≤N*r) (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let W := cellDualGradient U g ν hν P
    let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
    let m := tileMass N r hN hr
    let E := fun q => ν*‖cellDualGradient Q (restrictTileFace N r hN hr q g) ν hν P‖^2
    (∑ q : Fin N × Fin N,m*tileCutoffValue N r q*E q)≤
      2*(ν*localizedEdgeEnergy U χ W)+8*tileCoarseGap N r hN hr g ν hν P+
      (32*(r:ℝ)/((N*r:ℕ):ℝ))*(∑ q : Fin N × Fin N,m*E q) := by
  dsimp only
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let W := cellDualGradient U g ν hν P
  let Wq := fun q => cellDualGradient Q (restrictTileFace N r hN hr q g) ν hν P
  let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
  let m := tileMass N r hN hr
  let E := fun q => ν*‖Wq q‖^2
  have h := mul_le_mul_of_nonneg_left
    (polynomial_cutoff_localization_compare N r hN hr hL W Wq) hν.le
  change ν*(∑ q : Fin N × Fin N,m*tileCutoffValue N r q*‖Wq q‖^2)≤
    ν*(2*localizedEdgeEnergy U χ W+
      8*(∑ q : Fin N × Fin N,m*‖restrictTileEdge N r hN hr q W-Wq q‖^2)+
      (32*(r:ℝ)/((N*r:ℕ):ℝ))*(∑ q : Fin N × Fin N,m*‖Wq q‖^2)) at h
  have h1 : (∑ q : Fin N × Fin N,m*tileCutoffValue N r q*E q)=
      ν*(∑ q : Fin N × Fin N,m*tileCutoffValue N r q*‖Wq q‖^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    change m*tileCutoffValue N r q*(ν*‖Wq q‖^2)=_
    ring
  have h2 : (∑ q : Fin N × Fin N,m*E q)=
      ν*(∑ q : Fin N × Fin N,m*‖Wq q‖^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    change m*(ν*‖Wq q‖^2)=_
    ring
  have hgap := tile_coarse_quadratic_gap N r hN hr g ν hν P
  change tileCoarseGap N r hN hr g ν hν P=
    ν*(∑ q : Fin N × Fin N,m*‖restrictTileEdge N r hN hr q W-Wq q‖^2) at hgap
  change (∑ q : Fin N × Fin N,m*tileCutoffValue N r q*E q)≤_
  rw [h1,h2,hgap]
  linarith only [h]

end
end SquareIce.FiniteCell.Grid
