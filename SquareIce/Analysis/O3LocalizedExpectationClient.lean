import SquareIce.Analysis.O3LocalizedExpectation

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
open MeasureTheory
noncomputable section

example (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) :
    dualCellEnergy U g ν hν P = ν*‖cellDualGradient U g ν hν P‖^2 := rfl

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

example (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) :
    0≤dualCellEnergy U g ν hν P := by
  exact dualCellEnergy_nonneg U g ν hν P

example
    (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) :
    tileCoarseGap N r hN hr g ν hν P=
      (∑ q : Fin N × Fin N,tileMass N r hN hr*
        dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q g) ν hν P)-
      dualCellEnergy (largeSquare N r hN hr) g ν hν P := by
  exact tileCoarseGap_eq_dualEnergy_sub N r hN hr g ν hν P

example
    (hL : 2≤N*r) (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let W := cellDualGradient U g ν hν P
    let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
    let m := tileMass N r hN hr
    let E := fun q => dualCellEnergy Q (restrictTileFace N r hN hr q g) ν hν P
    (∑ q : Fin N × Fin N,m*tileCutoffValue N r q*E q)≤
      2*(ν*localizedEdgeEnergy U χ W)+8*tileCoarseGap N r hN hr g ν hν P+
      (32*(r:ℝ)/((N*r:ℕ):ℝ))*(∑ q : Fin N × Fin N,m*E q) := by
  exact polynomial_cutoff_dualEnergy_compare N r hN hr hL g ν hν P

example
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hL : 2≤N*r) (hsmall : 32*(r:ℝ)/((N*r:ℕ):ℝ)≤1/4)
    (g : Ω → Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) (gm : ℝ)
    (hE : ∀ q : Fin N × Fin N, Integrable
      (fun ω => dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)) ν hν P) μ)
    (hstat : ∀ q : Fin N × Fin N,
      (∫ ω,dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)) ν hν P ∂μ)=gm)
    (hglobal : Integrable (fun ω => dualCellEnergy (largeSquare N r hN hr) (g ω) ν hν P) μ)
    (hloc : Integrable (fun ω => ν*localizedEdgeEnergy (largeSquare N r hN hr)
      (squareCutoff (N*r) (Nat.mul_pos hN hr))
      (cellDualGradient (largeSquare N r hN hr) (g ω) ν hν P)) μ) :
    let gn := ∫ ω,dualCellEnergy (largeSquare N r hN hr) (g ω) ν hν P ∂μ
    gn≤4*(∫ ω,ν*localizedEdgeEnergy (largeSquare N r hN hr)
      (squareCutoff (N*r) (Nat.mul_pos hN hr))
      (cellDualGradient (largeSquare N r hN hr) (g ω) ν hν P) ∂μ)+16*(gm-gn) := by
  exact integral_polynomial_cutoff_dualEnergy_compare N r hN hr μ hL hsmall g ν hν P gm hE hstat hglobal hloc
end
end SquareIce.FiniteCell.Grid
