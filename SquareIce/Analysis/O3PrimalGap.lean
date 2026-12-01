import SquareIce.Analysis.O3TileDualComparison
import SquareIce.Analysis.CellSignSymmetry
import SquareIce.Analysis.CellEnergyResidual

/-!
# Exact primal difference-energy identity (celstr)

Apply the dual difference identity twice, once at the original stream and
datum and once at the sign-reflected stream and flux datum. The two
minimizers have the same potential component and opposite residuals.
The parallelogram identity then separates the two differences.
-/

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.FiniteCell.SignSymmetry
open SquareIce.FiniteCell.Response.Grid
open scoped BigOperators InnerProductSpace
noncomputable section

theorem celmassF_streamNeg_fluxReflection (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    celmassF U (-g) ν hν (fluxReflection _ P) = celmassF U g ν hν P := by
  unfold celmassF celmassX
  rw [SignSymmetry.Grid.streamOperator_neg,
    primalMinimizer_neg_fluxReflection, fluxReflection_fst]

theorem celmassR_streamNeg_fluxReflection (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    celmassR U (-g) ν hν (fluxReflection _ P) = -celmassR U g ν hν P := by
  unfold celmassR celmassX
  rw [SignSymmetry.Grid.streamOperator_neg, primalMinimizer_neg_fluxReflection]
  simp only [residual, fluxReflection_fst, fluxReflection_snd, LinearMap.neg_apply]
  simp only [smul_sub,smul_neg]
  abel

theorem cellDualGradient_streamNeg_fluxReflection (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    cellDualGradient U (-g) ν hν (fluxReflection _ P) =
      -(celmassF U g ν hν P + celmassR U g ν hν P) := by
  change celmassR U (-g) ν hν (fluxReflection _ P) -
    celmassF U (-g) ν hν (fluxReflection _ P) = _
  rw [celmassF_streamNeg_fluxReflection, celmassR_streamNeg_fluxReflection]
  abel

theorem coarseQuadratic_streamNeg_fluxReflection (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    inner ℝ (fluxReflection _ P) (coarseOperator ν hν (streamOperator U (-g))
      (datumConstant U) (potZero U) (solZero U) (fluxReflection _ P)) =
      inner ℝ P (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U) P) := by
  rw [SignSymmetry.Grid.streamOperator_neg, coarseOperator_neg_fluxReflection_inner,
    fluxReflection_fluxReflection]

variable (N r : ℕ) (hN : 0 < N) (hr : 0 < r)

/-- Exact quantitative subadditivity for both minimizing fields on the
literal tiled square, without identifying distinct boundary flux values. -/
theorem tile_primal_quadratic_gap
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
  intros U Q F R Fq Rq
  let m := tileMass N r hN hr
  let D := (∑ q : Fin N × Fin N, m *
      inner ℝ P (coarseOperator ν hν
        (streamOperator Q (restrictTileFace N r hN hr q g))
        (datumConstant Q) (potZero Q) (solZero Q) P)) -
      inner ℝ P (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U) P)
  let a := fun q => restrictTileEdge N r hN hr q F - Fq q
  let b := fun q => restrictTileEdge N r hN hr q R - Rq q
  have hminus := tile_coarse_quadratic_gap N r hN hr g ν hν P
  dsimp only at hminus
  have heminus (q : Fin N × Fin N) :
      restrictTileEdge N r hN hr q (cellDualGradient U g ν hν P) -
        cellDualGradient Q (restrictTileFace N r hN hr q g) ν hν P =
        b q - a q := by
    change restrictTileEdge N r hN hr q (R - F) -
      (Rq q - Fq q) = _
    have he : restrictTileEdge N r hN hr q (R - F) =
        restrictTileEdge N r hN hr q R - restrictTileEdge N r hN hr q F := by
      funext e
      rfl
    rw [he]
    dsimp only [a,b]
    abel
  change D = ν * ∑ q : Fin N × Fin N, m *
    ‖restrictTileEdge N r hN hr q (cellDualGradient U g ν hν P) -
      cellDualGradient Q (restrictTileFace N r hN hr q g) ν hν P‖ ^ 2 at hminus
  have hminusSum :
      (∑ q : Fin N × Fin N, m *
        ‖restrictTileEdge N r hN hr q (cellDualGradient U g ν hν P) -
          cellDualGradient Q (restrictTileFace N r hN hr q g) ν hν P‖ ^ 2) =
        ∑ q : Fin N × Fin N, m * ‖b q - a q‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro q _
    rw [heminus q]
  rw [hminusSum] at hminus
  have hplus := tile_coarse_quadratic_gap N r hN hr (-g) ν hν
    (fluxReflection _ P)
  dsimp only at hplus
  have hface (q : Fin N × Fin N) :
      restrictTileFace N r hN hr q (-g) = -restrictTileFace N r hN hr q g := by
    funext z
    rfl
  have hquadTiles :
      (∑ q : Fin N × Fin N, tileMass N r hN hr *
        inner ℝ (fluxReflection _ P) (coarseOperator ν hν
          (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q (-g)))
          (datumConstant (smallSquare r hr)) (potZero (smallSquare r hr))
          (solZero (smallSquare r hr)) (fluxReflection _ P))) =
        ∑ q : Fin N × Fin N, tileMass N r hN hr *
          inner ℝ P (coarseOperator ν hν
            (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g))
            (datumConstant (smallSquare r hr)) (potZero (smallSquare r hr))
            (solZero (smallSquare r hr)) P) := by
    apply Finset.sum_congr rfl
    intro q _
    rw [hface q, coarseQuadratic_streamNeg_fluxReflection]
  have hgradSum :
      (∑ q : Fin N × Fin N, tileMass N r hN hr *
        ‖restrictTileEdge N r hN hr q
            (cellDualGradient (largeSquare N r hN hr) (-g) ν hν (fluxReflection _ P)) -
          cellDualGradient (smallSquare r hr) (restrictTileFace N r hN hr q (-g)) ν hν
            (fluxReflection _ P)‖ ^ 2) =
        ∑ q : Fin N × Fin N, m *
          ‖restrictTileEdge N r hN hr q (-(F+R)) - (-(Fq q+Rq q))‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro q _
    dsimp only [m,F,R,Fq,Rq]
    rw [hface q,
      cellDualGradient_streamNeg_fluxReflection (largeSquare N r hN hr) g ν hν P,
      cellDualGradient_streamNeg_fluxReflection (smallSquare r hr)
        (restrictTileFace N r hN hr q g) ν hν P]
  rw [hquadTiles,
    coarseQuadratic_streamNeg_fluxReflection (largeSquare N r hN hr) g ν hν P,
    hgradSum] at hplus
  have heplus (q : Fin N × Fin N) :
      restrictTileEdge N r hN hr q (-(F+R)) - (-(Fq q+Rq q)) =
        -(a q+b q) := by
    have he : restrictTileEdge N r hN hr q (-(F+R)) =
        -(restrictTileEdge N r hN hr q F + restrictTileEdge N r hN hr q R) := by
      funext e
      rfl
    rw [he]
    dsimp only [a,b]
    abel
  change D = ν * ∑ q : Fin N × Fin N, m *
    ‖restrictTileEdge N r hN hr q (-(F+R)) - (-(Fq q+Rq q))‖ ^ 2 at hplus
  have hplusSum :
      (∑ q : Fin N × Fin N, m *
        ‖restrictTileEdge N r hN hr q (-(F+R)) - (-(Fq q+Rq q))‖ ^ 2) =
        ∑ q : Fin N × Fin N, m * ‖a q + b q‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro q _
    rw [heplus q, norm_neg]
  rw [hplusSum] at hplus
  have hpar (q : Fin N × Fin N) :
      ‖b q - a q‖ ^ 2 + ‖a q + b q‖ ^ 2 =
        2 * (‖a q‖ ^ 2 + ‖b q‖ ^ 2) := by
    rw [norm_sub_sq_real,norm_add_sq_real,real_inner_comm (b q) (a q)]
    ring
  have hsum :
      (∑ q : Fin N × Fin N, m * ‖b q-a q‖^2) +
        (∑ q : Fin N × Fin N, m * ‖a q+b q‖^2) =
      2 * ∑ q : Fin N × Fin N, m * (‖a q‖^2+‖b q‖^2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [← mul_add,hpar]
    ring
  change D = ν * ∑ q : Fin N × Fin N, m * (‖a q‖ ^ 2 + ‖b q‖ ^ 2)
  linarith only [hminus,hplus,congrArg (fun x : ℝ => ν*x) hsum]

end
end SquareIce.FiniteCell.Grid
