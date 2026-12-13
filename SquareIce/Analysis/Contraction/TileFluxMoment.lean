import SquareIce.Analysis.Contraction.TileDualComparison
import SquareIce.Analysis.Contraction.ContractionAssembly

/-!
# Deterministic summed local flux estimate

The exact dual-gradient gap replaces the factor-two gradient
comparison in the manuscript. The reference local flux is the
potential block of the actual coarse matrix, at the same datum.
This is the pointwise estimate before taking expectations on the
good event in celfm.
-/

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open scoped BigOperators InnerProductSpace
noncomputable section

/-- The literal local corrector flux response, with W=R-F. -/
theorem cellDualGradient_flux_mean (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) :
    datumMean U (adjointFlux ν (streamOperator U g) (cellDualGradient U g ν hν P)) =
      WithLp.snd P-WithLp.fst (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U) P) :=
  Response.Grid.grid_celflux U g ν hν P

variable (N r : ℕ) (hN : 0<N) (hr : 0<r)

/-- Pointwise celfm, prior to statistical averaging. The only
coefficient assumption is the local coarse upper bound of celdec.
The discrepancy in the second term is the actual local flux block,
not an independently supplied field. -/
theorem sum_tileDualGradient_flux_mean_sq_le
    (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0<ν) (P : Datum2) {s C₀ : ℝ}
    (hs : 0<s) (hC₀ : 0≤C₀)
    (hA : ∀ (q : Fin N × Fin N) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g))
        (datumConstant (smallSquare r hr)) (potZero (smallSquare r hr))
        (solZero (smallSquare r hr)) X) ≤
      C₀*(s*‖WithLp.fst X‖^2+s⁻¹*‖WithLp.snd X‖^2)) :
    let U := largeSquare N r hN hr
    let Q := smallSquare r hr
    let W := cellDualGradient U g ν hν P
    let B := fun q => coarseOperator ν hν (streamOperator Q
      (restrictTileFace N r hN hr q g)) (datumConstant Q) (potZero Q) (solZero Q)
    (∑ q : Fin N × Fin N,tileMass N r hN hr*(s⁻¹*
      ‖datumMean Q (adjointFlux ν (streamOperator Q
        (restrictTileFace N r hN hr q g)) (restrictTileEdge N r hN hr q W))‖^2))≤
      4*C₀*((∑ q : Fin N × Fin N,tileMass N r hN hr*inner ℝ P (B q P))-
        inner ℝ P (coarseOperator ν hν (streamOperator U g)
          (datumConstant U) (potZero U) (solZero U) P))+
      2*s⁻¹*(∑ q : Fin N × Fin N,tileMass N r hN hr*
        ‖WithLp.snd P-WithLp.fst (B q P)‖^2) := by
  dsimp only
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let W := cellDualGradient U g ν hν P
  let gq := fun q => restrictTileFace N r hN hr q g
  let A := fun q => restrictTileEdge N r hN hr q W
  let Z := fun q => cellDualGradient Q (gq q) ν hν P
  let B := fun q => coarseOperator ν hν (streamOperator Q (gq q))
    (datumConstant Q) (potZero Q) (solZero Q)
  let m := tileMass N r hN hr
  let J := fun q => datumMean Q (adjointFlux ν (streamOperator Q (gq q)) (A q))
  let D := fun q => WithLp.snd P-WithLp.fst (B q P)
  have h (q : Fin N × Fin N) :
      s⁻¹*‖J q‖^2≤4*C₀*ν*‖A q-Z q‖^2+2*s⁻¹*‖D q‖^2 := by
    have ht := adjointHarmonic_flux_comparison Q (gq q) ν hν hs hC₀ (hA q)
      (A q) (Z q) (restrictTile_dualGradient_harmonic N r hN hr g ν hν P q)
      (cellDualGradient_harmonic Q (gq q) ν hν P)
    simp only [map_neg,norm_neg] at ht
    rw [cellDualGradient_flux_mean] at ht
    exact ht
  have hgap := tile_coarse_quadratic_gap N r hN hr g ν hν P
  change (∑ q,m*inner ℝ P (B q P))-
    inner ℝ P (coarseOperator ν hν (streamOperator U g)
      (datumConstant U) (potZero U) (solZero U) P)=
    ν*(∑ q,m*‖A q-Z q‖^2) at hgap
  change (∑ q,m*(s⁻¹*‖J q‖^2))≤_
  calc
    _ ≤ ∑ q,m*(4*C₀*ν*‖A q-Z q‖^2+2*s⁻¹*‖D q‖^2) :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (h q)
        (tileMass_nonneg N r hN hr)
    _ = 4*C₀*(ν*(∑ q,m*‖A q-Z q‖^2))+
        2*s⁻¹*(∑ q,m*‖D q‖^2) := by
      have h1 (q : Fin N × Fin N) :
          m*(4*C₀*ν*‖A q-Z q‖^2)=(4*C₀*ν)*(m*‖A q-Z q‖^2) := by ring
      have h2 (q : Fin N × Fin N) :
          m*(2*s⁻¹*‖D q‖^2)=(2*s⁻¹)*(m*‖D q‖^2) := by ring
      simp_rw [mul_add,Finset.sum_add_distrib,h1,h2,← Finset.mul_sum]
      ring
    _ = _ := by rw [← hgap]

end
end SquareIce.FiniteCell.Grid
