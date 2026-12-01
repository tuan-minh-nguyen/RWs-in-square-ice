import SquareIce.Analysis.O3FinalExpectation

/- Literal downstream client: the complete actual statement is consumed,
rather than merely checked by name or recreated as an assumption. -/
namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal
noncomputable section
variable (N r : ℕ) (hN : 0 < N) (hr : 0 < r)

example
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hL : 2 ≤ N*r) (hsmall : 32*(r : ℝ)/((N*r : ℕ) : ℝ) ≤ 1/4)
    (ν : ℝ) (hν : 0 < ν) {s C C₀ ε : ℝ}
    (hs : ν ≤ s) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    {t : ℝ} (ht : t ≠ 0) (hts : t^2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (gm : ℝ)
    (g : Ω → Face (largeSquare N r hN hr) → ℝ) (H : Ω → ℝ)
    (z : Ω → Vertex (largeSquare N r hN hr) → ℝ)
    (G : Set Ω) (hG : MeasurableSet G)
    (hg : ∀ ω x, |g ω x| ≤ H ω) (hH0 : ∀ ω, 0 ≤ H ω)
    (hz : ∀ ω, gradient (largeSquare N r hN hr) (z ω) =
      cellDualGradient (largeSquare N r hN hr) (g ω) ν hν
        (datumDiagonalScale t (pair p p)))
    (hglobal : ∀ ω ∈ G, vertexInner (largeSquare N r hN hr) (z ω) (z ω) ≤
      C^2*((N*r : ℕ) : ℝ)^2*(ν/s)*
        ‖gradient (largeSquare N r hN hr) (z ω)‖^2)
    (hlocal : ∀ ω ∈ G, (∑ q : Fin N × Fin N,tileMass N r hN hr*
      vertexInner (smallSquare r hr)
        (fun x => restrictTileVertex N r hN hr q (z ω) x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q (z ω)))
        (fun x => restrictTileVertex N r hN hr q (z ω) x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q (z ω)))) ≤
      C^2*(r : ℝ)^2*(ν/s)*‖gradient (largeSquare N r hN hr) (z ω)‖^2)
    (hElocal : ∀ q : Fin N × Fin N, Integrable
      (fun ω => dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)) ν hν
        (datumDiagonalScale t (pair p p))) μ)
    (hstat : ∀ q : Fin N × Fin N,
      (∫ ω,dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)) ν hν
        (datumDiagonalScale t (pair p p)) ∂μ)=gm)
    (hglobalInt : Integrable (fun ω => dualCellEnergy (largeSquare N r hN hr) (g ω) ν hν
      (datumDiagonalScale t (pair p p))) μ)
    (hE2 : MemLp (fun ω => dualCellEnergy (largeSquare N r hN hr) (g ω) ν hν
      (datumDiagonalScale t (pair p p))) 2 μ)
    (hH2 : MemLp H 2 μ)
    (hFInt : Integrable (G.indicator (fun ω =>
      tileActualFluxEnergy N r hN hr (g ω) ν hν t p)) μ)
    (hLInt : Integrable (fun ω => ν*localizedEdgeEnergy (largeSquare N r hN hr)
      (squareCutoff (N*r) (Nat.mul_pos hN hr))
      (cellDualGradient (largeSquare N r hN hr) (g ω) ν hν
        (datumDiagonalScale t (pair p p)))) μ)
    (hA : ∀ ω ∈ G, ∀ (q : Fin N × Fin N) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)))
        (datumConstant (smallSquare r hr)) (potZero (smallSquare r hr))
        (solZero (smallSquare r hr)) X) ≤
      C₀*(s*‖WithLp.fst X‖^2+s⁻¹*‖WithLp.snd X‖^2))
    (herrInt : Integrable (fun ω =>
      ∑ q : Fin N × Fin N,tileMass N r hN hr*
        ‖normalizedCellCoarse (smallSquare r hr) (restrictTileFace N r hN hr q (g ω))
          ν hν t-ContinuousLinearMap.id ℝ Datum2‖^2) μ)
    (herror : (∫ ω,∑ q : Fin N × Fin N,tileMass N r hN hr*
      ‖normalizedCellCoarse (smallSquare r hr) (restrictTileFace N r hN hr q (g ω))
        ν hν t-ContinuousLinearMap.id ℝ Datum2‖^2 ∂μ) ≤ ε^2)
    (hd : 4*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ)) < 1/2) :
    let E := fun ω => dualCellEnergy (largeSquare N r hN hr) (g ω) ν hν
      (datumDiagonalScale t (pair p p))
    let gn := ∫ ω,E ω ∂μ
    let a := 1600*C
    let d := 4*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))
    let R := 8*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*ν⁻¹*
      Real.sqrt (∫ ω,H ω^2 ∂μ)*Real.sqrt (∫ ω,E ω^2 ∂μ)+
      16*Real.sqrt (∫ ω,E ω^2 ∂μ)*Real.sqrt (μ.real Gᶜ)
    let K := 16+a^2*C₀/2
    gn ≤ (K/(K+1/2-d))*gm+
      (a^2/2*(ε^2*‖p‖^2)+R)/(K+1/2-d) := by
  exact integral_polynomial_cutoff_dualEnergy_contraction N r hN hr μ hL hsmall ν hν hs hC hC₀
    ht hts p gm g H z G hG hg hH0 hz hglobal hlocal hElocal hstat hglobalInt hE2 hH2
    hFInt hLInt hA herrInt herror hd

end
end SquareIce.FiniteCell.Grid
