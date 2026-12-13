import SquareIce.Analysis.Contraction.NormalizedMoment

/-!
# The fixed-cutoff contraction with the manuscript's `M_n` error

This is a literal downstream client of
`integral_polynomial_cutoff_dualEnergy_contraction`.  The only new
statistical input is square-integrability of the norm of the actual
normalized coarse operator on the large cell.  It replaces the abstract
second-moment factor in both remainder terms, retaining all other inputs
and the previously proved constants.
-/

namespace SquareIce.FiniteCell.Grid

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

noncomputable section

set_option warningAsError true

variable (N r : ℕ) (hN : 0 < N) (hr : 0 < r)

/-- Fixed-cell common-measure contraction with the normalized coarse
operator moment `M = (∫ ‖B‖²)^(1/2)` displayed explicitly. -/
theorem integral_polynomial_cutoff_dualEnergy_contraction_with_operator_moment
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
    (hM2 : MemLp (fun ω =>
      ‖normalizedCellCoarse (largeSquare N r hN hr) (g ω) ν hν t‖) 2 μ)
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
    let M := Real.sqrt (∫ ω,
      ‖normalizedCellCoarse (largeSquare N r hN hr) (g ω) ν hν t‖^2 ∂μ)
    let R := 16*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*ν⁻¹*
      Real.sqrt (∫ ω,H ω^2 ∂μ)*M*‖p‖^2+
      32*M*‖p‖^2*Real.sqrt (μ.real Gᶜ)
    let K := 16+a^2*C₀/2
    gn ≤ (K/(K+1/2-d))*gm+
      (a^2/2*(ε^2*‖p‖^2)+R)/(K+1/2-d) := by
  dsimp only
  let U := largeSquare N r hN hr
  let P := datumDiagonalScale t (pair p p)
  let E := fun ω => dualCellEnergy U (g ω) ν hν P
  let M := Real.sqrt (∫ ω, ‖normalizedCellCoarse U (g ω) ν hν t‖^2 ∂μ)
  let a := 1600*C
  let d := 4*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))
  let R₀ := 8*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*ν⁻¹*
    Real.sqrt (∫ ω,H ω^2 ∂μ)*Real.sqrt (∫ ω,E ω^2 ∂μ)+
    16*Real.sqrt (∫ ω,E ω^2 ∂μ)*Real.sqrt (μ.real Gᶜ)
  let R := 16*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*ν⁻¹*
    Real.sqrt (∫ ω,H ω^2 ∂μ)*M*‖p‖^2+
    32*M*‖p‖^2*Real.sqrt (μ.real Gᶜ)
  let K := 16+a^2*C₀/2
  have hbase := integral_polynomial_cutoff_dualEnergy_contraction N r hN hr μ hL hsmall
    ν hν hs hC hC₀ ht hts p gm g H z G hG hg hH0 hz hglobal hlocal hElocal hstat
    hglobalInt hE2 hH2 hFInt hLInt hA herrInt herror hd
  change (∫ ω,E ω ∂μ) ≤ (K/(K+1/2-d))*gm+(a^2/2*(ε^2*‖p‖^2)+R₀)/(K+1/2-d) at hbase
  change (∫ ω,E ω ∂μ) ≤ (K/(K+1/2-d))*gm+(a^2/2*(ε^2*‖p‖^2)+R)/(K+1/2-d)
  have hmoment := sqrt_integral_dualCellEnergy_normalized_sq_le U g ν hν ht p hE2 hM2
  change Real.sqrt (∫ ω,E ω^2 ∂μ) ≤ (2*‖p‖^2)*M at hmoment
  have hδ : 0 ≤ (r : ℝ)/((N*r : ℕ) : ℝ) := by
    have hL0 : 0 < ((N*r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hN hr)
    positivity
  have hfirst := mul_le_mul_of_nonneg_left hmoment
    (by positivity : 0 ≤ 8*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*ν⁻¹*
      Real.sqrt (∫ ω,H ω^2 ∂μ))
  have hsecond := mul_le_mul_of_nonneg_left hmoment
    (by positivity : 0 ≤ 16*Real.sqrt (μ.real Gᶜ))
  have hR : R₀ ≤ R := by
    dsimp only [R₀,R]
    nlinarith only [hfirst,hsecond]
  have hK : 0 ≤ K := by dsimp only [K,a]; positivity
  have hden : 0 < K+1/2-d := by dsimp only [K,d] at hK hd ⊢; nlinarith
  have hquot : (a^2/2*(ε^2*‖p‖^2)+R₀)/(K+1/2-d) ≤
      (a^2/2*(ε^2*‖p‖^2)+R)/(K+1/2-d) :=
    div_le_div_of_nonneg_right (add_le_add le_rfl hR) hden.le
  exact hbase.trans (add_le_add le_rfl hquot)

end

end SquareIce.FiniteCell.Grid
