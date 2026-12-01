import SquareIce.Analysis.O3NormalizedMomentClient
import SquareIce.Analysis.O3NestedPoincare

/-!
# Nested-Poincare normalized fixed-cutoff contraction

This downstream client uses the separately checked literal nested square
Poincare theorems with outer side `M*k` and fine side `k`.  The outer coarse
bound is precisely the good-event bound already required by the flux
comparison.  Neither the global nor the summed local Poincare estimate is a
premise here; their common constant is `C = sqrt (8*C₀)`.
-/

namespace SquareIce.FiniteCell.Grid

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

noncomputable section

set_option warningAsError true

variable (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)

/-- Fixed-cell common-measure contraction with the normalized coarse
operator moment `M = (∫ ‖B‖²)^(1/2)` displayed explicitly. -/
theorem integral_nested_dualEnergy_contraction_with_operator_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hL : 2 ≤ N*(M*k)) (hsmall : 32*((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ) ≤ 1/4)
    (ν : ℝ) (hν : 0 < ν) {s C₀ ε : ℝ}
    (hs : ν ≤ s) (hC₀ : 0 ≤ C₀)
    {t : ℝ} (ht : t ≠ 0) (hts : t^2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (gm : ℝ)
    (g : Ω → Face (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ) (H : Ω → ℝ)
    (z : Ω → Vertex (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) → ℝ)
    (G : Set Ω) (hG : MeasurableSet G)
    (hg : ∀ ω x, |g ω x| ≤ H ω) (hH0 : ∀ ω, 0 ≤ H ω)
    (hz : ∀ ω, gradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (z ω) =
      cellDualGradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (g ω) ν hν
        (datumDiagonalScale t (pair p p)))
    (hmean : ∀ ω ∈ G, vertexMean (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (z ω) = 0)
    (hAfine : ∀ ω ∈ G, ∀ (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare k hk)
          (restrictTileFace M k hM hk j
            (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q (g ω))))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) X) ≤
      C₀*(s*‖WithLp.fst X‖^2+s⁻¹*‖WithLp.snd X‖^2))
    (hglobalScale : ((M*k : ℕ) : ℝ) ≤
      Real.sqrt (2*C₀*ν/s)*((N*(M*k) : ℕ) : ℝ))
    (hlocalScale : (k : ℝ) ≤
      Real.sqrt (2*C₀*ν/s)*((M*k : ℕ) : ℝ))
    (hElocal : ∀ q : Fin N × Fin N, Integrable
      (fun ω => dualCellEnergy (smallSquare (M*k) (Nat.mul_pos hM hk)) (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q (g ω)) ν hν
        (datumDiagonalScale t (pair p p))) μ)
    (hstat : ∀ q : Fin N × Fin N,
      (∫ ω,dualCellEnergy (smallSquare (M*k) (Nat.mul_pos hM hk)) (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q (g ω)) ν hν
        (datumDiagonalScale t (pair p p)) ∂μ)=gm)
    (hglobalInt : Integrable (fun ω => dualCellEnergy (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (g ω) ν hν
      (datumDiagonalScale t (pair p p))) μ)
    (hE2 : MemLp (fun ω => dualCellEnergy (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (g ω) ν hν
      (datumDiagonalScale t (pair p p))) 2 μ)
    (hM2 : MemLp (fun ω =>
      ‖normalizedCellCoarse (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (g ω) ν hν t‖) 2 μ)
    (hH2 : MemLp H 2 μ)
    (hFInt : Integrable (G.indicator (fun ω =>
      tileActualFluxEnergy N (M*k) hN (Nat.mul_pos hM hk) (g ω) ν hν t p)) μ)
    (hLInt : Integrable (fun ω => ν*localizedEdgeEnergy (largeSquare N (M*k) hN (Nat.mul_pos hM hk))
      (squareCutoff (N*(M*k)) (Nat.mul_pos hN (Nat.mul_pos hM hk)))
      (cellDualGradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (g ω) ν hν
        (datumDiagonalScale t (pair p p)))) μ)
    (hA : ∀ ω ∈ G, ∀ (q : Fin N × Fin N) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare (M*k) (Nat.mul_pos hM hk)) (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q (g ω)))
        (datumConstant (smallSquare (M*k) (Nat.mul_pos hM hk))) (potZero (smallSquare (M*k) (Nat.mul_pos hM hk)))
        (solZero (smallSquare (M*k) (Nat.mul_pos hM hk))) X) ≤
      C₀*(s*‖WithLp.fst X‖^2+s⁻¹*‖WithLp.snd X‖^2))
    (herrInt : Integrable (fun ω =>
      ∑ q : Fin N × Fin N,tileMass N (M*k) hN (Nat.mul_pos hM hk)*
        ‖normalizedCellCoarse (smallSquare (M*k) (Nat.mul_pos hM hk)) (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q (g ω))
          ν hν t-ContinuousLinearMap.id ℝ Datum2‖^2) μ)
    (herror : (∫ ω,∑ q : Fin N × Fin N,tileMass N (M*k) hN (Nat.mul_pos hM hk)*
      ‖normalizedCellCoarse (smallSquare (M*k) (Nat.mul_pos hM hk)) (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q (g ω))
        ν hν t-ContinuousLinearMap.id ℝ Datum2‖^2 ∂μ) ≤ ε^2)
    (hd : 4*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ)) < 1/2) :
    let E := fun ω => dualCellEnergy (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (g ω) ν hν
      (datumDiagonalScale t (pair p p))
    let gn := ∫ ω,E ω ∂μ
    let a := 1600*Real.sqrt (8*C₀)
    let d := 4*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ))
    let Mn := Real.sqrt (∫ ω,
      ‖normalizedCellCoarse (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (g ω) ν hν t‖^2 ∂μ)
    let R := 16*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ))*ν⁻¹*
      Real.sqrt (∫ ω,H ω^2 ∂μ)*Mn*‖p‖^2+
      32*Mn*‖p‖^2*Real.sqrt (μ.real Gᶜ)
    let K := 16+a^2*C₀/2
    gn ≤ (K/(K+1/2-d))*gm+
      (a^2/2*(ε^2*‖p‖^2)+R)/(K+1/2-d) := by
  dsimp only
  let U := largeSquare N (M*k) hN (Nat.mul_pos hM hk)
  let P := datumDiagonalScale t (pair p p)
  let E := fun ω => dualCellEnergy U (g ω) ν hν P
  let Mn := Real.sqrt (∫ ω, ‖normalizedCellCoarse U (g ω) ν hν t‖^2 ∂μ)
  let a := 1600*Real.sqrt (8*C₀)
  let d := 4*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ))
  let R₀ := 8*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ))*ν⁻¹*
    Real.sqrt (∫ ω,H ω^2 ∂μ)*Real.sqrt (∫ ω,E ω^2 ∂μ)+
    16*Real.sqrt (∫ ω,E ω^2 ∂μ)*Real.sqrt (μ.real Gᶜ)
  let R := 16*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ))*ν⁻¹*
    Real.sqrt (∫ ω,H ω^2 ∂μ)*Mn*‖p‖^2+
    32*Mn*‖p‖^2*Real.sqrt (μ.real Gᶜ)
  let K := 16+a^2*C₀/2
  have hs0 : 0 < s := hν.trans_le hs
  have hCsq : (Real.sqrt (8*C₀))^2 = 8*C₀ := Real.sq_sqrt (by positivity)
  have hw (ω : Ω) : gradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (z ω) ∈
      adjointHarmonic ν (streamOperator (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (g ω))
        (pot (largeSquare N (M*k) hN (Nat.mul_pos hM hk)))
        (potZero (largeSquare N (M*k) hN (Nat.mul_pos hM hk))) := by
    rw [hz ω]
    exact cellDualGradient_harmonic _ _ _ _ _
  have hglobal : ∀ ω ∈ G, vertexInner (largeSquare N (M*k) hN (Nat.mul_pos hM hk))
      (z ω) (z ω) ≤ (Real.sqrt (8*C₀))^2*((N*(M*k) : ℕ) : ℝ)^2*(ν/s)*
        ‖gradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (z ω)‖^2 := by
    intro ω hω
    have hg := actual_tiled_adjointHarmonic_poincare_sq_of_scale
      N (M*k) hN (Nat.mul_pos hM hk) (g ω) ν hν hs0 hC₀ (z ω) (hw ω)
        (hA ω hω) hglobalScale
    have hm := hmean ω hω
    change vertexMean (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (z ω) = 0 at hm
    change vertexInner (largeSquare N (M*k) hN (Nat.mul_pos hM hk))
      (fun x => z ω x-vertexMean (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (z ω))
      (fun x => z ω x-vertexMean (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (z ω)) ≤ _ at hg
    simp only [hm,sub_zero] at hg
    rw [hCsq]
    exact hg
  have hlocal : ∀ ω ∈ G, (∑ q : Fin N × Fin N,tileMass N (M*k) hN (Nat.mul_pos hM hk)*
      vertexInner (smallSquare (M*k) (Nat.mul_pos hM hk))
        (fun x => restrictTileVertex N (M*k) hN (Nat.mul_pos hM hk) q (z ω) x-
          vertexMean (smallSquare (M*k) (Nat.mul_pos hM hk))
            (restrictTileVertex N (M*k) hN (Nat.mul_pos hM hk) q (z ω)))
        (fun x => restrictTileVertex N (M*k) hN (Nat.mul_pos hM hk) q (z ω) x-
          vertexMean (smallSquare (M*k) (Nat.mul_pos hM hk))
            (restrictTileVertex N (M*k) hN (Nat.mul_pos hM hk) q (z ω)))) ≤
      (Real.sqrt (8*C₀))^2*((M*k : ℕ) : ℝ)^2*(ν/s)*
        ‖gradient (largeSquare N (M*k) hN (Nat.mul_pos hM hk)) (z ω)‖^2 := by
    intro ω hω
    have hl := nested_adjointHarmonic_local_poincare_sq N M k hN hM hk
      (g ω) ν hν hs0 hC₀ (z ω) (hw ω) (hAfine ω hω) hlocalScale
    rw [hCsq]
    exact hl
  have hbase := integral_polynomial_cutoff_dualEnergy_contraction N (M*k) hN (Nat.mul_pos hM hk) μ hL hsmall
    ν hν hs (Real.sqrt_nonneg _) hC₀ ht hts p gm g H z G hG hg hH0 hz hglobal hlocal hElocal hstat
    hglobalInt hE2 hH2 hFInt hLInt hA herrInt herror hd
  change (∫ ω,E ω ∂μ) ≤ (K/(K+1/2-d))*gm+(a^2/2*(ε^2*‖p‖^2)+R₀)/(K+1/2-d) at hbase
  change (∫ ω,E ω ∂μ) ≤ (K/(K+1/2-d))*gm+(a^2/2*(ε^2*‖p‖^2)+R)/(K+1/2-d)
  have hmoment := sqrt_integral_dualCellEnergy_normalized_sq_le U g ν hν ht p hE2 hM2
  change Real.sqrt (∫ ω,E ω^2 ∂μ) ≤ (2*‖p‖^2)*Mn at hmoment
  have hδ : 0 ≤ ((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ) := by
    have hL0 : 0 < ((N*(M*k) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hN (Nat.mul_pos hM hk))
    positivity
  have hfirst := mul_le_mul_of_nonneg_left hmoment
    (by positivity : 0 ≤ 8*(200*Real.sqrt (8*C₀)+64)*(((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ))*ν⁻¹*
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
