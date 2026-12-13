import SquareIce.Analysis.Contraction.NormalizedMomentClient
import SquareIce.Analysis.Contraction.NestedPoincare

/-!
# Nested-Poincare normalized fixed-cutoff contraction

We apply the coarse Poincaré inequality on the entire square and on
each middle square using the same fine tiles. Subadditivity propagates
the fine-tile matrix bound to the middle squares.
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
theorem integral_nested_dualEnergy_contraction_of_fine_bounds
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
    have hg := nested_adjointHarmonic_global_poincare_sq
      N M k hN hM hk (g ω) ν hν hs0 hC₀ (z ω) (hw ω) (hAfine ω hω) hlocalScale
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
  have hA : ∀ ω ∈ G, ∀ (q : Fin N × Fin N) (X : Datum2),
      inner ℝ X (coarseOperator ν hν (streamOperator (smallSquare (M*k) (Nat.mul_pos hM hk))
        (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q (g ω)))
        (datumConstant (smallSquare (M*k) (Nat.mul_pos hM hk)))
        (potZero (smallSquare (M*k) (Nat.mul_pos hM hk)))
        (solZero (smallSquare (M*k) (Nat.mul_pos hM hk))) X) ≤
      C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2) := by
    intro ω hω q X
    refine (tile_coarse_quadratic_le M k hM hk
      (restrictTileFace N (M*k) hN (Nat.mul_pos hM hk) q (g ω)) ν hν X).trans ?_
    calc
      _ ≤ ∑ _j : Fin M × Fin M, tileMass M k hM hk *
          (C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (hAfine ω hω q j X) (tileMass_nonneg M k hM hk)
      _ = _ := by rw [← Finset.sum_mul, sum_tileMass, one_mul]
  exact integral_polynomial_cutoff_dualEnergy_contraction_with_operator_moment
    N (M*k) hN (Nat.mul_pos hM hk) μ hL hsmall ν hν hs (Real.sqrt_nonneg _) hC₀
    ht hts p gm g H z G hG hg hH0 hz hglobal hlocal hElocal hstat hglobalInt hE2 hM2 hH2
    hFInt hLInt hA herrInt herror hd

/-- The previous formulation of the fixed-cutoff contraction. The fine-tile
bound and the local scale condition suffice for the proof. -/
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
    (_hglobalScale : ((M*k : ℕ) : ℝ) ≤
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
    (_hA : ∀ ω ∈ G, ∀ (q : Fin N × Fin N) (X : Datum2),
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
      (a^2/2*(ε^2*‖p‖^2)+R)/(K+1/2-d) :=
  integral_nested_dualEnergy_contraction_of_fine_bounds N M k hN hM hk μ hL hsmall ν hν
    hs hC₀ ht hts p gm g H z G hG hg hH0 hz hmean hAfine hlocalScale hElocal hstat
    hglobalInt hE2 hM2 hH2 hFInt hLInt herrInt herror hd

end

end SquareIce.FiniteCell.Grid
