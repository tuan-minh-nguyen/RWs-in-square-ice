import SquareIce.Analysis.O3NormalizedMomentClient
import SquareIce.Analysis.O3FlattenedNestedPoincare

/-!
# Fine-cell normalized fixed-cutoff contraction

The exact coarse quadratic gap propagates a uniform upper bound from the
fine `k`-cells to the intermediate `M*k`-cells.  The flattened global
Poincare estimate then needs only the full-square scale inequality.  Thus
neither an independently assumed intermediate coarse bound nor the stronger
outer-ratio scale inequality of `O3NestedNormalizedContraction` is needed.
-/

namespace SquareIce.FiniteCell.Grid

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

noncomputable section

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Exact subadditivity transports a uniform coarse quadratic upper bound
from every cell of a literal tiling to their parent cell. -/
theorem coarseQuadratic_le_of_tile_bounds
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0 < ν) {s C₀ : ℝ}
    (hA : ∀ (q : Fin N × Fin N) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g))
        (datumConstant (smallSquare r hr)) (potZero (smallSquare r hr))
        (solZero (smallSquare r hr)) X) ≤
      C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2))
    (X : Datum2) :
    inner ℝ X (coarseOperator ν hν (streamOperator (largeSquare N r hN hr) g)
      (datumConstant (largeSquare N r hN hr)) (potZero (largeSquare N r hN hr))
      (solZero (largeSquare N r hN hr)) X) ≤
    C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2) := by
  calc
    _ ≤ ∑ q : Fin N × Fin N, tileMass N r hN hr *
        inner ℝ X (coarseOperator ν hν
          (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q g))
          (datumConstant (smallSquare r hr)) (potZero (smallSquare r hr))
          (solZero (smallSquare r hr)) X) :=
      tile_coarse_quadratic_le N r hN hr g ν hν X
    _ ≤ ∑ q : Fin N × Fin N, tileMass N r hN hr *
        (C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2)) :=
      Finset.sum_le_sum fun q _ =>
        mul_le_mul_of_nonneg_left (hA q X) (tileMass_nonneg N r hN hr)
    _ = _ := by rw [← Finset.sum_mul, sum_tileMass N r hN hr, one_mul]

variable (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)

/-- Fixed-cell common-measure contraction using only the fine-cell good-event
bound.  The intermediate bound is derived by subadditivity and the global
Poincare estimate uses the flattened fine partition. -/
theorem integral_flattened_dualEnergy_contraction_with_operator_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hL : 2 ≤ N * (M * k))
    (hsmall : 32 * ((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ) ≤ 1 / 4)
    (ν : ℝ) (hν : 0 < ν) {s C₀ ε : ℝ}
    (hs : ν ≤ s) (hC₀ : 0 ≤ C₀)
    {t : ℝ} (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (gm : ℝ)
    (g : Ω → Face (largeSquare N (M * k) hN (Nat.mul_pos hM hk)) → ℝ)
    (H : Ω → ℝ)
    (z : Ω → Vertex (largeSquare N (M * k) hN (Nat.mul_pos hM hk)) → ℝ)
    (G : Set Ω) (hG : MeasurableSet G)
    (hg : ∀ ω x, |g ω x| ≤ H ω) (hH0 : ∀ ω, 0 ≤ H ω)
    (hz : ∀ ω, gradient (largeSquare N (M * k) hN (Nat.mul_pos hM hk)) (z ω) =
      cellDualGradient (largeSquare N (M * k) hN (Nat.mul_pos hM hk)) (g ω) ν hν
        (datumDiagonalScale t (pair p p)))
    (hmean : ∀ ω ∈ G,
      vertexMean (largeSquare N (M * k) hN (Nat.mul_pos hM hk)) (z ω) = 0)
    (hAfine : ∀ ω ∈ G, ∀ (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare k hk)
          (restrictTileFace M k hM hk j
            (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q (g ω))))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) X) ≤
      C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2))
    (hglobalScale : (k : ℝ) ≤
      Real.sqrt (2 * C₀ * ν / s) * ((N * (M * k) : ℕ) : ℝ))
    (hlocalScale : (k : ℝ) ≤
      Real.sqrt (2 * C₀ * ν / s) * ((M * k : ℕ) : ℝ))
    (hElocal : ∀ q : Fin N × Fin N, Integrable
      (fun ω => dualCellEnergy (smallSquare (M * k) (Nat.mul_pos hM hk))
        (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q (g ω)) ν hν
        (datumDiagonalScale t (pair p p))) μ)
    (hstat : ∀ q : Fin N × Fin N,
      (∫ ω, dualCellEnergy (smallSquare (M * k) (Nat.mul_pos hM hk))
        (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q (g ω)) ν hν
        (datumDiagonalScale t (pair p p)) ∂μ) = gm)
    (hglobalInt : Integrable (fun ω =>
      dualCellEnergy (largeSquare N (M * k) hN (Nat.mul_pos hM hk)) (g ω) ν hν
        (datumDiagonalScale t (pair p p))) μ)
    (hE2 : MemLp (fun ω =>
      dualCellEnergy (largeSquare N (M * k) hN (Nat.mul_pos hM hk)) (g ω) ν hν
        (datumDiagonalScale t (pair p p))) 2 μ)
    (hM2 : MemLp (fun ω => ‖normalizedCellCoarse
      (largeSquare N (M * k) hN (Nat.mul_pos hM hk)) (g ω) ν hν t‖) 2 μ)
    (hH2 : MemLp H 2 μ)
    (hFInt : Integrable (G.indicator (fun ω =>
      tileActualFluxEnergy N (M * k) hN (Nat.mul_pos hM hk) (g ω) ν hν t p)) μ)
    (hLInt : Integrable (fun ω => ν * localizedEdgeEnergy
      (largeSquare N (M * k) hN (Nat.mul_pos hM hk))
      (squareCutoff (N * (M * k)) (Nat.mul_pos hN (Nat.mul_pos hM hk)))
      (cellDualGradient (largeSquare N (M * k) hN (Nat.mul_pos hM hk)) (g ω) ν hν
        (datumDiagonalScale t (pair p p)))) μ)
    (herrInt : Integrable (fun ω => ∑ q : Fin N × Fin N,
      tileMass N (M * k) hN (Nat.mul_pos hM hk) *
        ‖normalizedCellCoarse (smallSquare (M * k) (Nat.mul_pos hM hk))
          (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q (g ω)) ν hν t -
            ContinuousLinearMap.id ℝ Datum2‖ ^ 2) μ)
    (herror : (∫ ω, ∑ q : Fin N × Fin N,
      tileMass N (M * k) hN (Nat.mul_pos hM hk) *
        ‖normalizedCellCoarse (smallSquare (M * k) (Nat.mul_pos hM hk))
          (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q (g ω)) ν hν t -
            ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂μ) ≤ ε ^ 2)
    (hd : 4 * (200 * Real.sqrt (8 * C₀) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) < 1 / 2) :
    let E := fun ω => dualCellEnergy
      (largeSquare N (M * k) hN (Nat.mul_pos hM hk)) (g ω) ν hν
      (datumDiagonalScale t (pair p p))
    let gn := ∫ ω, E ω ∂μ
    let a := 1600 * Real.sqrt (8 * C₀)
    let d := 4 * (200 * Real.sqrt (8 * C₀) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ))
    let Mn := Real.sqrt (∫ ω, ‖normalizedCellCoarse
      (largeSquare N (M * k) hN (Nat.mul_pos hM hk)) (g ω) ν hν t‖ ^ 2 ∂μ)
    let R := 16 * (200 * Real.sqrt (8 * C₀) + 64) *
        (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) * ν⁻¹ *
        Real.sqrt (∫ ω, H ω ^ 2 ∂μ) * Mn * ‖p‖ ^ 2 +
      32 * Mn * ‖p‖ ^ 2 * Real.sqrt (μ.real Gᶜ)
    let K := 16 + a ^ 2 * C₀ / 2
    gn ≤ (K / (K + 1 / 2 - d)) * gm +
      (a ^ 2 / 2 * (ε ^ 2 * ‖p‖ ^ 2) + R) / (K + 1 / 2 - d) := by
  dsimp only
  let U := largeSquare N (M * k) hN (Nat.mul_pos hM hk)
  let P := datumDiagonalScale t (pair p p)
  let E := fun ω => dualCellEnergy U (g ω) ν hν P
  let Mn := Real.sqrt (∫ ω, ‖normalizedCellCoarse U (g ω) ν hν t‖ ^ 2 ∂μ)
  let a := 1600 * Real.sqrt (8 * C₀)
  let d := 4 * (200 * Real.sqrt (8 * C₀) + 64) *
    (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ))
  let R₀ := 8 * (200 * Real.sqrt (8 * C₀) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) * ν⁻¹ *
      Real.sqrt (∫ ω, H ω ^ 2 ∂μ) * Real.sqrt (∫ ω, E ω ^ 2 ∂μ) +
    16 * Real.sqrt (∫ ω, E ω ^ 2 ∂μ) * Real.sqrt (μ.real Gᶜ)
  let R := 16 * (200 * Real.sqrt (8 * C₀) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) * ν⁻¹ *
      Real.sqrt (∫ ω, H ω ^ 2 ∂μ) * Mn * ‖p‖ ^ 2 +
    32 * Mn * ‖p‖ ^ 2 * Real.sqrt (μ.real Gᶜ)
  let K := 16 + a ^ 2 * C₀ / 2
  have hs0 : 0 < s := hν.trans_le hs
  have hCsq : (Real.sqrt (8 * C₀)) ^ 2 = 8 * C₀ :=
    Real.sq_sqrt (by positivity)
  have hw (ω : Ω) : gradient U (z ω) ∈
      adjointHarmonic ν (streamOperator U (g ω)) (pot U) (potZero U) := by
    rw [hz ω]
    exact cellDualGradient_harmonic _ _ _ _ _
  have hA : ∀ ω ∈ G, ∀ (q : Fin N × Fin N) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare (M * k) (Nat.mul_pos hM hk))
          (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q (g ω)))
        (datumConstant (smallSquare (M * k) (Nat.mul_pos hM hk)))
        (potZero (smallSquare (M * k) (Nat.mul_pos hM hk)))
        (solZero (smallSquare (M * k) (Nat.mul_pos hM hk))) X) ≤
      C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2) := by
    intro ω hω q X
    exact coarseQuadratic_le_of_tile_bounds M k hM hk
      (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q (g ω)) ν hν
      (hAfine ω hω q) X
  have hglobal : ∀ ω ∈ G, vertexInner U (z ω) (z ω) ≤
      (Real.sqrt (8 * C₀)) ^ 2 * ((N * (M * k) : ℕ) : ℝ) ^ 2 * (ν / s) *
        ‖gradient U (z ω)‖ ^ 2 := by
    intro ω hω
    have hg := flattened_adjointHarmonic_global_poincare_sq
      N M k hN hM hk (g ω) ν hν hs0 hC₀ (z ω) (hw ω)
        (hAfine ω hω) hglobalScale
    have hm := hmean ω hω
    change vertexMean U (z ω) = 0 at hm
    change vertexInner U (fun x => z ω x - vertexMean U (z ω))
      (fun x => z ω x - vertexMean U (z ω)) ≤ _ at hg
    simp only [hm, sub_zero] at hg
    rw [hCsq]
    exact hg
  have hlocal : ∀ ω ∈ G, (∑ q : Fin N × Fin N,
      tileMass N (M * k) hN (Nat.mul_pos hM hk) *
      vertexInner (smallSquare (M * k) (Nat.mul_pos hM hk))
        (fun x => restrictTileVertex N (M * k) hN (Nat.mul_pos hM hk) q (z ω) x -
          vertexMean (smallSquare (M * k) (Nat.mul_pos hM hk))
            (restrictTileVertex N (M * k) hN (Nat.mul_pos hM hk) q (z ω)))
        (fun x => restrictTileVertex N (M * k) hN (Nat.mul_pos hM hk) q (z ω) x -
          vertexMean (smallSquare (M * k) (Nat.mul_pos hM hk))
            (restrictTileVertex N (M * k) hN (Nat.mul_pos hM hk) q (z ω)))) ≤
      (Real.sqrt (8 * C₀)) ^ 2 * ((M * k : ℕ) : ℝ) ^ 2 * (ν / s) *
        ‖gradient U (z ω)‖ ^ 2 := by
    intro ω hω
    have hl := nested_adjointHarmonic_local_poincare_sq N M k hN hM hk
      (g ω) ν hν hs0 hC₀ (z ω) (hw ω) (hAfine ω hω) hlocalScale
    rw [hCsq]
    exact hl
  have hbase := integral_polynomial_cutoff_dualEnergy_contraction
    N (M * k) hN (Nat.mul_pos hM hk) μ hL hsmall ν hν hs
      (Real.sqrt_nonneg _) hC₀ ht hts p gm g H z G hG hg hH0 hz
      hglobal hlocal hElocal hstat hglobalInt hE2 hH2 hFInt hLInt
      (fun ω hω => by
        intro q X
        exact hA ω hω q X)
      herrInt herror hd
  change (∫ ω, E ω ∂μ) ≤ (K / (K + 1 / 2 - d)) * gm +
    (a ^ 2 / 2 * (ε ^ 2 * ‖p‖ ^ 2) + R₀) / (K + 1 / 2 - d) at hbase
  change (∫ ω, E ω ∂μ) ≤ (K / (K + 1 / 2 - d)) * gm +
    (a ^ 2 / 2 * (ε ^ 2 * ‖p‖ ^ 2) + R) / (K + 1 / 2 - d)
  have hmoment := sqrt_integral_dualCellEnergy_normalized_sq_le
    U g ν hν ht p hE2 hM2
  change Real.sqrt (∫ ω, E ω ^ 2 ∂μ) ≤ (2 * ‖p‖ ^ 2) * Mn at hmoment
  have hδ : 0 ≤ ((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ) := by
    have hL0 : 0 < ((N * (M * k) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos hN (Nat.mul_pos hM hk))
    positivity
  have hfirst := mul_le_mul_of_nonneg_left hmoment
    (by positivity : 0 ≤ 8 * (200 * Real.sqrt (8 * C₀) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) * ν⁻¹ *
      Real.sqrt (∫ ω, H ω ^ 2 ∂μ))
  have hsecond := mul_le_mul_of_nonneg_left hmoment
    (by positivity : 0 ≤ 16 * Real.sqrt (μ.real Gᶜ))
  have hR : R₀ ≤ R := by
    dsimp only [R₀, R]
    nlinarith only [hfirst, hsecond]
  have hK : 0 ≤ K := by dsimp only [K, a]; positivity
  have hden : 0 < K + 1 / 2 - d := by
    dsimp only [K, d] at hK hd ⊢
    nlinarith
  have hquot : (a ^ 2 / 2 * (ε ^ 2 * ‖p‖ ^ 2) + R₀) / (K + 1 / 2 - d) ≤
      (a ^ 2 / 2 * (ε ^ 2 * ‖p‖ ^ 2) + R) / (K + 1 / 2 - d) :=
    div_le_div_of_nonneg_right (add_le_add le_rfl hR) hden.le
  exact hbase.trans (add_le_add le_rfl hquot)

end

end SquareIce.FiniteCell.Grid
