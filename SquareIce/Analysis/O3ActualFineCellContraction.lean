/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ActualCellContractionClient
import SquareIce.Analysis.O3FlattenedNormalizedContraction
import SquareIce.InfiniteVolume.NativeO3MaximumMoments

/-!
# Actual cumulative-field client of nested normalized contraction

The nested normalized contraction is instantiated on the literal cumulative
finite-cutoff field at zero cell offset and zero anchor. The native finite-range
construction supplies every scalar integrability and moment input, including
the exceptional-event indicator and the mixed local error. Stationarity
supplies all equal local energy means. A centred representative of the actual
dual gradient is constructed from its membership in the range of the cell
gradient, so no separate potential or zero-mean gauge is assumed.

The remaining hypotheses are the genuine geometric/operator inputs: nested
scale admissibility, the fine-cell coarse bound on the good event, and the
normalized coarse-error budget.  Exact subadditivity supplies every
intermediate-cell bound. The conclusion is a probabilistic contraction for the
actual changing-cell field, not a fixed-cell example or a contraction axiom.
-/

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualFineCellContraction

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The literal cumulative field on the outer cell of the nested partition. -/
noncomputable def actualCumulativeFineCell
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k) :
    Ω → Face (largeSquare N (M * k) hN (Nat.mul_pos hM hk)) → ℝ :=
  anchoredAugmentedCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut)
    (largeSquare N (M * k) hN (Nat.mul_pos hM hk))

/-- Every dual gradient has a centred potential representative. Centring
changes neither its gradient nor its boundary-compatible (non-Dirichlet)
nature. -/
theorem exists_centered_fineCellDualPotential (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∃ z : Vertex U → ℝ, vertexMean U z = 0 ∧
      gradient U z = cellDualGradient U g ν hν P := by
  have hp : cellDualGradient U g ν hν P ∈ pot U :=
    (cellDualGradient_harmonic U g ν hν P).1
  change cellDualGradient U g ν hν P ∈ LinearMap.range (gradient U) at hp
  obtain ⟨z, hz⟩ := hp
  let w : Vertex U → ℝ := fun x => z x - vertexMean U z
  have hmean : vertexMean U w = 0 := by
    unfold vertexMean vertexInner
    simp only [w, mul_one, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      total_vertexWeight]
    rw [← mul_assoc, inv_mul_cancel₀ (area_ne_zero U), one_mul]
    unfold vertexMean vertexInner
    simp only [mul_one, sub_self]
  refine ⟨w, hmean, ?_⟩
  rw [← hz]
  funext e
  cases e <;> simp only [gradient_h, gradient_v, w] <;> ring

/-- Nested normalized contraction on the actual cumulative changing-cell field.
All scalar finite-range and stationarity dependencies of
`integral_nested_dualEnergy_contraction_with_operator_moment` are discharged. -/
theorem actualCumulative_fineCellDualEnergy_contraction
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
    (hL : 2 ≤ N * (M * k))
    (hsmall : 32 * ((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ) ≤ 1 / 4)
    (ν : ℝ) (hν : 0 < ν) {s C₀ ε : ℝ}
    (hs : ν ≤ s) (hC₀ : 0 ≤ C₀)
    {t : ℝ} (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2))
    (good : Set Ω) (hgood : MeasurableSet good)
    (hAfine : ∀ a ∈ good, ∀ (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare k hk)
          (restrictTileFace M k hM hk j
            (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
              (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk a))))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) X) ≤
      C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2))
    (hglobalScale : (k : ℝ) ≤
      Real.sqrt (2 * C₀ * ν / s) * ((N * (M * k) : ℕ) : ℝ))
    (hlocalScale : (k : ℝ) ≤
      Real.sqrt (2 * C₀ * ν / s) * ((M * k : ℕ) : ℝ))
    (herror : (∫ a, ∑ q : Fin N × Fin N,
      tileMass N (M * k) hN (Nat.mul_pos hM hk) *
        ‖normalizedCellCoarse (smallSquare (M * k) (Nat.mul_pos hM hk))
          (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
            (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk a))
          ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ ε ^ 2)
    (hd : 4 * (200 * Real.sqrt (8 * C₀) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) < 1 / 2) :
    let F := cumulativeAugmentedFaceField D hfinite Ncut
    let U := largeSquare N (M * k) hN (Nat.mul_pos hM hk)
    let Q := smallSquare (M * k) (Nat.mul_pos hM hk)
    let g := actualCumulativeFineCell D hfinite Ncut N M k hN hM hk
    let P := datumDiagonalScale t (pair p p)
    let E := fun a => dualCellEnergy U (g a) ν hν P
    let gm := ∫ a, dualCellEnergy Q (anchoredAugmentedCellFaceData F Q a) ν hν P ∂law D
    let a := 1600 * Real.sqrt (8 * C₀)
    let d := 4 * (200 * Real.sqrt (8 * C₀) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ))
    let Mn := Real.sqrt (∫ a, ‖normalizedCellCoarse U (g a) ν hν t‖ ^ 2 ∂law D)
    let R := 16 * (200 * Real.sqrt (8 * C₀) + 64) *
        (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) * ν⁻¹ *
        Real.sqrt (∫ a, SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq
          U (g a) ∂law D) * Mn * ‖p‖ ^ 2 +
      32 * Mn * ‖p‖ ^ 2 * Real.sqrt ((law D).real goodᶜ)
    let K := 16 + a ^ 2 * C₀ / 2
    (∫ a, E a ∂law D) ≤ (K / (K + 1 / 2 - d)) * gm +
      (a ^ 2 / 2 * (ε ^ 2 * ‖p‖ ^ 2) + R) / (K + 1 / 2 - d) := by
  dsimp only
  let F := cumulativeAugmentedFaceField D hfinite Ncut
  let U := largeSquare N (M * k) hN (Nat.mul_pos hM hk)
  let Q := smallSquare (M * k) (Nat.mul_pos hM hk)
  let P := datumDiagonalScale t (pair p p)
  let g := actualCumulativeFineCell D hfinite Ncut N M k hN hM hk
  let gm := ∫ a, dualCellEnergy Q (anchoredAugmentedCellFaceData F Q a) ν hν P ∂law D
  let H := fun a => Real.sqrt
    (SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U (g a))
  have hrange : ∀ σ x, (Set.range (fun ω => F.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  have hstats := actualCumulative_nestedContraction_statistics
    D hfinite Ncut N (M * k) hN (Nat.mul_pos hM hk) ν hν t p
  dsimp only at hstats
  obtain ⟨hElocal, hstat, hglobalInt, hE2, hM2⟩ := hstats
  choose z hmean hz using fun a : Ω =>
    exists_centered_fineCellDualPotential U (g a) ν hν P
  have hH_sq (a : Ω) : H a ^ 2 =
      SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U (g a) :=
    Real.sq_sqrt (SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq_nonneg U (g a))
  have hg : ∀ a x, |g a x| ≤ H a := by
    intro a x
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, hH_sq]
    exact Finset.le_sup' (fun z : Face U => g a z ^ 2) (Finset.mem_univ x)
  have hH0 : ∀ a : Ω, 0 ≤ H a := fun _a => Real.sqrt_nonneg _
  have hH2 : MemLp H 2 (law D) := by
    exact memLp_anchoredAugmentedCellFaceData_ofFiniteRange D F hrange U 2
      (fun v => Real.sqrt
        (SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U v))
  have hFInt : Integrable (good.indicator (fun a =>
      tileActualFluxEnergy N (M * k) hN (Nat.mul_pos hM hk)
        (g a) ν hν t p)) (law D) := by
    apply Integrable.indicator _ hgood
    exact integrable_anchoredAugmentedCellFaceData_ofFiniteRange D F hrange U
      (fun v => tileActualFluxEnergy N (M * k) hN (Nat.mul_pos hM hk) v ν hν t p)
  have hLInt : Integrable (fun a => ν * localizedEdgeEnergy U
      (squareCutoff (N * (M * k)) (Nat.mul_pos hN (Nat.mul_pos hM hk)))
      (cellDualGradient U (g a) ν hν P)) (law D) := by
    exact integrable_anchoredAugmentedCellFaceData_ofFiniteRange D F hrange U
      (fun v => ν * localizedEdgeEnergy U
        (squareCutoff (N * (M * k)) (Nat.mul_pos hN (Nat.mul_pos hM hk)))
        (cellDualGradient U v ν hν P))
  have herrInt : Integrable (fun a => ∑ q : Fin N × Fin N,
      tileMass N (M * k) hN (Nat.mul_pos hM hk) *
        ‖normalizedCellCoarse Q (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
          (g a)) ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2) (law D) := by
    exact integrable_anchoredAugmentedCellFaceData_ofFiniteRange D F hrange U
      (fun v => ∑ q : Fin N × Fin N, tileMass N (M * k) hN (Nat.mul_pos hM hk) *
        ‖normalizedCellCoarse Q (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q v)
          ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2)
  simpa only [hH_sq] using
    (integral_flattened_dualEnergy_contraction_with_operator_moment
      N M k hN hM hk (law D) hL hsmall ν hν hs hC₀ ht hts p gm g
      H z good hgood hg hH0 hz
      (fun a _ha => hmean a) hAfine hglobalScale hlocalScale hElocal hstat
      hglobalInt hE2 hM2 hH2 hFInt hLInt herrInt herror hd)

end

end SquareIce.ComponentBandBridge.O3ActualFineCellContraction
