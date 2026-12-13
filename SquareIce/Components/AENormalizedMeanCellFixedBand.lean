/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualDihedralFourBlock
import SquareIce.Components.AEMeanCellDuality
import SquareIce.Analysis.FiniteCell.CellGlobalAverage

/-!
# Fixed-band normalized mean-cell blocks and cross-datum fair transport

The matrix below is the actual environment/uniform-offset `centreResponse` of
one AE band at one phase, in the native potential/flux coordinate axes. It is
not the four-observable orbit average. Height reversal gives the two mixed
blocks, while one-phase duality gives a strictly positive pure-flux entry and
an aligned `pp/qq` product bound.

The fixed-phase fair transport is also extended from diagonal quadratic
samples to arbitrary data `P,Q`. This is a conversion between the reanchored
transposed band and the original band with the transpose still acting on the
data; it is not same-marked-cell isotropy or a scalar `celiso` evaluation.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose
open SquareIce.CelisoTranspose.BandResponse
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralComparison
open SquareIce.CelisoDuality.AEChangingCellResidual.TranslatedFairPhase
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoDuality.AEMeanCell
open TorusLimit

noncomputable section

/-- Native potential/flux axes. The first summand is the potential block and
the second is the flux block. -/
def nativeMeanCellBasis : Fin 2 ⊕ Fin 2 → Datum2
  | Sum.inl i => pair (![CelisoTranspose.SquareOrbit.e0,
      CelisoTranspose.SquareOrbit.e1] i) 0
  | Sum.inr j => pair 0 (![CelisoTranspose.SquareOrbit.e0,
      CelisoTranspose.SquareOrbit.e1] j)

private lemma nativeMeanCell_e0_eq_single :
    CelisoTranspose.SquareOrbit.e0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  fin_cases i <;> rfl

private lemma nativeMeanCell_e1_eq_single :
    CelisoTranspose.SquareOrbit.e1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  fin_cases i <;> rfl

/-- These are precisely the canonical orthonormal potential/flux basis
vectors, not a response-dependent change of coordinates. -/
theorem nativeMeanCellBasis_eq_datum2Basis (k : Fin 2 ⊕ Fin 2) :
    nativeMeanCellBasis k = datum2Basis k := by
  rcases k with k | k
  · fin_cases k <;> simp [nativeMeanCellBasis, datum2Basis_inl,
      nativeMeanCell_e0_eq_single, nativeMeanCell_e1_eq_single]
  · fin_cases k <;> simp [nativeMeanCellBasis, datum2Basis_inr,
      nativeMeanCell_e0_eq_single, nativeMeanCell_e1_eq_single]

/-- The actual normalized mean-cell response matrix at one fixed band and
phase. No spatial-orbit averaging occurs in this definition. -/
noncomputable def normalizedMeanCellMatrix {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) (B : AEActualBandData D ι) (σ : Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fun i j => centreResponse μ (phaseObservable B σ) hN ν hν
    (nativeMeanCellBasis i) (nativeMeanCellBasis j)

/-- The normalized matrix uses exactly the older one-phase response, exposing
that the duality and reversal inputs have the same cell normalization. -/
theorem normalizedMeanCellMatrix_apply {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) (B : AEActualBandData D ι) (σ : Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i j : Fin 2 ⊕ Fin 2) :
    normalizedMeanCellMatrix μ B σ hN ν hν i j =
      phaseCentreResponse μ B σ hN ν hν
        (nativeMeanCellBasis i) (nativeMeanCellBasis j) := rfl

/-- Potential-row/flux-column block: every native matrix entry vanishes under
height-reversal invariance, for the actual fixed band rather than its orbit. -/
theorem normalizedMeanCellMatrix_potentialRow_fluxColumn_reverse_eq_zero
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i j : Fin 2) :
    normalizedMeanCellMatrix μ B σ hN ν hν (Sum.inl i) (Sum.inr j) = 0 := by
  rw [normalizedMeanCellMatrix_apply]
  exact phaseCentreResponse_pq_reverse_eq_zero B hrev σ hN ν hν _ _

/-- Flux-row/potential-column block: the other mixed block also vanishes
entrywise before any phase average. -/
theorem normalizedMeanCellMatrix_fluxRow_potentialColumn_reverse_eq_zero
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i j : Fin 2) :
    normalizedMeanCellMatrix μ B σ hN ν hν (Sum.inr i) (Sum.inl j) = 0 := by
  rw [normalizedMeanCellMatrix_apply]
  exact phaseCentreResponse_qp_reverse_eq_zero B hrev σ hN ν hν _ _

/-- The fixed-band normalized response matrix is symmetric. -/
theorem normalizedMeanCellMatrix_isSymm {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) (B : AEActualBandData D ι) (σ : Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    (normalizedMeanCellMatrix μ B σ hN ν hν).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  exact centreResponse_symm μ (phaseObservable B σ) hN ν hν _ _

/-- Strictly positive pure-flux `00` response of the same fixed-band matrix,
obtained from one-phase duality rather than from a positivity hypothesis. -/
theorem normalizedMeanCellMatrix_qq00_pos {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    (B : AEActualBandData D ι) (σ : Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    0 < normalizedMeanCellMatrix μ B σ hN ν hν (Sum.inr 0) (Sum.inr 0) := by
  rw [normalizedMeanCellMatrix_apply]
  exact phaseCentreResponse_qq00_pos μ B σ hN ν hν

/-- The aligned `pp/qq` product bound for the actual fixed-band matrix. -/
theorem one_le_normalizedMeanCellMatrix_pp00_mul_qq00
    {D : StationaryModel} {ι : Type*} (μ : Measure Environment)
    [IsProbabilityMeasure μ] (B : AEActualBandData D ι) (σ : Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    1 ≤ normalizedMeanCellMatrix μ B σ hN ν hν (Sum.inl 0) (Sum.inl 0) *
      normalizedMeanCellMatrix μ B σ hN ν hν (Sum.inr 0) (Sum.inr 0) := by
  simp only [normalizedMeanCellMatrix_apply, nativeMeanCellBasis,
    Matrix.cons_val_zero]
  exact one_le_phaseCentreResponse_pp00_mul_qq00 μ B σ hN ν hν

/-- In particular the fixed-band normalized matrix is nonzero. -/
theorem normalizedMeanCellMatrix_ne_zero {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    (B : AEActualBandData D ι) (σ : Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    normalizedMeanCellMatrix μ B σ hN ν hν ≠ 0 := by
  intro hzero
  have hpos := normalizedMeanCellMatrix_qq00_pos μ B σ hN ν hν
  have hentry := congrFun (congrFun hzero (Sum.inr 0)) (Sum.inr 0)
  rw [hentry] at hpos
  exact lt_irrefl 0 hpos

/-- Fixed-phase fair transport for genuinely distinct response data. The
source phase `σ` remains fixed while `τ` is integrated. Transposition of both
data is retained on the transposed-band side. -/
theorem integral_phaseCentreResponse_transposedSaturatedData_fixedPhase_crossDatum
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    (∫ τ, centreResponse D.π
        (phaseObservable (transposedSaturatedData B hs htrans σ) τ) hN ν hν
        (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q)
        ∂phaseLaw) =
      ∫ τ, centreResponse D.π (phaseObservable B τ) hN ν hν P Q ∂phaseLaw := by
  exact DihedralFourBlock.fairPhaseCentreResponse_transposedSaturatedData_offDiagonal
    B hs htrans σ hN ν hν P Q

end
end SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
