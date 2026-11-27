/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualTranslatedFairPhase

/-!
# Fixed-band normalized mean-cell four blocks after dihedral augmentation

This module uses only almost-everywhere actual bands. It lifts the translated
fair-phase conversion from diagonal quadratic forms to arbitrary data, and
identifies the current normalized `centreResponse` with the native AE reversal
response. Height reversal therefore kills both mixed potential/flux blocks
before any four-observable average.

The transpose statement is a change of marked representative, not isotropy of
one fixed marked band. The final equivalence records exactly the additional
same-marked-band compatibility which would be needed for that stronger claim.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual.DihedralFourBlock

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
open TorusLimit

noncomputable section

/-- The fixed-family fair-phase response, with both arbitrary data retained. -/
noncomputable def fairPhaseCentreResponse {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) : ℝ :=
  ∫ τ, centreResponse D.π (phaseObservable B τ) hN ν hν P Q ∂phaseLaw

/-- Off-diagonal fixed-family fair conversion. The proof compares the frozen
representative at `σ` with the representative at the actual integration phase
`τ`; it does not replace the integral by a diagonal family average. -/
theorem fairPhaseCentreResponse_transposedSaturatedData_offDiagonal
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    fairPhaseCentreResponse (transposedSaturatedData B hs htrans σ) hN ν hν
        (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q) =
      fairPhaseCentreResponse B hN ν hν P Q := by
  unfold fairPhaseCentreResponse
  apply integral_congr_ae
  exact ae_of_all _ (fun τ => by
    dsimp only
    rw [phaseObservable_transposedSaturatedData_offDiagonal B hs htrans σ τ]
    exact centreResponse_transposedSaturatedData B hs htrans τ hN ν hν P Q)

/-- Direct fixed-phase `qp` cancellation for the normalized observable
response. This is the native physical height-reversal argument, not a
constant-stream or four-observable calculation. -/
theorem centreResponse_phase_qp_reverse_eq_zero
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    centreResponse μ (phaseObservable B σ) hN ν hν (pair 0 q) (pair p 0) = 0 := by
  exact SquareIce.CelisoReversal.AEPhaseResponse.phaseCentreResponse_qp_reverse_eq_zero
    B hrev σ hN ν hν q p

/-- Direct fixed-phase `pq` cancellation for the normalized observable
response, for arbitrary potential and flux vectors. -/
theorem centreResponse_phase_pq_reverse_eq_zero
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    centreResponse μ (phaseObservable B σ) hN ν hν (pair p 0) (pair 0 q) = 0 := by
  exact SquareIce.CelisoReversal.AEPhaseResponse.phaseCentreResponse_pq_reverse_eq_zero
    B hrev σ hN ν hν p q

/-- The fixed-band fair-phase `qp` block vanishes; no transpose invariance or
four-observable average is used. -/
theorem fairPhaseCentreResponse_qp_reverse_eq_zero
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    fairPhaseCentreResponse B hN ν hν (pair 0 q) (pair p 0) = 0 := by
  unfold fairPhaseCentreResponse
  simp only [centreResponse_phase_qp_reverse_eq_zero B hrev _ hN ν hν, integral_zero]

/-- The fixed-band fair-phase `pq` block vanishes for the same actual band,
cell, mass and law. -/
theorem fairPhaseCentreResponse_pq_reverse_eq_zero
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    fairPhaseCentreResponse B hN ν hν (pair p 0) (pair 0 q) = 0 := by
  unfold fairPhaseCentreResponse
  simp only [centreResponse_phase_pq_reverse_eq_zero B hrev _ hN ν hν, integral_zero]

private def axisDatum : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![SquareOrbit.e0, SquareOrbit.e1]

private def phaseDatum4 : Fin 4 → Datum2 :=
  ![pair SquareOrbit.e0 0, pair SquareOrbit.e1 0,
    pair 0 SquareOrbit.e0, pair 0 SquareOrbit.e1]

/-- The two diagonal potential blocks of one fixed-phase normalized mean cell. -/
noncomputable def phaseCentrePPMatrix {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) (B : AEActualBandData D ι) (σ : Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => centreResponse μ (phaseObservable B σ) hN ν hν
    (pair (axisDatum i) 0) (pair (axisDatum j) 0)

/-- The two diagonal flux blocks of the same normalized mean cell. -/
noncomputable def phaseCentreQQMatrix {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) (B : AEActualBandData D ι) (σ : Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => centreResponse μ (phaseObservable B σ) hN ν hν
    (pair 0 (axisDatum i)) (pair 0 (axisDatum j))

/-- A four-by-four matrix with zero potential/flux coupling, in the literal
coordinate order `(p₀,p₁,q₀,q₁)`. -/
def fourBlock (A C : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![A 0 0, A 0 1, 0, 0],
    ![A 1 0, A 1 1, 0, 0],
    ![0, 0, C 0 0, C 0 1],
    ![0, 0, C 1 0, C 1 1]]

/-- The full matrix of the fixed-band normalized mean-cell response. -/
noncomputable def phaseCentreMatrix4 {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) (B : AEActualBandData D ι) (σ : Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => centreResponse μ (phaseObservable B σ) hN ν hν
    (phaseDatum4 i) (phaseDatum4 j)

/-- Exact normalized four-block evaluation on one actual fixed band: the
`pp/qq` entries are retained unevaluated and all eight mixed entries vanish.
No scalarity of the remaining diagonal blocks is asserted. -/
theorem phaseCentreMatrix4_eq_fourBlock
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    phaseCentreMatrix4 μ B σ hN ν hν =
      fourBlock (phaseCentrePPMatrix μ B σ hN ν hν)
        (phaseCentreQQMatrix μ B σ hN ν hν) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseCentreMatrix4, phaseDatum4, fourBlock, phaseCentrePPMatrix,
      phaseCentreQQMatrix, axisDatum,
      centreResponse_phase_qp_reverse_eq_zero B hrev σ hN ν hν,
      centreResponse_phase_pq_reverse_eq_zero B hrev σ hN ν hν]

/-- Exact missing-input criterion at the fair-phase level. Equality of the
original and transposed marked families on all data is equivalent to transpose
covariance of the original fixed-band response itself. No side is assumed. -/
theorem fairPhase_sameMarked_response_iff_original_transpose_covariance
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    (∀ P Q : Datum2,
      fairPhaseCentreResponse (transposedSaturatedData B hs htrans σ)
        hN ν hν P Q = fairPhaseCentreResponse B hN ν hν P Q) ↔
    (∀ P Q : Datum2,
      fairPhaseCentreResponse B hN ν hν
        (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q) =
      fairPhaseCentreResponse B hN ν hν P Q) := by
  constructor
  · intro hsame P Q
    exact (hsame (pairEquiv transposeDatumAxis P)
      (pairEquiv transposeDatumAxis Q)).symm.trans
      (fairPhaseCentreResponse_transposedSaturatedData_offDiagonal
        B hs htrans σ hN ν hν P Q)
  · intro hiso P Q
    have hT := fairPhaseCentreResponse_transposedSaturatedData_offDiagonal
      B hs htrans σ hN ν hν (pairEquiv transposeDatumAxis P)
        (pairEquiv transposeDatumAxis Q)
    simp only [_root_.SquareIce.ComponentBandBridge.AEActualBandData.pairEquiv_transposeDatumAxis_involutive] at hT
    exact hT.trans (hiso P Q)

end
end SquareIce.CelisoDuality.AEChangingCellResidual.DihedralFourBlock
