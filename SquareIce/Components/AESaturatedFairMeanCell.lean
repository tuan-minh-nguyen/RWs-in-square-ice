/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualDihedralFourBlock
import SquareIce.Components.AEFourfoldMeanCellAssembly

/-!
# Fair four-block response of a saturated all-odd band

The fourfold response is evaluated, rather than merely asserted to be scalar.
Its pp and qq scalars are one half of the corresponding two-axis traces of the
source band's fair centre response. Both mixed blocks vanish by height
reversal. For a fixed transposed saturated representative, the new
off-diagonal phase identity gives equality of the whole evaluated four-block
with that of the source band, for arbitrary matrix entries.

This is a finite-normalized-cell/fair-phase statement. It is not a changing-
scale `celiso` limit or a physical-response evaluation.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AESaturatedFairMeanCell

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose
open SquareIce.CelisoTranspose.BandResponse
open SquareIce.CelisoTranspose.DihedralObservable
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralComparison
open SquareIce.CelisoDuality.AEChangingCellResidual.TranslatedFairPhase
open SquareIce.CelisoDuality.AEFourfoldMeanCell
open TorusLimit

noncomputable section

local instance aeSaturatedFairMeanCellOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The actual fair-phase integral of a normalized centre-response entry. -/
noncomputable def fairCentreResponse {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) : ℝ :=
  ∫ σ, centreResponse D.π (phaseObservable B σ) hN ν hν P Q ∂phaseLaw

/-- The fair-phase integral of the common four-observable response. -/
noncomputable def fairOrbitMean {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) : ℝ :=
  ∫ σ, observableOrbitMean D.π (phaseObservable B σ) hN ν hν P Q ∂phaseLaw

/-- Fair-phase normalized local `F+R` energy of the actual joint cell-data
map, including its physical source, origin anchors, offsets, and cell weight. -/
noncomputable def fairLocalEnergy {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : ℝ :=
  ∫ σ, ν * (localGradientMoment (squareRect N hN)
      (phaseJointCellDataMap B σ (squareRect N hN) 0)
      (D.π.prod (offsetLaw (squareRect N hN))) ν hν P +
    localResidualMoment (squareRect N hN)
      (phaseJointCellDataMap B σ (squareRect N hN) 0)
      (D.π.prod (offsetLaw (squareRect N hN))) ν hν P) ∂phaseLaw

/-- The corresponding fair-phase normalized dual-residual `F-R` second
moment; the mean-datum correction is proved below, not discarded. -/
noncomputable def fairLocalDifference {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : ℝ :=
  ∫ σ, ν * localDifferenceMoment (squareRect N hN)
    (phaseJointCellDataMap B σ (squareRect N hN) 0)
    (D.π.prod (offsetLaw (squareRect N hN))) ν hν P ∂phaseLaw

/-- The four real two-by-two blocks. `pq` has potential row and flux column;
`qp` has flux row and potential column, consistently with `pair p q`. -/
@[ext] structure FourBlock where
  pp : Matrix (Fin 2) (Fin 2) ℝ
  pq : Matrix (Fin 2) (Fin 2) ℝ
  qp : Matrix (Fin 2) (Fin 2) ℝ
  qq : Matrix (Fin 2) (Fin 2) ℝ

/-- The full normalized mean-cell four-block of one actual band. -/
noncomputable def fairFourBlock {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) : FourBlock where
  pp i j := fairOrbitMean B hN ν hν
    (pair (![e0, e1] i) 0) (pair (![e0, e1] j) 0)
  pq i j := fairOrbitMean B hN ν hν
    (pair (![e0, e1] i) 0) (pair 0 (![e0, e1] j))
  qp i j := fairOrbitMean B hN ν hν
    (pair 0 (![e0, e1] i)) (pair (![e0, e1] j) 0)
  qq i j := fairOrbitMean B hN ν hν
    (pair 0 (![e0, e1] i)) (pair 0 (![e0, e1] j))

/-- The exact pp scalar, retained as an integral over the original normalized
cell rather than replaced by an assumed constant. -/
noncomputable def ppFairScalar {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) : ℝ :=
  (fairCentreResponse B hN ν hν (pair e0 0) (pair e0 0) +
    fairCentreResponse B hN ν hν (pair e1 0) (pair e1 0)) / 2

/-- The exact qq scalar, with the same offsets, cell weight, and phase law. -/
noncomputable def qqFairScalar {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) : ℝ :=
  (fairCentreResponse B hN ν hν (pair 0 e0) (pair 0 e0) +
    fairCentreResponse B hN ν hν (pair 0 e1) (pair 0 e1)) / 2

/-- The evaluated diagonal four-block, with no mixed-block or scalarity
premise in its definition. -/
noncomputable def evaluatedFourBlock {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) : FourBlock where
  pp := ppFairScalar B hN ν hν • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  pq := 0
  qp := 0
  qq := qqFairScalar B hN ν hν • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma phase_integral_eq_two_sector_average (f : Phase → ℝ) :
    (∫ σ, f σ ∂phaseLaw) = (f 0 + f 1) / 2 := by
  rw [phaseLaw, PMF.integral_eq_sum]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp [PMF.uniformOfFintype_apply, Finset.sum_insert, Finset.mem_singleton]
  ring

private lemma observableOrbitMean_pp00_half_trace
    (H : FaceObservable) {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    observableOrbitMean μ H hN ν hν (pair e0 0) (pair e0 0) =
      (centreResponse μ H hN ν hν (pair e0 0) (pair e0 0) +
        centreResponse μ H hN ν hν (pair e1 0) (pair e1 0)) / 2 := by
  have hR00 := centreResponse_reflect_pp H hreflect hN ν hν e0 e0
  simp only [reflect_e0, pair_neg_zero, centreResponse_neg_left,
    centreResponse_neg_right', neg_neg] at hR00
  have hR11 := centreResponse_reflect_pp H hreflect hN ν hν e1 e1
  simp only [reflect_e1] at hR11
  have hT00 := centreResponse_transpose_pp H htrans hN ν hν e1 e1
  simp only [transpose_e1'] at hT00
  have hQ00 := centreResponse_transpose_pp (reflectObservable H) htrans hN ν hν e1 e1
  simp only [transpose_e1'] at hQ00
  have hQ00' := hQ00.trans hR11
  unfold observableOrbitMean
  rw [hR00, hT00, hQ00']
  ring

private lemma observableOrbitMean_pp11_half_trace
    (H : FaceObservable) {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    observableOrbitMean μ H hN ν hν (pair e1 0) (pair e1 0) =
      (centreResponse μ H hN ν hν (pair e0 0) (pair e0 0) +
        centreResponse μ H hN ν hν (pair e1 0) (pair e1 0)) / 2 := by
  have hR00 := centreResponse_reflect_pp H hreflect hN ν hν e0 e0
  simp only [reflect_e0, pair_neg_zero, centreResponse_neg_left,
    centreResponse_neg_right', neg_neg] at hR00
  have hR11 := centreResponse_reflect_pp H hreflect hN ν hν e1 e1
  simp only [reflect_e1] at hR11
  have hT11 := centreResponse_transpose_pp H htrans hN ν hν e0 e0
  simp only [transpose_e0'] at hT11
  have hQ11 := centreResponse_transpose_pp (reflectObservable H) htrans hN ν hν e0 e0
  simp only [transpose_e0'] at hQ11
  have hQ11' := hQ11.trans hR00
  unfold observableOrbitMean
  rw [hR11, hT11, hQ11']
  ring

private lemma observableOrbitMean_qq00_half_trace
    (H : FaceObservable) {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    observableOrbitMean μ H hN ν hν (pair 0 e0) (pair 0 e0) =
      (centreResponse μ H hN ν hν (pair 0 e0) (pair 0 e0) +
        centreResponse μ H hN ν hν (pair 0 e1) (pair 0 e1)) / 2 := by
  have hR00 := centreResponse_reflect_qq H hreflect hN ν hν e0 e0
  simp only [reflect_e0, pair_zero_neg, centreResponse_neg_left,
    centreResponse_neg_right', neg_neg] at hR00
  have hR11 := centreResponse_reflect_qq H hreflect hN ν hν e1 e1
  simp only [reflect_e1] at hR11
  have hT00 := centreResponse_transpose_qq H htrans hN ν hν e1 e1
  simp only [transpose_e1'] at hT00
  have hQ00 := centreResponse_transpose_qq (reflectObservable H) htrans hN ν hν e1 e1
  simp only [transpose_e1'] at hQ00
  have hQ00' := hQ00.trans hR11
  unfold observableOrbitMean
  rw [hR00, hT00, hQ00']
  ring

private lemma observableOrbitMean_qq11_half_trace
    (H : FaceObservable) {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    observableOrbitMean μ H hN ν hν (pair 0 e1) (pair 0 e1) =
      (centreResponse μ H hN ν hν (pair 0 e0) (pair 0 e0) +
        centreResponse μ H hN ν hν (pair 0 e1) (pair 0 e1)) / 2 := by
  have hR00 := centreResponse_reflect_qq H hreflect hN ν hν e0 e0
  simp only [reflect_e0, pair_zero_neg, centreResponse_neg_left,
    centreResponse_neg_right', neg_neg] at hR00
  have hR11 := centreResponse_reflect_qq H hreflect hN ν hν e1 e1
  simp only [reflect_e1] at hR11
  have hT11 := centreResponse_transpose_qq H htrans hN ν hν e0 e0
  simp only [transpose_e0'] at hT11
  have hQ11 := centreResponse_transpose_qq (reflectObservable H) htrans hN ν hν e0 e0
  simp only [transpose_e0'] at hQ11
  have hQ11' := hQ11.trans hR00
  unfold observableOrbitMean
  rw [hR11, hT11, hQ11']
  ring

private lemma fairOrbitMean_pp00_eq {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairOrbitMean B hN ν hν (pair e0 0) (pair e0 0) = ppFairScalar B hN ν hν := by
  simp only [fairOrbitMean, fairCentreResponse, ppFairScalar,
    phase_integral_eq_two_sector_average]
  rw [observableOrbitMean_pp00_half_trace (phaseObservable B 0) hreflect htrans hN ν hν,
    observableOrbitMean_pp00_half_trace (phaseObservable B 1) hreflect htrans hN ν hν]
  ring

private lemma fairOrbitMean_pp11_eq {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairOrbitMean B hN ν hν (pair e1 0) (pair e1 0) = ppFairScalar B hN ν hν := by
  simp only [fairOrbitMean, fairCentreResponse, ppFairScalar,
    phase_integral_eq_two_sector_average]
  rw [observableOrbitMean_pp11_half_trace (phaseObservable B 0) hreflect htrans hN ν hν,
    observableOrbitMean_pp11_half_trace (phaseObservable B 1) hreflect htrans hN ν hν]
  ring

private lemma fairOrbitMean_qq00_eq {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairOrbitMean B hN ν hν (pair 0 e0) (pair 0 e0) = qqFairScalar B hN ν hν := by
  simp only [fairOrbitMean, fairCentreResponse, qqFairScalar,
    phase_integral_eq_two_sector_average]
  rw [observableOrbitMean_qq00_half_trace (phaseObservable B 0) hreflect htrans hN ν hν,
    observableOrbitMean_qq00_half_trace (phaseObservable B 1) hreflect htrans hN ν hν]
  ring

private lemma fairOrbitMean_qq11_eq {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairOrbitMean B hN ν hν (pair 0 e1) (pair 0 e1) = qqFairScalar B hN ν hν := by
  simp only [fairOrbitMean, fairCentreResponse, qqFairScalar,
    phase_integral_eq_two_sector_average]
  rw [observableOrbitMean_qq11_half_trace (phaseObservable B 0) hreflect htrans hN ν hν,
    observableOrbitMean_qq11_half_trace (phaseObservable B 1) hreflect htrans hN ν hν]
  ring

private lemma fairOrbitMean_pp01_zero {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairOrbitMean B hN ν hν (pair e0 0) (pair e1 0) = 0 := by
  simp only [fairOrbitMean, phase_integral_eq_two_sector_average,
    observableOrbitMean_pp01_zero _ hreflect htrans hN ν hν]
  ring

private lemma fairOrbitMean_pp10_zero {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairOrbitMean B hN ν hν (pair e1 0) (pair e0 0) = 0 := by
  simp only [fairOrbitMean, phase_integral_eq_two_sector_average,
    observableOrbitMean_pp10_zero _ hreflect htrans hN ν hν]
  ring

private lemma fairOrbitMean_qq01_zero {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairOrbitMean B hN ν hν (pair 0 e0) (pair 0 e1) = 0 := by
  simp only [fairOrbitMean, phase_integral_eq_two_sector_average,
    observableOrbitMean_qq01_zero _ hreflect htrans hN ν hν]
  ring

private lemma fairOrbitMean_qq10_zero {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairOrbitMean B hN ν hν (pair 0 e1) (pair 0 e0) = 0 := by
  simp only [fairOrbitMean, phase_integral_eq_two_sector_average,
    observableOrbitMean_qq10_zero _ hreflect htrans hN ν hν]
  ring

/-- Arbitrary cross-datum fair conversion for the fixed transposed saturated
representative. In particular this includes all matrix off-diagonal entries,
not only the quadratic diagonal. -/
theorem fairCentreResponse_transposedSaturatedData
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    fairCentreResponse (transposedSaturatedData B hs htrans σ) hN ν hν
      (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q) =
    fairCentreResponse B hN ν hν P Q := by
  unfold fairCentreResponse
  exact DihedralFourBlock.fairPhaseCentreResponse_transposedSaturatedData_offDiagonal
    B hs htrans σ hN ν hν P Q

/-- The fair local energy is exactly the diagonal fair centre response. -/
theorem fairLocalEnergy_eq_fairCentreResponse {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    fairLocalEnergy B hN ν hν P = fairCentreResponse B hN ν hν P P := by
  have h0 := localEnergy_eq_integral_cellCoarse (squareRect N hN)
    (phaseJointCellDataMap B 0 (squareRect N hN) 0)
    (D.π.prod (offsetLaw (squareRect N hN))) ν hν P
  have h1 := localEnergy_eq_integral_cellCoarse (squareRect N hN)
    (phaseJointCellDataMap B 1 (squareRect N hN) 0)
    (D.π.prod (offsetLaw (squareRect N hN))) ν hν P
  rw [← phaseCentreResponse_eq_jointCellQuadratic B D.π 0 hN ν hν P P] at h0
  rw [← phaseCentreResponse_eq_jointCellQuadratic B D.π 1 hN ν hν P P] at h1
  simp only [fairLocalEnergy, fairCentreResponse, phase_integral_eq_two_sector_average]
  rw [h0, h1]

/-- The fair dual-residual moment retains its explicit mean-datum correction. -/
theorem fairLocalDifference_eq_fairCentreResponse {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    fairLocalDifference B hN ν hν P = fairCentreResponse B hN ν hν P P -
      2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  have h0 := localDifference_moment_eq (squareRect N hN)
    (phaseJointCellDataMap B 0 (squareRect N hN) 0)
    (D.π.prod (offsetLaw (squareRect N hN))) ν hν P
  have h1 := localDifference_moment_eq (squareRect N hN)
    (phaseJointCellDataMap B 1 (squareRect N hN) 0)
    (D.π.prod (offsetLaw (squareRect N hN))) ν hν P
  rw [← phaseCentreResponse_eq_jointCellQuadratic B D.π 0 hN ν hν P P] at h0
  rw [← phaseCentreResponse_eq_jointCellQuadratic B D.π 1 hN ν hν P P] at h1
  simp only [fairLocalDifference, fairCentreResponse,
    phase_integral_eq_two_sector_average]
  rw [h0, h1]
  ring

/-- Exact fair local-energy transport for the fixed transposed representative.
Both sides are integrals of genuine joint normalized cell energies. -/
theorem fairLocalEnergy_transposedSaturatedData
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    fairLocalEnergy (transposedSaturatedData B hs htrans σ) hN ν hν
      (pairEquiv transposeDatumAxis P) = fairLocalEnergy B hN ν hν P := by
  rw [fairLocalEnergy_eq_fairCentreResponse, fairLocalEnergy_eq_fairCentreResponse,
    fairCentreResponse_transposedSaturatedData B hs htrans σ hN ν hν P P]

/-- Exact fair `F-R` transport, including equality of the physical datum
pairing after transposition. -/
theorem fairLocalDifference_transposedSaturatedData
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    fairLocalDifference (transposedSaturatedData B hs htrans σ) hN ν hν
      (pairEquiv transposeDatumAxis P) = fairLocalDifference B hN ν hν P := by
  rw [fairLocalDifference_eq_fairCentreResponse, fairLocalDifference_eq_fairCentreResponse,
    fairCentreResponse_transposedSaturatedData B hs htrans σ hN ν hν P P,
    inner_fst_snd_pairEquiv_transposeDatumAxis]

/-- Complete normalized-cell evaluation. Every scalar on the right is still
an explicit fair integral of the source band. -/
theorem fairFourBlock_eq_evaluated {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairFourBlock B hN ν hν = evaluatedFourBlock B hN ν hν := by
  apply FourBlock.ext
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fairFourBlock, evaluatedFourBlock,
        fairOrbitMean_pp00_eq B hreflect htrans hN ν hν,
        fairOrbitMean_pp11_eq B hreflect htrans hN ν hν,
        fairOrbitMean_pp01_zero B hreflect htrans hN ν hν,
        fairOrbitMean_pp10_zero B hreflect htrans hN ν hν]
  · ext i j
    change fairOrbitMean B hN ν hν
      (pair (![e0, e1] i) 0) (pair 0 (![e0, e1] j)) = 0
    simp only [fairOrbitMean, phase_integral_eq_two_sector_average,
      phaseOrbitMean_pq_reverse_eq_zero B 0 hrev hN ν hν,
      phaseOrbitMean_pq_reverse_eq_zero B 1 hrev hN ν hν]
    ring
  · ext i j
    change fairOrbitMean B hN ν hν
      (pair 0 (![e0, e1] i)) (pair (![e0, e1] j) 0) = 0
    simp only [fairOrbitMean, phase_integral_eq_two_sector_average,
      phaseOrbitMean_qp_reverse_eq_zero B 0 hrev hN ν hν,
      phaseOrbitMean_qp_reverse_eq_zero B 1 hrev hN ν hν]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fairFourBlock, evaluatedFourBlock,
        fairOrbitMean_qq00_eq B hreflect htrans hN ν hν,
        fairOrbitMean_qq11_eq B hreflect htrans hN ν hν,
        fairOrbitMean_qq01_zero B hreflect htrans hN ν hν,
        fairOrbitMean_qq10_zero B hreflect htrans hN ν hν]

/-- The fixed transposed saturated band has exactly the same evaluated fair
four-block as its source. The proof uses arbitrary-datum off-diagonal fair
compatibility and invariance of the two-axis trace; it does not identify the
fixed-phase marked cells. -/
theorem fairFourBlock_transposedSaturatedData
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairFourBlock (transposedSaturatedData B hs htrans σ) hN ν hν =
      evaluatedFourBlock B hN ν hν := by
  rw [fairFourBlock_eq_evaluated _ hreflect htrans hrev hN ν hν]
  have hpp0 := fairCentreResponse_transposedSaturatedData B hs htrans σ hN ν hν
    (pair e0 0) (pair e0 0)
  have hpp1 := fairCentreResponse_transposedSaturatedData B hs htrans σ hN ν hν
    (pair e1 0) (pair e1 0)
  have hqq0 := fairCentreResponse_transposedSaturatedData B hs htrans σ hN ν hν
    (pair 0 e0) (pair 0 e0)
  have hqq1 := fairCentreResponse_transposedSaturatedData B hs htrans σ hN ν hν
    (pair 0 e1) (pair 0 e1)
  simp only [pairEquiv_transpose_pair_zero, pairEquiv_transpose_zero_pair,
    transpose_e0', transpose_e1'] at hpp0 hpp1 hqq0 hqq1
  have hpp : ppFairScalar (transposedSaturatedData B hs htrans σ) hN ν hν =
      ppFairScalar B hN ν hν := by
    unfold ppFairScalar
    rw [hpp0, hpp1]
    ring
  have hqq : qqFairScalar (transposedSaturatedData B hs htrans σ) hN ν hν =
      qqFairScalar B hN ν hν := by
    unfold qqFairScalar
    rw [hqq0, hqq1]
    ring
  apply FourBlock.ext
  · change ppFairScalar (transposedSaturatedData B hs htrans σ) hN ν hν •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = ppFairScalar B hN ν hν • 1
    rw [hpp]
  · rfl
  · rfl
  · change qqFairScalar (transposedSaturatedData B hs htrans σ) hN ν hν •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = qqFairScalar B hN ν hν • 1
    rw [hqq]

/-- Strict positivity of the normalized pure-flux scalar. This is a genuine
positive matrix-response client, not a lower bound on a source second moment. -/
theorem qqFairScalar_pos {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    0 < qqFairScalar B hN ν hν := by
  rw [← fairOrbitMean_qq00_eq B hreflect htrans hN ν hν]
  simp only [fairOrbitMean, phase_integral_eq_two_sector_average]
  have h0 := phaseOrbitMean_qq00_pos B 0 D.π hN ν hν
  have h1 := phaseOrbitMean_qq00_pos B 1 D.π hN ν hν
  have h0' : 0 < observableOrbitMean D.π (phaseObservable B 0) hN ν hν
      (pair 0 e0) (pair 0 e0) := by
    simpa only [AEObservableResponse.e0, CelisoTranspose.SquareOrbit.e0] using h0
  have h1' : 0 < observableOrbitMean D.π (phaseObservable B 1) hN ν hν
      (pair 0 e0) (pair 0 e0) := by
    simpa only [AEObservableResponse.e0, CelisoTranspose.SquareOrbit.e0] using h1
  linarith

end
end SquareIce.CelisoDuality.AESaturatedFairMeanCell
