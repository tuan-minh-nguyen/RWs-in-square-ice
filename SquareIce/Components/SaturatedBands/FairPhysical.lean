/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.SaturatedBands.FairNormalization

/-!
# Physical response and dual residual of the fair normalized cell

We evaluate the cell response at the pair `(eᵢ, fairSbar • eᵢ)`.
Using bilinearity, height reversal and the two diagonal coefficients in
`FairNormalization`, we compute the local energy and the dual residual.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AESaturatedFairPhysical

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AESaturatedFairMeanCell
open SquareIce.CelisoDuality.AESaturatedSameField
open SquareIce.CelisoReversal.AEPhaseResponse
open TorusLimit

noncomputable section

local instance fairPhysicalNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance fairPhysicalNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

local instance fairPhysicalOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

export AESaturatedFairMeanCell (fairSbar fairDefect fairSbar_pos fairDefect_nonneg nu_le_fairSbar)

private theorem integrable_phaseBandCoarse_cross {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {μ : Measure Environment} [IsFiniteMeasure μ]
    (σ : Phase) (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U)
    (x : Lattice) (P Q : Datum2) :
    Integrable (fun ω => inner ℝ P (phaseBandCoarse B σ U ν hν θ x ω Q)) μ := by
  exact (phaseCellDataFixedMap B σ U θ x).integrable_comp (fun g =>
    inner ℝ P (CelisoDuality.cellCoarse U g ν hν Q))

private theorem phaseCentreResponse_add_left {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (μ : Measure Environment) [IsFiniteMeasure μ]
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (P Q R : Datum2) :
    phaseCentreResponse μ B σ hN ν hν (P + Q) R =
      phaseCentreResponse μ B σ hN ν hν P R +
        phaseCentreResponse μ B σ hN ν hν Q R := by
  unfold phaseCentreResponse
  calc
    _ = ∫ θ, ((∫ ω, inner ℝ P
          (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω R) ∂μ) +
        ∫ ω, inner ℝ Q
          (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω R) ∂μ)
        ∂offsetLaw (squareRect N hN) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun θ => by
        dsimp only
        rw [← integral_add
          (integrable_phaseBandCoarse_cross B σ _ ν hν θ 0 P R)
          (integrable_phaseBandCoarse_cross B σ _ ν hν θ 0 Q R)]
        apply integral_congr_ae
        exact ae_of_all _ (fun ω => by dsimp only; rw [inner_add_left]))
    _ = _ := integral_add Integrable.of_finite Integrable.of_finite

private theorem phaseCentreResponse_add_right {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (μ : Measure Environment) [IsFiniteMeasure μ]
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (P Q R : Datum2) :
    phaseCentreResponse μ B σ hN ν hν P (Q + R) =
      phaseCentreResponse μ B σ hN ν hν P Q +
        phaseCentreResponse μ B σ hN ν hν P R := by
  unfold phaseCentreResponse
  calc
    _ = ∫ θ, ((∫ ω, inner ℝ P
          (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω Q) ∂μ) +
        ∫ ω, inner ℝ P
          (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω R) ∂μ)
        ∂offsetLaw (squareRect N hN) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun θ => by
        dsimp only
        rw [← integral_add
          (integrable_phaseBandCoarse_cross B σ _ ν hν θ 0 P Q)
          (integrable_phaseBandCoarse_cross B σ _ ν hν θ 0 P R)]
        apply integral_congr_ae
        exact ae_of_all _ (fun ω => by dsimp only; rw [map_add, inner_add_right]))
    _ = _ := integral_add Integrable.of_finite Integrable.of_finite

private theorem phaseCentreResponse_smul_left {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (μ : Measure Environment)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (t : ℝ) (P Q : Datum2) :
    phaseCentreResponse μ B σ hN ν hν (t • P) Q =
      t * phaseCentreResponse μ B σ hN ν hν P Q := by
  unfold phaseCentreResponse
  simp_rw [real_inner_smul_left, integral_const_mul]

private theorem phaseCentreResponse_smul_right {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (μ : Measure Environment)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (t : ℝ) (P Q : Datum2) :
    phaseCentreResponse μ B σ hN ν hν P (t • Q) =
      t * phaseCentreResponse μ B σ hN ν hν P Q := by
  unfold phaseCentreResponse
  simp_rw [map_smul, real_inner_smul_right, integral_const_mul]

private theorem phaseCentreResponse_eq_centreResponse {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (μ : Measure Environment) (σ : Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    phaseCentreResponse μ B σ hN ν hν P Q =
      centreResponse μ (phaseObservable B σ) hN ν hν P Q := rfl

private theorem fairCentreResponse_add_left {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q R : Datum2) :
    fairCentreResponse B hN ν hν (P + Q) R =
      fairCentreResponse B hN ν hν P R + fairCentreResponse B hN ν hν Q R := by
  let _ := D.probability
  simp only [fairCentreResponse, phase_integral_eq_two_sector_average,
    ← phaseCentreResponse_eq_centreResponse]
  rw [phaseCentreResponse_add_left B D.π 0 hN ν hν,
    phaseCentreResponse_add_left B D.π 1 hN ν hν]
  ring

private theorem fairCentreResponse_add_right {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q R : Datum2) :
    fairCentreResponse B hN ν hν P (Q + R) =
      fairCentreResponse B hN ν hν P Q + fairCentreResponse B hN ν hν P R := by
  let _ := D.probability
  simp only [fairCentreResponse, phase_integral_eq_two_sector_average,
    ← phaseCentreResponse_eq_centreResponse]
  rw [phaseCentreResponse_add_right B D.π 0 hN ν hν,
    phaseCentreResponse_add_right B D.π 1 hN ν hν]
  ring

private theorem fairCentreResponse_smul_left {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (P Q : Datum2) :
    fairCentreResponse B hN ν hν (t • P) Q =
      t * fairCentreResponse B hN ν hν P Q := by
  simp only [fairCentreResponse, phase_integral_eq_two_sector_average,
    ← phaseCentreResponse_eq_centreResponse]
  rw [phaseCentreResponse_smul_left B D.π 0 hN ν hν,
    phaseCentreResponse_smul_left B D.π 1 hN ν hν]
  ring

private theorem fairCentreResponse_smul_right {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (P Q : Datum2) :
    fairCentreResponse B hN ν hν P (t • Q) =
      t * fairCentreResponse B hN ν hν P Q := by
  simp only [fairCentreResponse, phase_integral_eq_two_sector_average,
    ← phaseCentreResponse_eq_centreResponse]
  rw [phaseCentreResponse_smul_right B D.π 0 hN ν hν,
    phaseCentreResponse_smul_right B D.π 1 hN ν hν]
  ring

private theorem phase_pp_axis_eq_zero_zero {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i : Fin 2) :
    centreResponse D.π (phaseObservable B σ) hN ν hν
      (pair (![AEObservableResponse.e0, AEObservableResponse.e1] i) 0)
      (pair (![AEObservableResponse.e0, AEObservableResponse.e1] i) 0) =
      normalizedMeanCellPPBlock D.π B σ hN ν hν 0 0 := by
  have hscalar := (normalizedMeanCell_diagonalScalar_of_isSeedSaturated
    B hs hreflect htrans σ hN ν hν).1
  have hentry := congrFun (congrFun hscalar i) i
  change normalizedMeanCellPPBlock D.π B σ hN ν hν i i = _
  simpa using hentry

private theorem phase_qq_axis_eq_zero_zero {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i : Fin 2) :
    centreResponse D.π (phaseObservable B σ) hN ν hν
      (pair 0 (![AEObservableResponse.e0, AEObservableResponse.e1] i))
      (pair 0 (![AEObservableResponse.e0, AEObservableResponse.e1] i)) =
      normalizedMeanCellQQBlock D.π B σ hN ν hν 0 0 := by
  have hscalar := (normalizedMeanCell_diagonalScalar_of_isSeedSaturated
    B hs hreflect htrans σ hN ν hν).2
  have hentry := congrFun (congrFun hscalar i) i
  change normalizedMeanCellQQBlock D.π B σ hN ν hν i i = _
  simpa using hentry

/-- Each native potential-axis fair entry is exactly the fair two-axis trace.
The proof uses same-field complete-band covariance, not an orbit renaming. -/
theorem fairCentreResponse_pp_axis_eq {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i : Fin 2) :
    fairCentreResponse B hN ν hν
      (pair (![AEObservableResponse.e0, AEObservableResponse.e1] i) 0)
      (pair (![AEObservableResponse.e0, AEObservableResponse.e1] i) 0) =
      ppFairScalar B hN ν hν := by
  have h0 := phase_pp_axis_eq_zero_zero B hs hreflect htrans 0 hN ν hν i
  have h1 := phase_pp_axis_eq_zero_zero B hs hreflect htrans 1 hN ν hν i
  have h00_0 := phase_pp_axis_eq_zero_zero B hs hreflect htrans 0 hN ν hν 0
  have h00_1 := phase_pp_axis_eq_zero_zero B hs hreflect htrans 1 hN ν hν 0
  have h11_0 := phase_pp_axis_eq_zero_zero B hs hreflect htrans 0 hN ν hν 1
  have h11_1 := phase_pp_axis_eq_zero_zero B hs hreflect htrans 1 hN ν hν 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h00_0 h00_1 h11_0 h11_1
  simp only [fairCentreResponse, ppFairScalar, phase_integral_eq_two_sector_average]
  rw [h0, h1, h00_0, h00_1, h11_0, h11_1]
  ring

/-- The corresponding native flux-axis identification. -/
theorem fairCentreResponse_qq_axis_eq {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i : Fin 2) :
    fairCentreResponse B hN ν hν
      (pair 0 (![AEObservableResponse.e0, AEObservableResponse.e1] i))
      (pair 0 (![AEObservableResponse.e0, AEObservableResponse.e1] i)) =
      qqFairScalar B hN ν hν := by
  have h0 := phase_qq_axis_eq_zero_zero B hs hreflect htrans 0 hN ν hν i
  have h1 := phase_qq_axis_eq_zero_zero B hs hreflect htrans 1 hN ν hν i
  have h00_0 := phase_qq_axis_eq_zero_zero B hs hreflect htrans 0 hN ν hν 0
  have h00_1 := phase_qq_axis_eq_zero_zero B hs hreflect htrans 1 hN ν hν 0
  have h11_0 := phase_qq_axis_eq_zero_zero B hs hreflect htrans 0 hN ν hν 1
  have h11_1 := phase_qq_axis_eq_zero_zero B hs hreflect htrans 1 hN ν hν 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h00_0 h00_1 h11_0 h11_1
  simp only [fairCentreResponse, qqFairScalar, phase_integral_eq_two_sector_average]
  rw [h0, h1, h00_0, h00_1, h11_0, h11_1]
  ring

private theorem fairCentreResponse_pq_zero {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    fairCentreResponse B hN ν hν (pair p 0) (pair 0 q) = 0 := by
  have h0 := SquareIce.CelisoReversal.AEPhaseResponse.phaseCentreResponse_pq_reverse_eq_zero
    B hrev 0 hN ν hν p q
  have h1 := SquareIce.CelisoReversal.AEPhaseResponse.phaseCentreResponse_pq_reverse_eq_zero
    B hrev 1 hN ν hν p q
  simp only [fairCentreResponse, phase_integral_eq_two_sector_average,
    ← phaseCentreResponse_eq_centreResponse]
  rw [h0, h1]
  ring

private theorem fairCentreResponse_qp_zero {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    fairCentreResponse B hN ν hν (pair 0 q) (pair p 0) = 0 := by
  have h0 := SquareIce.CelisoReversal.AEPhaseResponse.phaseCentreResponse_qp_reverse_eq_zero
    B hrev 0 hN ν hν q p
  have h1 := SquareIce.CelisoReversal.AEPhaseResponse.phaseCentreResponse_qp_reverse_eq_zero
    B hrev 1 hN ν hν q p
  simp only [fairCentreResponse, phase_integral_eq_two_sector_average,
    ← phaseCentreResponse_eq_centreResponse]
  rw [h0, h1]
  ring

private lemma pair_zero_smul (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    pair (0 : EuclideanSpace ℝ (Fin 2)) (s • p) = s • pair 0 p := by
  apply pair_ext <;> simp

private theorem fairCentreResponse_pair_expansion {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (p q : EuclideanSpace ℝ (Fin 2)) :
    fairCentreResponse B hN ν hν (pair p q) (pair p q) =
      fairCentreResponse B hN ν hν (pair p 0) (pair p 0) +
      fairCentreResponse B hN ν hν (pair p 0) (pair 0 q) +
      fairCentreResponse B hN ν hν (pair 0 q) (pair p 0) +
      fairCentreResponse B hN ν hν (pair 0 q) (pair 0 q) := by
  have hdecomp : pair p q = pair p 0 + pair 0 q := by
    apply pair_ext <;> simp
  rw [hdecomp, fairCentreResponse_add_left, fairCentreResponse_add_right,
    fairCentreResponse_add_right]
  ring

/-- Exact matched-axis quadratic of the literal fair centre response. -/
theorem fairCentreResponse_pair_axis_eq {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (i : Fin 2) (s : ℝ) :
    fairCentreResponse B hN ν hν
      (pair (![AEObservableResponse.e0, AEObservableResponse.e1] i)
        (s • ![AEObservableResponse.e0, AEObservableResponse.e1] i))
      (pair (![AEObservableResponse.e0, AEObservableResponse.e1] i)
        (s • ![AEObservableResponse.e0, AEObservableResponse.e1] i)) =
      ppFairScalar B hN ν hν + s ^ 2 * qqFairScalar B hN ν hν := by
  let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
  have hpq : fairCentreResponse B hN ν hν (pair p 0) (pair 0 (s • p)) = 0 := by
    rw [pair_zero_smul, fairCentreResponse_smul_right, fairCentreResponse_pq_zero B hrev, mul_zero]
  have hqp : fairCentreResponse B hN ν hν (pair 0 (s • p)) (pair p 0) = 0 := by
    rw [pair_zero_smul, fairCentreResponse_smul_left, fairCentreResponse_qp_zero B hrev, mul_zero]
  have hqq : fairCentreResponse B hN ν hν (pair 0 (s • p)) (pair 0 (s • p)) =
      s ^ 2 * qqFairScalar B hN ν hν := by
    simp only [pair_zero_smul]
    rw [fairCentreResponse_smul_left, fairCentreResponse_smul_right,
      fairCentreResponse_qq_axis_eq B hs hreflect htrans hN ν hν i]
    ring
  change fairCentreResponse B hN ν hν (pair p (s • p)) (pair p (s • p)) = _
  rw [fairCentreResponse_pair_expansion, hpq, hqp, hqq,
    fairCentreResponse_pp_axis_eq B hs hreflect htrans hN ν hν i]
  ring

/-- The actual fair joint-cell `F+R` energy at the matched inverse-flux datum. -/
theorem fairLocalEnergy_pair_axis_fairSbar {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i : Fin 2) :
    fairLocalEnergy B hN ν hν
      (pair (![AEObservableResponse.e0, AEObservableResponse.e1] i)
        (fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] i)) =
      2 * fairSbar B hN ν hν +
        fairSbar B hN ν hν * fairDefect B hN ν hν / 2 := by
  rw [fairLocalEnergy_eq_fairCentreResponse,
    fairCentreResponse_pair_axis_eq B hs hreflect htrans hrev hN ν hν]
  have hb : qqFairScalar B hN ν hν ≠ 0 :=
    ne_of_gt (qqFairScalar_pos B hreflect htrans hN ν hν)
  unfold fairSbar fairDefect
  field_simp [hb]
  ring

/-- The exact fair `F-R` moment. The proof explicitly uses unit norm and the
literal `-2 * inner p q`, so the cancellation is not hidden in `fairDefect`. -/
theorem fairLocalDifference_pair_axis_fairSbar {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i : Fin 2) :
    fairLocalDifference B hN ν hν
      (pair (![AEObservableResponse.e0, AEObservableResponse.e1] i)
        (fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] i)) =
      fairSbar B hN ν hν * fairDefect B hN ν hν / 2 := by
  let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
  let P : Datum2 := pair p (fairSbar B hN ν hν • p)
  have hpq : inner ℝ (WithLp.fst P) (WithLp.snd P) = fairSbar B hN ν hν := by
    change inner ℝ p (fairSbar B hN ν hν • p) = fairSbar B hN ν hν
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hp : ‖p‖ ^ 2 = 1 := nativeAxis_norm_sq i
    rw [hp]
    ring
  change fairLocalDifference B hN ν hν P = _
  rw [fairLocalDifference_eq_fairCentreResponse, ← fairLocalEnergy_eq_fairCentreResponse]
  rw [show fairLocalEnergy B hN ν hν P =
      2 * fairSbar B hN ν hν + fairSbar B hN ν hν * fairDefect B hN ν hν / 2 from
    fairLocalEnergy_pair_axis_fairSbar B hs hreflect htrans hrev hN ν hν i, hpq]
  ring

/-- In particular the matched fair normalized-cell energy is strictly positive. -/
theorem fairLocalEnergy_pair_axis_fairSbar_pos {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i : Fin 2) :
    0 < fairLocalEnergy B hN ν hν
      (pair (![AEObservableResponse.e0, AEObservableResponse.e1] i)
        (fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] i)) := by
  rw [fairLocalEnergy_pair_axis_fairSbar B hs hreflect htrans hrev hN ν hν]
  have hsbar := fairSbar_pos B hreflect htrans hN ν hν
  have hd := fairDefect_nonneg B hs hreflect htrans hN ν hν
  nlinarith [mul_nonneg hsbar.le hd]

end
end SquareIce.CelisoDuality.AESaturatedFairPhysical
