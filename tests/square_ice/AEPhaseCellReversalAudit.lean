import SquareIce.Components.AEPhaseCellReversal

/-!
Separate-import axioms and downstream-use audit for the AE reversal cell.
This file intentionally contains no source file of the implementation.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory

#print axioms SquareIce.ComponentBandBridge.finiteComponentAt_reverse_iff
#print axioms SquareIce.ComponentBandBridge.componentPotentialOrZero_reverse
#print axioms SquareIce.ComponentBandBridge.AEActualBandData.isActiveAt_reverse_iff
#print axioms SquareIce.ComponentBandBridge.AEActualBandData.components_reverse
#print axioms SquareIce.ComponentBandBridge.AEActualBandData.value_reverse
#print axioms SquareIce.ComponentBandBridge.AEActualBandData.translate_reverse
#print axioms SquareIce.ComponentBandBridge.AEActualBandData.phaseValue_reverse
#print axioms SquareIce.ComponentBandBridge.AEActualBandData.ae_finiteComponent_reverse
#print axioms SquareIce.TorusLimit.finiteVolumeStationaryModel
#print axioms SquareIce.TorusLimit.finiteVolumeStationaryModel_pi
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.phaseCellFaceData
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.phaseBandCoarse
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.phaseCellFaceData_reverse
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.phaseBandCoarse_reverse_qp
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.phaseBandCoarse_reverse_pq
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.integral_phaseBandCoarse_qp_reverse_eq_zero
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.integral_phaseBandCoarse_pq_reverse_eq_zero
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.integral_offset_phaseBandCoarse_qp_reverse_eq_zero
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.integral_offset_phaseBandCoarse_pq_reverse_eq_zero
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.phaseCentreResponse
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.phaseCentreResponse_qp_reverse_eq_zero
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.phaseCentreResponse_pq_reverse_eq_zero
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.phaseUniformCentreResponse
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.phaseUniformCentreResponse_qp_reverse_eq_zero
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.phaseUniformCentreResponse_pq_reverse_eq_zero
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.phaseUniformCentreResponse_qp_zero_finiteVolume
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.phaseUniformCentreResponse_pq_zero_finiteVolume

namespace SquareIce.CelisoReversal.AEPhaseResponse

open InfiniteVolume _root_.SquareIce.ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.CelisoCorner SquareIce.CelisoReflection.GridTranspose
open TorusLimit

noncomputable section

/-- Downstream use with both phases and the nested real integrals unfolded.
The statement is intentionally not just a restatement using the wrapper. -/
theorem downstream_qp_expanded {ι : Type*} (n : ℕ) [NeZero n]
    (B : AEActualBandData (finiteVolumeStationaryModel n) ι)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    ((∫ θ, ∫ ω, inner ℝ (pair 0 q)
        (phaseBandCoarse B 0 (squareRect N hN) ν hν θ 0 ω (pair p 0))
        ∂finiteVolumeMeasure n ∂offsetLaw (squareRect N hN)) +
      (∫ θ, ∫ ω, inner ℝ (pair 0 q)
        (phaseBandCoarse B 1 (squareRect N hN) ν hν θ 0 ω (pair p 0))
        ∂finiteVolumeMeasure n ∂offsetLaw (squareRect N hN))) / 2 = 0 := by
  simpa only [phaseUniformCentreResponse, phaseCentreResponse] using
    phaseUniformCentreResponse_qp_zero_finiteVolume n B hN ν hν q p

/-- The AE finiteness field is available under the literal measure used in
`downstream_qp_expanded`, not merely under an abstractly wrapped measure. -/
theorem downstream_finiteVolume_ae_finiteness {ι : Type*} (n : ℕ) [NeZero n]
    (B : AEActualBandData (finiteVolumeStationaryModel n) ι) (i : ι) :
    ∀ᵐ ω ∂finiteVolumeMeasure n, FiniteComponentAt (B.seed i) ω := by
  exact B.finiteComponent_ae i

end
end SquareIce.CelisoReversal.AEPhaseResponse

#print axioms SquareIce.CelisoReversal.AEPhaseResponse.downstream_qp_expanded
#print axioms SquareIce.CelisoReversal.AEPhaseResponse.downstream_finiteVolume_ae_finiteness
