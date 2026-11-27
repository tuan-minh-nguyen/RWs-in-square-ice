import SquareIce.Components.ActualFiniteOrbitBand
import SquareIce.Components.AEMeanCellDuality

/-!
# Nonzero actual-orbit client of AE one-phase mean-cell duality

The client uses the sixteen-environment translation orbit of one actual
zero-winding four-torus defect.  Its marked same-scale band is active on
exactly twelve translates and has second moment `3/4`.  The very same band is
inserted into the literal normalized cell coarse operator.  Thus the
well-posed Young/product inequalities below are not an empty-band
normalization test.

No transpose or height-reversal invariance of this particular defect orbit is
asserted.  In particular this client makes no four-block `celiso` claim.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEMeanCell.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open TorusLimit FiniteOrbitExample
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoDuality.AEMeanCell

noncomputable section

/-- A genuinely nonzero physical band source and the complete one-phase scalar
celdual package, on one and the same actual stationary orbit law.  The source
integral is an existing exact computation, not an assumed positivity field. -/
theorem finiteOrbit_nonzero_source_and_meanCell_duality
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    (∫ ω, (actualBand.value seed ω) ^ 2 ∂model.π) = 3 / 4 ∧
    0 < (∫ ω, (actualBand.value seed ω) ^ 2 ∂model.π) ∧
    1 ≤ phaseCentreResponse model.π actualBand σ hN ν hν
        (pair CelisoTranspose.SquareOrbit.e0 0)
        (pair CelisoTranspose.SquareOrbit.e0 0) *
      phaseCentreResponse model.π actualBand σ hN ν hν
        (pair 0 CelisoTranspose.SquareOrbit.e0)
        (pair 0 CelisoTranspose.SquareOrbit.e0) ∧
    0 < phaseCentreResponse model.π actualBand σ hN ν hν
        (pair 0 CelisoTranspose.SquareOrbit.e0)
        (pair 0 CelisoTranspose.SquareOrbit.e0) ∧
    phaseCentreResponse model.π actualBand σ hN ν hν
        (pair 0 CelisoTranspose.SquareOrbit.e0)
        (pair 0 CelisoTranspose.SquareOrbit.e0) ≤ ν⁻¹ ∧
    ν ≤ (phaseCentreResponse model.π actualBand σ hN ν hν
        (pair 0 CelisoTranspose.SquareOrbit.e0)
        (pair 0 CelisoTranspose.SquareOrbit.e0))⁻¹ := by
  refine ⟨integral_band_value_sq, ?_,
    one_le_phaseCentreResponse_pp00_mul_qq00 model.π actualBand σ hN ν hν,
    phaseCentreResponse_qq00_pos model.π actualBand σ hN ν hν, ?_,
    nu_le_phaseCentreResponse_qq00_inv model.π actualBand σ hN ν hν⟩
  · rw [integral_band_value_sq]
    norm_num
  · have hb := phaseCentreResponse_zeroTrial_qq_le model.π actualBand σ hN ν hν
      CelisoTranspose.SquareOrbit.e0
    simpa using hb

end
end SquareIce.CelisoDuality.AEMeanCell.Client
