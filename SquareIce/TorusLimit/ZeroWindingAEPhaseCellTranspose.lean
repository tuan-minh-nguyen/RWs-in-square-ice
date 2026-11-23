import SquareIce.Components.AEPhaseCellTranspose

/-!
# Actual zero-winding laws and AE marked-cell transposition

Specializes the general AE marked-cell transport to the literal normalized
uniform zero-winding torus laws and every full-plane weak cluster point of the
positive-even torus sequence. There is no diagonal-orbit augmentation and no
same-marked-data identification.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open CelisoTranspose SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open ComponentBandBridge.AEActualBandData

noncomputable section

/-- The actual normalized uniform zero-winding torus law as a stationary model. -/
noncomputable def zeroWindingFiniteVolumeStationaryModel (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] : StationaryModel where
  π := zeroWindingFiniteVolumeMeasure n
  probability := inferInstance
  stationary := measurePreserving_translate_zeroWindingFiniteVolume n

@[simp] lemma zeroWindingFiniteVolumeStationaryModel_pi (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    (zeroWindingFiniteVolumeStationaryModel n).π = zeroWindingFiniteVolumeMeasure n := rfl

/-- Exact finite-torus cell-response transport for the conditional zero-winding
law, after its literal uniform grid-offset average. -/
theorem centreResponse_phaseTransposedData_zeroWindingFiniteVolume
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    {ι : Type*} (B : AEActualBandData (zeroWindingFiniteVolumeStationaryModel n) ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    centreResponse (zeroWindingFiniteVolumeMeasure n)
      (phaseObservable
        (B.phaseTransposedData (measurePreserving_transpose_zeroWindingFiniteVolume n) σ) σ)
      hN ν hν (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q) =
    centreResponse (zeroWindingFiniteVolumeMeasure n)
      (phaseObservable B σ) hN ν hν P Q := by
  exact centreResponse_phaseTransposedData B
    (measurePreserving_transpose_zeroWindingFiniteVolume n)
    (measurePreserving_transpose_zeroWindingFiniteVolume n) σ hN ν hν P Q

/-- Exact full-plane cell-response transport at every zero-winding weak cluster
point. This is an infinite-volume identity, not a compactly truncated one. -/
theorem centreResponse_phaseTransposedData_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (zeroWindingProbability ∘ φ) Filter.atTop (nhds π))
    {ι : Type*} (B : AEActualBandData (stationaryModelOfZeroWindingCluster π φ hlim) ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    centreResponse (π : Measure Environment)
      (phaseObservable
        (B.phaseTransposedData (measurePreserving_transpose_of_zeroWinding_cluster hlim) σ) σ)
      hN ν hν (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q) =
    centreResponse (π : Measure Environment)
      (phaseObservable B σ) hN ν hν P Q := by
  exact centreResponse_phaseTransposedData B
    (measurePreserving_transpose_of_zeroWinding_cluster hlim)
    (measurePreserving_transpose_of_zeroWinding_cluster hlim) σ hN ν hν P Q

/-- At the actual full-plane weak cluster, same-marked response identification
is exactly the remaining original-cell axis-covariance premise. No side of this
equivalence is asserted. -/
theorem sameMarked_response_iff_original_transpose_covariance_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (zeroWindingProbability ∘ φ) Filter.atTop (nhds π))
    {ι : Type*} (B : AEActualBandData (stationaryModelOfZeroWindingCluster π φ hlim) ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    (∀ P Q : Datum2,
      centreResponse (π : Measure Environment)
        (phaseObservable
          (B.phaseTransposedData (measurePreserving_transpose_of_zeroWinding_cluster hlim) σ) σ)
        hN ν hν P Q = centreResponse (π : Measure Environment)
          (phaseObservable B σ) hN ν hν P Q) ↔
    (∀ P Q : Datum2,
      centreResponse (π : Measure Environment) (phaseObservable B σ) hN ν hν
        (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q) =
      centreResponse (π : Measure Environment) (phaseObservable B σ) hN ν hν P Q) := by
  exact sameMarked_response_iff_original_transpose_covariance B
    (measurePreserving_transpose_of_zeroWinding_cluster hlim)
    (measurePreserving_transpose_of_zeroWinding_cluster hlim) σ hN ν hν

end
end SquareIce.TorusLimit
