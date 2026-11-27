import SquareIce.Components.AEFourfoldChangingCellTransport
import SquareIce.Components.AEFourfoldMeanCellAssemblyClient

/-!
# Nonzero changing-cell client of augmented-to-legacy transport

The actual Unit-indexed finite-orbit band is used throughout.  The augmented
law is the genuine dihedral-and-reversal average, while the legacy law is the
original sixteen-sample law.  Every estimate below is uniform in the active
checkerboard phase, square size and positive cell weight.  This finite example
is not E1, and the estimates are not a small-mass response theorem.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEFourfoldChangingCell.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoTranspose.DihedralObservable
open SquareIce.CelisoDuality.AEFourfoldMeanCell
open SquareIce.CelisoDuality.AEFourfoldMeanCell.Client
open SquareIce.CelisoDuality.AEFourfoldChangingCell
open TorusLimit FiniteOrbitExample

noncomputable section

/-- The original law occurs with its exact weight one sixteenth in the
reversal-and-dihedral augmentation. -/
theorem finiteOrbit_original_scaled_le_symmetric :
    (16 : ℝ≥0∞)⁻¹ • model.π ≤ finiteOrbitSymmetricLaw := by
  have hbase : model.π ≤ model.π +
      Measure.map reflectEnvironment model.π +
      Measure.map transposeEnvironment model.π +
      Measure.map (reflectEnvironment ∘ transposeEnvironment) model.π +
      Measure.map (transposeEnvironment ∘ reflectEnvironment) model.π +
      Measure.map ((reflectEnvironment ∘ transposeEnvironment) ∘ reflectEnvironment) model.π +
      Measure.map ((transposeEnvironment ∘ reflectEnvironment) ∘ transposeEnvironment) model.π +
      Measure.map (((reflectEnvironment ∘ transposeEnvironment) ∘ reflectEnvironment) ∘
        transposeEnvironment) model.π := by
    exact Measure.le_add_right (Measure.le_add_right (Measure.le_add_right
      (Measure.le_add_right (Measure.le_add_right (Measure.le_add_right
        (Measure.le_add_right le_rfl))))))
  have hdihedral : (8 : ℝ≥0∞)⁻¹ • model.π ≤ finiteOrbitDihedralLaw := by
    unfold finiteOrbitDihedralLaw dihedralAverage
    exact smul_le_smul_left _ hbase
  have hrev : (2 : ℝ≥0∞)⁻¹ • ((8 : ℝ≥0∞)⁻¹ • model.π) ≤
      finiteOrbitSymmetricLaw := by
    unfold finiteOrbitSymmetricLaw reversalAverage
    exact smul_le_smul_left _ (Measure.le_add_right hdihedral)
  calc
    (16 : ℝ≥0∞)⁻¹ • model.π =
        (2 : ℝ≥0∞)⁻¹ • ((8 : ℝ≥0∞)⁻¹ • model.π) := by
      rw [← smul_assoc]
      congr 1
      change (16 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * (8 : ℝ≥0∞)⁻¹
      rw [show (16 : ℝ≥0∞) = 2 * 8 by norm_num, ENNReal.mul_inv] <;>
        norm_num
    _ ≤ finiteOrbitSymmetricLaw := hrev

/-- Every original response covariance, at every active cell, is controlled by
the two corresponding fourfold diagonal responses on the symmetric law. -/
theorem finiteOrbit_legacy_covariance_le_orbitMean
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    |centreResponse model.π (phaseObservable actualBand σ) hN ν hν P Q| ≤
      32 * (observableOrbitMean finiteOrbitSymmetricLaw
          (phaseObservable actualBand σ) hN ν hν P P +
        observableOrbitMean finiteOrbitSymmetricLaw
          (phaseObservable actualBand σ) hN ν hν Q Q) := by
  exact legacy_covariance_le_thirtytwo_orbitMean actualBand
    finiteOrbit_original_scaled_le_symmetric σ hN ν hν P Q

/-- Every original diagonal response is controlled by the corresponding
fourfold diagonal response with loss sixty-four. -/
theorem finiteOrbit_legacy_quadratic_le_orbitMean
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    centreResponse model.π (phaseObservable actualBand σ) hN ν hν P P ≤
      64 * observableOrbitMean finiteOrbitSymmetricLaw
        (phaseObservable actualBand σ) hN ν hν P P := by
  exact legacy_quadratic_le_sixtyfour_orbitMean actualBand
    finiteOrbit_original_scaled_le_symmetric σ hN ν hν P

/-- A single nonempty changing-cell client: the original nonzero source, the
full symmetric scalarity/cancellation/duality package, and explicit transport
of the legacy pp, qq and qp entries back from that package. -/
theorem finiteOrbit_changingCell_covariance_and_celiso
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    (3 / 64 : ℝ) ≤ ∫ ω, (actualBand.value seed ω) ^ 2 ∂finiteOrbitSymmetricLaw ∧
    ppObservableOrbitMatrix finiteOrbitSymmetricLaw (phaseObservable actualBand σ) hN ν hν =
        ppObservableOrbitMatrix finiteOrbitSymmetricLaw (phaseObservable actualBand σ)
          hN ν hν 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    qqObservableOrbitMatrix finiteOrbitSymmetricLaw (phaseObservable actualBand σ) hN ν hν =
        qqObservableOrbitMatrix finiteOrbitSymmetricLaw (phaseObservable actualBand σ)
          hN ν hν 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    observableOrbitMean finiteOrbitSymmetricLaw (phaseObservable actualBand σ) hN ν hν
      (pair 0 e0) (pair e0 0) = 0 ∧
    observableOrbitMean finiteOrbitSymmetricLaw (phaseObservable actualBand σ) hN ν hν
      (pair e0 0) (pair 0 e0) = 0 ∧
    1 ≤ observableOrbitMean finiteOrbitSymmetricLaw (phaseObservable actualBand σ) hN ν hν
        (pair e0 0) (pair e0 0) *
      observableOrbitMean finiteOrbitSymmetricLaw (phaseObservable actualBand σ) hN ν hν
        (pair 0 e0) (pair 0 e0) ∧
    0 < observableOrbitMean finiteOrbitSymmetricLaw (phaseObservable actualBand σ) hN ν hν
      (pair 0 e0) (pair 0 e0) ∧
    observableOrbitMean finiteOrbitSymmetricLaw (phaseObservable actualBand σ) hN ν hν
      (pair 0 e0) (pair 0 e0) ≤ ν⁻¹ ∧
    ν ≤ (observableOrbitMean finiteOrbitSymmetricLaw (phaseObservable actualBand σ) hN ν hν
      (pair 0 e0) (pair 0 e0))⁻¹ ∧
    centreResponse model.π (phaseObservable actualBand σ) hN ν hν
      (pair e0 0) (pair e0 0) ≤
        64 * ppObservableOrbitMatrix finiteOrbitSymmetricLaw
          (phaseObservable actualBand σ) hN ν hν 0 0 ∧
    centreResponse model.π (phaseObservable actualBand σ) hN ν hν
      (pair 0 e0) (pair 0 e0) ≤
        64 * qqObservableOrbitMatrix finiteOrbitSymmetricLaw
          (phaseObservable actualBand σ) hN ν hν 0 0 ∧
    |centreResponse model.π (phaseObservable actualBand σ) hN ν hν
      (pair 0 e0) (pair e0 0)| ≤
        32 * (ppObservableOrbitMatrix finiteOrbitSymmetricLaw
            (phaseObservable actualBand σ) hN ν hν 0 0 +
          qqObservableOrbitMatrix finiteOrbitSymmetricLaw
            (phaseObservable actualBand σ) hN ν hν 0 0) := by
  obtain ⟨hsource, _hsourcepos, hpp, hqq, hqp, hpq,
    hprod, hbpos, hbbound, hnu⟩ :=
      finiteOrbitSymmetric_nonzero_source_and_celiso σ hN ν hν
  have hpLegacy := finiteOrbit_legacy_quadratic_le_orbitMean σ hN ν hν (pair e0 0)
  have hqLegacy := finiteOrbit_legacy_quadratic_le_orbitMean σ hN ν hν (pair 0 e0)
  have hmLegacy := finiteOrbit_legacy_covariance_le_orbitMean σ hN ν hν
    (pair 0 e0) (pair e0 0)
  have hpLegacy' : centreResponse model.π (phaseObservable actualBand σ) hN ν hν
      (pair e0 0) (pair e0 0) ≤
        64 * ppObservableOrbitMatrix finiteOrbitSymmetricLaw
          (phaseObservable actualBand σ) hN ν hν 0 0 := by
    simpa only [ppObservableOrbitMatrix, Matrix.cons_val_zero] using hpLegacy
  have hqLegacy' : centreResponse model.π (phaseObservable actualBand σ) hN ν hν
      (pair 0 e0) (pair 0 e0) ≤
        64 * qqObservableOrbitMatrix finiteOrbitSymmetricLaw
          (phaseObservable actualBand σ) hN ν hν 0 0 := by
    simpa only [qqObservableOrbitMatrix, Matrix.cons_val_zero] using hqLegacy
  have hmLegacy' : |centreResponse model.π (phaseObservable actualBand σ) hN ν hν
      (pair 0 e0) (pair e0 0)| ≤
        32 * (ppObservableOrbitMatrix finiteOrbitSymmetricLaw
            (phaseObservable actualBand σ) hN ν hν 0 0 +
          qqObservableOrbitMatrix finiteOrbitSymmetricLaw
            (phaseObservable actualBand σ) hN ν hν 0 0) := by
    simpa only [ppObservableOrbitMatrix, qqObservableOrbitMatrix,
      Matrix.cons_val_zero, add_comm] using hmLegacy
  exact ⟨hsource, hpp, hqq, hqp, hpq, hprod, hbpos, hbbound, hnu,
    hpLegacy', hqLegacy', hmLegacy'⟩

end
end SquareIce.CelisoDuality.AEFourfoldChangingCell.Client
