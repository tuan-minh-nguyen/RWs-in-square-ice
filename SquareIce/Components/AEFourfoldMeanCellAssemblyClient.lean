import SquareIce.Components.AEFourfoldMeanCellAssembly

/-!
# Nonzero actual-AE client of fourfold mean-cell assembly

The client uses the genuine Unit-indexed finite-orbit actual band and integrates
its common four-observable response orbit against the explicitly constructed
reversal/dihedral symmetric law.  The original defect law remains a positive
weight-one-sixteenth summand, giving an exact `3/64` lower bound for its source
second moment.  This is a finite augmented example, not the intended E1 law.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEFourfoldMeanCell.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoTranspose.DihedralObservable
open TorusLimit FiniteOrbitExample
open SquareIce.CelisoDuality.AEFourfoldMeanCell

noncomputable section

private lemma original_scaled_le_finiteOrbitSymmetricLaw :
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

/-- The original nonzero source survives augmentation with an explicit lower
mass.  The other fifteen response-law summands are only known nonnegative and
are not silently assigned a moment. -/
theorem finiteOrbitSymmetric_source_second_moment_lower :
    (3 / 64 : ℝ) ≤ ∫ ω, (actualBand.value seed ω) ^ 2 ∂finiteOrbitSymmetricLaw := by
  have hfi : Integrable (fun ω => (actualBand.value seed ω) ^ 2)
      finiteOrbitSymmetricLaw := by
    exact (actualBand.finiteRangeValueMap seed).integrable_comp (fun r : ℝ => r ^ 2)
  have hm := integral_mono_measure original_scaled_le_finiteOrbitSymmetricLaw
    (ae_of_all _ (fun ω => sq_nonneg (actualBand.value seed ω))) hfi
  rw [integral_smul_measure, integral_band_value_sq] at hm
  norm_num at hm ⊢
  exact hm

/-- The complete scalarity/cancellation/duality package on one nonzero actual
AE source and one common integrated law. -/
theorem finiteOrbitSymmetric_nonzero_source_and_celiso
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    (3 / 64 : ℝ) ≤ ∫ ω, (actualBand.value seed ω) ^ 2 ∂finiteOrbitSymmetricLaw ∧
    0 < (∫ ω, (actualBand.value seed ω) ^ 2 ∂finiteOrbitSymmetricLaw) ∧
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
      (pair 0 e0) (pair 0 e0))⁻¹ := by
  have hs := finiteOrbitSymmetric_source_second_moment_lower
  obtain ⟨hpp, hqq, hqp, hpq, hprod, hpos, hbound, hnu⟩ :=
    phaseOrbitMean_celiso_package actualBand σ finiteOrbitSymmetricLaw
      measurePreserving_reflect_finiteOrbitSymmetricLaw
      measurePreserving_transpose_finiteOrbitSymmetricLaw
      measurePreserving_reverse_finiteOrbitSymmetricLaw hN ν hν
  exact ⟨hs, by linarith, hpp, hqq, hqp, hpq, hprod, hpos, hbound, hnu⟩

end
end SquareIce.CelisoDuality.AEFourfoldMeanCell.Client
