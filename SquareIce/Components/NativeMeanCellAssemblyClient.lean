import SquareIce.Components.NativeMeanCellAssembly
import SquareIce.Components.NativeMeanCellDualityClient

/-!
# Real-object clients for the four-block mean-cell assembly

The zero-stream member of the strong interface is constructed explicitly and
checked on the actual finite-torus law.  This is a normalization/degeneracy
client, not evidence for a nonempty changing physical band.  The second client
records the checked reason no `Unit`-indexed strong band exists.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.MeanCellAssembly.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose.SquareOrbit
open TorusLimit
open SquareIce.CelisoDuality
open SquareIce.CelisoDuality.MeanCellAssembly

noncomputable section

/-- An actual member of the zero-index strong interface. -/
def emptyActualBand : ActualBandData Empty where
  seed := fun i => i.elim
  oddSeed := fun i => i.elim
  seed_injective := fun i => i.elim
  finiteComponent := fun _ i => i.elim
  scale := 1

/-- Exact nonzero normalization and degenerate four-block response on every
actual finite-torus law.  The four-orbit integrability and all three law
symmetries are discharged, not assumed as additional client hypotheses. -/
theorem emptyActualBand_celiso_finiteVolume
    (n : ℕ) [NeZero n] (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    ppOrbitMatrix (μ := TorusLimit.finiteVolumeMeasure n)
        emptyActualBand σ hN ν hν 0 0 = ν ∧
    qqOrbitMatrix (μ := TorusLimit.finiteVolumeMeasure n)
        emptyActualBand σ hN ν hν 0 0 = ν⁻¹ ∧
    0 < ppOrbitMatrix (μ := TorusLimit.finiteVolumeMeasure n)
        emptyActualBand σ hN ν hν 0 0 ∧
    0 < qqOrbitMatrix (μ := TorusLimit.finiteVolumeMeasure n)
        emptyActualBand σ hN ν hν 0 0 ∧
    orbitCelisoDefect (μ := TorusLimit.finiteVolumeMeasure n)
        emptyActualBand σ hN ν hν = 0 ∧
    orbitSbar (μ := TorusLimit.finiteVolumeMeasure n)
        emptyActualBand σ hN ν hν = ν ∧
    orbitMeanCellMatrix4 (TorusLimit.finiteVolumeMeasure n)
        emptyActualBand σ hN ν hν = celisoDiagonal4 ν 0 := by
  have hint (P Q : Datum2) :
      OrbitYoungIntegrable (TorusLimit.finiteVolumeMeasure n)
        emptyActualBand σ hN ν hν P Q :=
    SquareIce.CelisoDuality.Client.empty_orbitYoungIntegrable
      emptyActualBand σ hN ν hν P Q
  obtain ⟨hd, _hb, _hs, hmat⟩ := orbitMeanCellMatrix4_celiso
    (TorusLimit.finiteVolumeMeasure n) emptyActualBand σ hN ν hν
    (measurePreserving_reflect_finiteVolume n)
    (CelisoSymmetry.measurePreserving_transpose_finiteVolume n)
    (CelisoSymmetry.measurePreserving_reverse_finiteVolume n) hint
  obtain ⟨happ, hqq, _hprod, hdef⟩ :=
    SquareIce.CelisoDuality.Client.empty_actualBand_unit_product_and_zero_defect
      (TorusLimit.finiteVolumeMeasure n) emptyActualBand σ hN ν hν
  have ha : 0 < ppOrbitMatrix (μ := TorusLimit.finiteVolumeMeasure n)
      emptyActualBand σ hN ν hν 0 0 := by rw [happ]; exact hν
  have hb : 0 < qqOrbitMatrix (μ := TorusLimit.finiteVolumeMeasure n)
      emptyActualBand σ hN ν hν 0 0 := by rw [hqq]; exact inv_pos.mpr hν
  have hsbar : orbitSbar (μ := TorusLimit.finiteVolumeMeasure n)
      emptyActualBand σ hN ν hν = ν := by
    simp [orbitSbar, hqq]
  rw [hsbar, hdef] at hmat
  exact ⟨happ, hqq, ha, hb, hdef, hsbar, by simpa using hmat⟩

/-- There is no strong actual band with the nonempty index `Unit`. -/
theorem no_unit_actualBandData : IsEmpty (ActualBandData Unit) :=
  ⟨fun B => InfiniteComponentWitness.actualBandData_no_index B ()⟩

end
end SquareIce.CelisoDuality.MeanCellAssembly.Client
