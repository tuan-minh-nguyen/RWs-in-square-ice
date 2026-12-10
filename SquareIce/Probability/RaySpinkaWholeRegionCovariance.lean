/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaWholeArrowCovariance
import SquareIce.Probability.RaySpinkaNativeCellCovariance

/-!
# Whole-region covariance for normalized cumulative cells
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.WholeRegionCovariance

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.TorusLimit.M7
open InfiniteVolume.PhaseAugmented InfiniteVolume.StationaryCellTrial
open SquareIce.CellGrid FiniteCell FiniteCell.Grid
open SquareIce.ComponentBandBridge ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ActualCellMixingAverage
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.RaySpinka.NativeColoringCoupling

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Actual normalized cumulative-cell covariance from a full proper-colouring
coupling. The input rate is for one disagreement event over every colour
supporting the first cell. The exterior cell is represented on the retained
arrows, and both fields have exactly the intended common native marginal. -/
theorem normalizedCumulativeCell_signedCovariance_le_of_nativeColoring_whole
    (D : StationaryModel) (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) (x y : Lattice)
    (S : Set Lattice) (rc : Lattice → ℝ)
    (c : NativeColoringExteriorCoupling μ S rc)
    (hsep : ∀ z : Lattice,
      |(cellAnchor U θ y - z).1| ≤ 1 → |(cellAnchor U θ y - z).2| ≤ 1 →
      ∀ v ∈ arrowObservationBox z (max U.m U.n + 1 + 2 ^ Ncut + 1),
        v ∈ Set.univ \ arrowUnsupportedBy S)
    {q C r₀ t₀ α : ℝ} (hq : 2 < q) (hC : 0 ≤ C) (hr : 0 ≤ r₀ / t₀)
    (hrate : ∀ z : Lattice,
      |(cellAnchor U θ x - z).1| ≤ 1 → |(cellAnchor U θ x - z).2| ≤ 1 →
      (c.law : Measure (ProperColoring × ProperColoring)).real
        (finiteColoringDisagreement
          ((arrowObservationBox z (max U.m U.n + 1 + 2 ^ Ncut + 1)).biUnion
            arrowColorSupport)) ≤ C * (r₀ / t₀) ^ α) :
    (∫ ω, (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x ω -
          cumulativeCellObservableMean D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q) x) *
        (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y ω -
          cumulativeCellObservableMean D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q) y) ∂D.π) ≤
      2 * C ^ (1 - 2 / q) *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x)
          (ENNReal.ofReal q) D.π *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y)
          (ENNReal.ofReal q) D.π * (r₀ / t₀) ^ (α * (1 - 2 / q)) := by
  classical
  let R : ℕ := max U.m U.n + 1 + 2 ^ Ncut + 1
  let Fval := normalizedUnitCellQuadratic U ν hν t Q
  obtain ⟨zx, hzx₁, hzx₂, hx⟩ := exists_cumulativeCellObservable_arrowBox
    D hfinite Ncut σ U θ Fval x
  obtain ⟨zy, hzy₁, hzy₂, hy⟩ := exists_cumulativeCellObservable_arrowBox
    D hfinite Ncut σ U θ Fval y
  let I : Finset (Axis × Lattice) := arrowObservationBox zx R
  let J : Finset (Axis × Lattice) := arrowObservationBox zy R
  let F : Environment → ℝ := normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x
  let H : Environment → ℝ := normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y
  have hFlocal : ∀ ω η : Environment,
      (∀ v ∈ I, arrow v.1 ω v.2 = arrow v.1 η v.2) → F ω = F η := by
    intro ω η hagree
    apply hx
    intro v hv₁ hv₂
    have hv : v + zx ∈ colorCube zx R := by
      apply mem_colorCube.mpr
      constructor
      · simpa [R] using hv₁
      · simpa [R] using hv₂
    have h0 := hagree (0, v + zx) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    have h1 := hagree (1, v + zx) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    exact ⟨h0, h1⟩
  have hGlocal : ∀ ω η : Environment,
      (∀ v ∈ J, arrow v.1 ω v.2 = arrow v.1 η v.2) → H ω = H η := by
    intro ω η hagree
    apply hy
    intro v hv₁ hv₂
    have hv : v + zy ∈ colorCube zy R := by
      apply mem_colorCube.mpr
      constructor
      · simpa [R] using hv₁
      · simpa [R] using hv₂
    have h0 := hagree (0, v + zy) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    have h1 := hagree (1, v + zy) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    exact ⟨h0, h1⟩
  have hJ : ∀ v ∈ J, v ∈ Set.univ \ arrowUnsupportedBy S := by
    intro v hv
    exact hsep zy hzy₁ hzy₂ v hv
  let He := exteriorArrowLocalObservable J (Set.univ \ arrowUnsupportedBy S) hJ H
  have hHe : Measurable He := measurable_exteriorArrowLocalObservable J _ hJ H
  have hHdef : ∀ ω, H ω = He (fun v : ↥(Set.univ \ arrowUnsupportedBy S) =>
      arrow v.1.1 ω v.1.2) := by
    intro ω
    exact (exteriorArrowLocalObservable_eq_of_local J _ hJ H hGlocal ω).symm
  have hFq : MemLp F (ENNReal.ofReal q) D.π :=
    memLp_normalizedUnitCellObservable D hfinite Ncut σ U θ ν hν t Q x _
  have hHq : MemLp H (ENNReal.ofReal q) D.π :=
    memLp_normalizedUnitCellObservable D hfinite Ncut σ U θ ν hν t Q y _
  have hFmeas : Measurable F := measurable_normalizedCumulativeCellObservable
    D hfinite Ncut σ U θ ν hν t Q x
  let nc := nativeExteriorCouplingOfColoring D μ hμ S rc c
  have hind : IndepFun (fun z : Environment × Environment => H z.1)
      (fun z => F z.2) (nc.law : Measure (Environment × Environment)) := by
    have hi := nc.independent.comp hHe hFmeas
    apply hi.congr
    · exact ae_of_all _ fun z => (hHdef z.1).symm
    · exact ae_of_all _ fun _ => rfl
  have hagree : ∀ z ∉ finiteArrowDisagreement I, F z.1 = F z.2 := by
    intro z hz
    apply hFlocal
    intro v hv
    by_contra hne
    apply hz
    change z ∈ ⋃ v ∈ I, arrowDisagreementAt v
    simp only [Set.mem_iUnion]
    exact ⟨v, ⟨hv, hne⟩⟩
  have hmass : (nc.law : Measure (Environment × Environment)).real
      (finiteArrowDisagreement I) ≤ C * (r₀ / t₀) ^ α := by
    calc
      _ ≤ (c.law : Measure (ProperColoring × ProperColoring)).real
          (finiteColoringDisagreement (I.biUnion arrowColorSupport)) :=
        finiteArrowDisagreement_nativeColoring_le D μ hμ S rc c I
      _ ≤ C * (r₀ / t₀) ^ α := hrate zx hzx₁ hzx₂
  have hmain := abs_covariance_le_of_whole_failure_power F H
    (finiteArrowDisagreement I) (measurableSet_finiteArrowDisagreement I)
    nc.map_fst nc.map_snd hq hC hr hFq hHq hind hagree hmass
  change (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ
      (normalizedUnitCellQuadratic U ν hν t Q) x ω -
      ∫ η, cumulativeCellObservable D hfinite Ncut σ U θ
        (normalizedUnitCellQuadratic U ν hν t Q) x η ∂D.π) *
    (cumulativeCellObservable D hfinite Ncut σ U θ
      (normalizedUnitCellQuadratic U ν hν t Q) y ω -
      ∫ η, cumulativeCellObservable D hfinite Ncut σ U θ
        (normalizedUnitCellQuadratic U ν hν t Q) y η ∂D.π) ∂D.π) ≤ _
  rw [integral_cumulativeCellObservable_centered_mul D hfinite Ncut σ U θ
    (normalizedUnitCellQuadratic U ν hν t Q) x y _ _ rfl rfl]
  exact (le_abs_self _).trans hmain

end
end SquareIce.RaySpinka.WholeRegionCovariance
