/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaNativeColoringCoupling
import SquareIce.Analysis.O3ActualCellCoherentSecondMoment

/-!
# Corrected coherent cell client for proper-colouring exterior coupling

This client uses the actual odd finite-component field and a physical unit
datum.  The proper-colouring law is tied to the same native `D.π` by `hμ`.
The remaining proper-colouring coupling and its disagreement bound are explicit
inputs; no independent square-ice law or alternate geometry is introduced.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume TorusLimit TorusLimit.M7
open SquareIce.InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.CellGrid FiniteCell FiniteCell.Grid
open SquareIce.RaySpinka.NativeCellCovariance

namespace SquareIce.RaySpinka.NativeColoringCoupling.Client

open SquareIce.RaySpinka.NativeColoringCoupling

noncomputable section
set_option warningAsError true

/-- A normalized native-cell consumer of the transported proper-colouring
coupling.  The geometric hypothesis says that the far observation box is based
outside `Q_t`; the proof enlarges the colour support exactly once to `Q_{t-1}`. -/
example
    (D : StationaryModel)
    (Etails : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D Etails)
    (_S : CoherentE3Input D)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (ν : ℝ) (hν : 0 < ν) (tscale : ℝ) (x y a : Lattice) (t : ℕ) (ht : 1 ≤ t)
    (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (r : Lattice → ℝ)
    (c : LimitCoupling.ExteriorCoupling
      (μ.map measurable_subtype_coe.aemeasurable)
      (μ.map measurable_subtype_coe.aemeasurable) Set.univ
      (colorCube a (t - 1) : Set Lattice) r)
    (hfar : ∀ z : Lattice,
      |(cellAnchor U θ y - z).1| ≤ 1 → |(cellAnchor U θ y - z).2| ≤ 1 →
      ∀ q ∈ arrowObservationBox z (max U.m U.n + 1 + 2 ^ Ncut + 1),
        q.2 ∉ colorCube a t)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hrate : ∀ q : Axis × Lattice,
      r q.2 + r (q.2 - arrowPrevious q.1) ≤ ρ ^ 2) :
    ∃ I : Finset (Axis × Lattice),
      (∫ ω, (normalizedCumulativeCellObservable D (actualOddFiniteField D Etails hradius)
          Ncut σ U θ ν hν tscale (datum2Basis (Sum.inl 0)) x ω -
          ∫ η, normalizedCumulativeCellObservable D (actualOddFiniteField D Etails hradius)
            Ncut σ U θ ν hν tscale (datum2Basis (Sum.inl 0)) x η ∂D.π) *
        (normalizedCumulativeCellObservable D (actualOddFiniteField D Etails hradius)
          Ncut σ U θ ν hν tscale (datum2Basis (Sum.inl 0)) y ω -
          ∫ η, normalizedCumulativeCellObservable D (actualOddFiniteField D Etails hradius)
            Ncut σ U θ ν hν tscale (datum2Basis (Sum.inl 0)) y η ∂D.π) ∂D.π) ≤
        2 * Real.sqrt
          (Real.sqrt (∫ ω, normalizedCumulativeCellObservable D
              (actualOddFiniteField D Etails hradius) Ncut σ U θ ν hν tscale
              (datum2Basis (Sum.inl 0)) x ω ^ 4 ∂D.π) *
            Real.sqrt (∫ ω, normalizedCumulativeCellObservable D
              (actualOddFiniteField D Etails hradius) Ncut σ U θ ν hν tscale
              (datum2Basis (Sum.inl 0)) y ω ^ 4 ∂D.π)) *
          Real.sqrt (I.card) * ρ := by
  let nc₀ := nativeExteriorCouplingOfRawColoring D μ hμ
    (colorCube a (t - 1) : Set Lattice) r c
  let nc : NativeExteriorCoupling D Set.univ
      (arrowUnsupportedBy (outsideColorCube a (t - 1)))
      (fun q => r q.2 + r (q.2 - arrowPrevious q.1)) := by
    rw [outsideColorCube_eq_univ_diff]
    exact nc₀
  have hsep : ∀ z : Lattice,
      |(cellAnchor U θ y - z).1| ≤ 1 → |(cellAnchor U θ y - z).2| ≤ 1 →
      ∀ q ∈ arrowObservationBox z (max U.m U.n + 1 + 2 ^ Ncut + 1),
        q ∈ Set.univ \ arrowUnsupportedBy (outsideColorCube a (t - 1)) := by
    intro z hz₁ hz₂ q hq
    exact mem_retained_arrows_of_not_mem_colorCube ht (hfar z hz₁ hz₂ q hq)
  exact exists_normalizedCumulativeCell_signedCovariance_le_card_rate
    D (actualOddFiniteField D Etails hradius) Ncut σ U θ ν hν tscale
      (datum2Basis (Sum.inl 0)) x y nc hsep ρ hρ hrate

end
end SquareIce.RaySpinka.NativeColoringCoupling.Client
