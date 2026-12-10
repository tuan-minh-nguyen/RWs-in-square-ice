/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaNativeArrowCoupling
import SquareIce.Probability.TiledCorrectorQbrsumResidualOccupation
import SquareIce.Analysis.O3ChangingCellSmallMixing
import SquareIce.Components.O3LocalDependence

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.NativeCellCovariance

open SquareIce Environment InfiniteVolume TorusLimit
open SquareIce.ComponentBandBridge ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.O3ActualCellMixingAverage
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.CellGrid FiniteCell FiniteCell.Grid

noncomputable section

local instance nativeCovariancePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Finite-range cell data used for the literal normalized unit response. -/
noncomputable def normalizedCellDataMap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice) :
    FiniteRangeMap Environment (Rect.Face U → ℝ) :=
  phaseCellDataFixedMapOfFiniteRange
    (cumulativeAugmentedFaceField D hfinite Ncut)
    (cumulativeNormalized_finiteRange D hfinite Ncut) σ U θ x

lemma memLp_normalizedUnitCellObservable
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) (x : Lattice) (p : ℝ≥0∞) :
    MemLp (cumulativeCellObservable D hfinite Ncut σ U θ
      (normalizedUnitCellQuadratic U ν hν t Q) x) p D.π := by
  let A := normalizedCellDataMap D hfinite Ncut σ U θ x
  exact A.memLp_comp (μ := D.π) p (normalizedUnitCellQuadratic U ν hν t Q)


end
end SquareIce.RaySpinka.NativeCellCovariance

namespace SquareIce.RaySpinka.NativeCellCovariance

open SquareIce Environment InfiniteVolume TorusLimit ProbabilityTheory
open SquareIce.InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.ComponentBandBridge ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.O3ActualCellMixingAverage
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.CellGrid FiniteCell FiniteCell.Grid

noncomputable section

local instance nativeArrowCovariancePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Literal normalized observable on one cumulative cell. -/
noncomputable abbrev normalizedCumulativeCellObservable
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) (x : Lattice) (ω : Environment) : ℝ :=
  cumulativeCellObservable D hfinite Ncut σ U θ
    (normalizedUnitCellQuadratic U ν hν t Q) x ω

lemma measurable_normalizedCumulativeCellObservable
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) (x : Lattice) :
    Measurable (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x) := by
  let A := normalizedCellDataMap D hfinite Ncut σ U θ x
  exact A.measurable_comp (normalizedUnitCellQuadratic U ν hν t Q)

/-- Actual normalized two-cell covariance on the common square-ice law.  The
second observation box must lie in the retained exterior. -/
theorem exists_normalizedCumulativeCell_covariance_of_nativeExteriorCoupling
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) (x y : Lattice)
    {E C : Set (Axis × Lattice)} {r : Axis × Lattice → ℝ}
    (c : NativeExteriorCoupling D E C r)
    (hsep : ∀ z : Lattice,
      |(cellAnchor U θ y - z).1| ≤ 1 → |(cellAnchor U θ y - z).2| ≤ 1 →
      ∀ q ∈ arrowObservationBox z (max U.m U.n + 1 + 2 ^ Ncut + 1), q ∈ E \ C) :
    ∃ I : Finset (Axis × Lattice),
      |(∫ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x ω *
          normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y ω ∂D.π) -
        (∫ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x ω ∂D.π) *
          (∫ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y ω ∂D.π)| ≤
        2 * Real.sqrt
          (Real.sqrt (∫ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ
              ν hν t Q x ω ^ 4 ∂D.π) *
            Real.sqrt (∫ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ
              ν hν t Q y ω ^ 4 ∂D.π)) * Real.sqrt (∑ q ∈ I, r q) := by
  let R := max U.m U.n + 1 + 2 ^ Ncut + 1
  let Fval := normalizedUnitCellQuadratic U ν hν t Q
  obtain ⟨zx, hzx₁, hzx₂, hx⟩ := exists_cumulativeCellObservable_arrowBox
    D hfinite Ncut σ U θ Fval x
  obtain ⟨zy, hzy₁, hzy₂, hy⟩ := exists_cumulativeCellObservable_arrowBox
    D hfinite Ncut σ U θ Fval y
  let I := arrowObservationBox zx R
  let J := arrowObservationBox zy R
  have hFlocal : ∀ ω η : Environment,
      (∀ q ∈ I, arrow q.1 ω q.2 = arrow q.1 η q.2) →
      normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x ω =
        normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x η := by
    intro ω η hagree
    apply hx
    intro v hv₁ hv₂
    have hv : v + zx ∈ colorCube zx R := by
      apply (mem_colorCube).2
      constructor
      · simpa [R] using hv₁
      · simpa [R] using hv₂
    have h0 := hagree (0, v + zx) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    have h1 := hagree (1, v + zx) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    exact ⟨h0, h1⟩
  have hGlocal : ∀ ω η : Environment,
      (∀ q ∈ J, arrow q.1 ω q.2 = arrow q.1 η q.2) →
      normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y ω =
        normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y η := by
    intro ω η hagree
    apply hy
    intro v hv₁ hv₂
    have hv : v + zy ∈ colorCube zy R := by
      apply (mem_colorCube).2
      constructor
      · simpa [R] using hv₁
      · simpa [R] using hv₂
    have h0 := hagree (0, v + zy) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    have h1 := hagree (1, v + zy) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    exact ⟨h0, h1⟩
  have hJ : ∀ q ∈ J, q ∈ E \ C := by
    intro q hq
    exact hsep zy hzy₁ hzy₂ q hq
  let He := exteriorArrowLocalObservable J (E \ C) hJ
    (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y)
  have hHe : Measurable He := measurable_exteriorArrowLocalObservable J (E \ C) hJ _
  have hHdef : ∀ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y ω =
      He (fun q : ↥(E \ C) => arrow q.1.1 ω q.1.2) := by
    intro ω
    exact (exteriorArrowLocalObservable_eq_of_local J (E \ C) hJ _ hGlocal ω).symm
  have hF4 : MemLp (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x) 4 D.π :=
    memLp_normalizedUnitCellObservable D hfinite Ncut σ U θ ν hν t Q x 4
  have hH4 : MemLp (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y) 4 D.π :=
    memLp_normalizedUnitCellObservable D hfinite Ncut σ U θ ν hν t Q y 4
  have hFmeas : Measurable (normalizedCumulativeCellObservable D hfinite Ncut σ U θ
      ν hν t Q x) := measurable_normalizedCumulativeCellObservable
    D hfinite Ncut σ U θ ν hν t Q x
  exact ⟨I, abs_covariance_le_of_nativeExteriorCoupling D c I _ _ He hHe hHdef
    hFmeas hF4 hH4 hFlocal⟩

/-- Signed centered pair covariance in the form consumed by the accepted
near/far grid estimate. -/
theorem exists_normalizedCumulativeCell_signedCovariance_le_of_nativeExteriorCoupling
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) (x y : Lattice)
    {E C : Set (Axis × Lattice)} {r : Axis × Lattice → ℝ}
    (c : NativeExteriorCoupling D E C r)
    (hsep : ∀ z : Lattice,
      |(cellAnchor U θ y - z).1| ≤ 1 → |(cellAnchor U θ y - z).2| ≤ 1 →
      ∀ q ∈ arrowObservationBox z (max U.m U.n + 1 + 2 ^ Ncut + 1), q ∈ E \ C) :
    ∃ I : Finset (Axis × Lattice),
      (∫ ω, (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x ω -
          ∫ η, normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x η ∂D.π) *
        (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y ω -
          ∫ η, normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y η ∂D.π) ∂D.π) ≤
        2 * Real.sqrt
          (Real.sqrt (∫ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ
              ν hν t Q x ω ^ 4 ∂D.π) *
            Real.sqrt (∫ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ
              ν hν t Q y ω ^ 4 ∂D.π)) * Real.sqrt (∑ q ∈ I, r q) := by
  obtain ⟨I, hmain⟩ := exists_normalizedCumulativeCell_covariance_of_nativeExteriorCoupling
    D hfinite Ncut σ U θ ν hν t Q x y c hsep
  refine ⟨I, ?_⟩
  rw [integral_cumulativeCellObservable_centered_mul D hfinite Ncut σ U θ
    (normalizedUnitCellQuadratic U ν hν t Q) x y _ _ rfl rfl]
  exact (le_abs_self _).trans hmain

/-- Per-coordinate square disagreement control gives an explicit cardinality
and rate bound; the rate is geometric mixing data, not a covariance premise. -/
theorem exists_normalizedCumulativeCell_signedCovariance_le_card_rate
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) (x y : Lattice)
    {E C : Set (Axis × Lattice)} {r : Axis × Lattice → ℝ}
    (c : NativeExteriorCoupling D E C r)
    (hsep : ∀ z : Lattice,
      |(cellAnchor U θ y - z).1| ≤ 1 → |(cellAnchor U θ y - z).2| ≤ 1 →
      ∀ q ∈ arrowObservationBox z (max U.m U.n + 1 + 2 ^ Ncut + 1), q ∈ E \ C)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hrate : ∀ q, r q ≤ ρ ^ 2) :
    ∃ I : Finset (Axis × Lattice),
      (∫ ω, (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x ω -
          ∫ η, normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x η ∂D.π) *
        (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y ω -
          ∫ η, normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y η ∂D.π) ∂D.π) ≤
        2 * Real.sqrt
          (Real.sqrt (∫ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ
              ν hν t Q x ω ^ 4 ∂D.π) *
            Real.sqrt (∫ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ
              ν hν t Q y ω ^ 4 ∂D.π)) * Real.sqrt (I.card) * ρ := by
  obtain ⟨I, hmain⟩ := exists_normalizedCumulativeCell_signedCovariance_le_of_nativeExteriorCoupling
    D hfinite Ncut σ U θ ν hν t Q x y c hsep
  refine ⟨I, ?_⟩
  have hsum : (∑ q ∈ I, r q) ≤ (I.card : ℝ) * ρ ^ 2 := by
    calc
      (∑ q ∈ I, r q) ≤ ∑ _q ∈ I, ρ ^ 2 := by
        apply Finset.sum_le_sum
        intro q hq
        exact hrate q
      _ = (I.card : ℝ) * ρ ^ 2 := by simp
  have hsqrt : Real.sqrt (∑ q ∈ I, r q) ≤ Real.sqrt (I.card) * ρ := by
    calc
      Real.sqrt (∑ q ∈ I, r q) ≤ Real.sqrt ((I.card : ℝ) * ρ ^ 2) :=
        Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (I.card) * ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg hρ]
  calc
    (∫ ω, (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x ω -
        ∫ η, normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x η ∂D.π) *
      (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y ω -
        ∫ η, normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y η ∂D.π) ∂D.π) ≤
        2 * Real.sqrt
          (Real.sqrt (∫ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ
              ν hν t Q x ω ^ 4 ∂D.π) *
            Real.sqrt (∫ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ
              ν hν t Q y ω ^ 4 ∂D.π)) * Real.sqrt (∑ q ∈ I, r q) := hmain
    _ ≤ 2 * Real.sqrt
          (Real.sqrt (∫ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ
              ν hν t Q x ω ^ 4 ∂D.π) *
            Real.sqrt (∫ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ
              ν hν t Q y ω ^ 4 ∂D.π)) * (Real.sqrt (I.card) * ρ) := by
      apply mul_le_mul_of_nonneg_left hsqrt
      positivity
    _ = 2 * Real.sqrt
          (Real.sqrt (∫ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ
              ν hν t Q x ω ^ 4 ∂D.π) *
            Real.sqrt (∫ ω, normalizedCumulativeCellObservable D hfinite Ncut σ U θ
              ν hν t Q y ω ^ 4 ∂D.π)) * Real.sqrt (I.card) * ρ := by ring

end
end SquareIce.RaySpinka.NativeCellCovariance
