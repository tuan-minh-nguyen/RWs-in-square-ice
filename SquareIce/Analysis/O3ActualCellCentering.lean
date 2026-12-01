import SquareIce.Components.CumulativeFairResidual

/-!
# Product and centering interfaces for actual cumulative cells

The covariance summation for an `N × N` array of cells needs two inputs before
any spatial mixing estimate can be invoked: products at two arbitrary cell
anchors must be integrable, and centering must be done with the means of the
same fixed-phase, fixed-offset observables. This file proves both on the
literal cumulative square-ice cell field. Finite range supplies all moments;
no independence, product law between cells, or covariance decay is assumed.
-/

open scoped BigOperators
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellCentering

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid

noncomputable section

/-- A scalar observable of the actual cumulative cell at one lattice anchor.
This is only an evaluation alias: the phase, offset, stream normalization and
cell data are those of `cumulativeAugmentedFaceField`. -/
noncomputable def cumulativeCellObservable
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x : Lattice) (ω : Environment) : ℝ :=
  F (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut)
    U ((ω, σ), θ) x)

private noncomputable def actualCellMap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice) :
    FiniteRangeMap Environment (Rect.Face U → ℝ) :=
  phaseCellDataFixedMapOfFiniteRange
    (cumulativeAugmentedFaceField D hfinite Ncut)
    (cumulativeNormalized_finiteRange D hfinite Ncut) σ U θ x

private lemma actualCellMap_apply
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x : Lattice) (ω : Environment) :
    F ((actualCellMap D hfinite Ncut σ U θ x).toFun ω) =
      cumulativeCellObservable D hfinite Ncut σ U θ F x ω := rfl

/-- Products of one actual scalar cell observable at two arbitrary anchors are
integrable. This is the pairwise-integrability input needed before a near/far
covariance estimate can be summed; it is not itself such an estimate. -/
theorem integrable_cumulativeCellObservable_mul
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x y : Lattice) :
    Integrable (fun ω =>
      cumulativeCellObservable D hfinite Ncut σ U θ F x ω *
        cumulativeCellObservable D hfinite Ncut σ U θ F y ω) D.π := by
  let A := actualCellMap D hfinite Ncut σ U θ x
  let B := actualCellMap D hfinite Ncut σ U θ y
  have h := (A.pair B).integrable_comp (μ := D.π)
    (fun z : (Rect.Face U → ℝ) × (Rect.Face U → ℝ) => F z.1 * F z.2)
  simpa only [A, B, FiniteRangeMap.pair_toFun, actualCellMap_apply] using h

/-- The same product integrability after centering by arbitrary deterministic
values. In the application these values are the two fixed-phase cell means. -/
theorem integrable_cumulativeCellObservable_centered_mul
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x y : Lattice) (mx my : ℝ) :
    Integrable (fun ω =>
      (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) *
        (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my)) D.π := by
  let A := actualCellMap D hfinite Ncut σ U θ x
  let B := actualCellMap D hfinite Ncut σ U θ y
  have h := (A.pair B).integrable_comp (μ := D.π)
    (fun z : (Rect.Face U → ℝ) × (Rect.Face U → ℝ) =>
      (F z.1 - mx) * (F z.2 - my))
  simpa only [A, B, FiniteRangeMap.pair_toFun, actualCellMap_apply] using h

private lemma integral_centered_mul_eq_of_integrable
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {X Y : α → ℝ} (mx my : ℝ)
    (hX : Integrable X μ) (hY : Integrable Y μ)
    (hXY : Integrable (fun a => X a * Y a) μ) :
    (∫ a, (X a - mx) * (Y a - my) ∂μ) =
      (∫ a, X a * Y a ∂μ) - mx * (∫ a, Y a ∂μ) -
        my * (∫ a, X a ∂μ) + mx * my := by
  have hrearr : (fun a => (X a - mx) * (Y a - my)) = fun a =>
      (X a * Y a - mx * Y a - my * X a) + mx * my := by
    funext a
    ring
  rw [hrearr]
  have hsum : (∫ a, X a * Y a - mx * Y a - my * X a + mx * my ∂μ) =
      (∫ a, X a * Y a - mx * Y a - my * X a ∂μ) + ∫ _a, mx * my ∂μ :=
    integral_add ((hXY.sub (hY.const_mul mx)).sub (hX.const_mul my))
      (integrable_const _)
  have hsub₁ : (∫ a, X a * Y a - mx * Y a - my * X a ∂μ) =
      (∫ a, X a * Y a - mx * Y a ∂μ) - ∫ a, my * X a ∂μ :=
    integral_sub (hXY.sub (hY.const_mul mx)) (hX.const_mul my)
  have hsub₂ : (∫ a, X a * Y a - mx * Y a ∂μ) =
      (∫ a, X a * Y a ∂μ) - ∫ a, mx * Y a ∂μ :=
    integral_sub hXY (hY.const_mul mx)
  rw [hsum, hsub₁, hsub₂, integral_const_mul, integral_const_mul, integral_const]
  simp

/-- Centering two actual cell observables by their own fixed-phase means gives
exactly the raw second moment minus the product of those means. -/
theorem integral_cumulativeCellObservable_centered_mul
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x y : Lattice) (mx my : ℝ)
    (hmx : (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x ω ∂D.π) = mx)
    (hmy : (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F y ω ∂D.π) = my) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) *
      (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my) ∂D.π) =
      (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x ω *
        cumulativeCellObservable D hfinite Ncut σ U θ F y ω ∂D.π) - mx * my := by
  let A := actualCellMap D hfinite Ncut σ U θ x
  let B := actualCellMap D hfinite Ncut σ U θ y
  have hX : Integrable (cumulativeCellObservable D hfinite Ncut σ U θ F x) D.π := by
    have h := A.integrable_comp (μ := D.π) F
    simpa only [A, actualCellMap_apply] using h
  have hY : Integrable (cumulativeCellObservable D hfinite Ncut σ U θ F y) D.π := by
    have h := B.integrable_comp (μ := D.π) F
    simpa only [B, actualCellMap_apply] using h
  rw [integral_centered_mul_eq_of_integrable D.π mx my hX hY
    (integrable_cumulativeCellObservable_mul D hfinite Ncut σ U θ F x y), hmx, hmy]
  ring

/-- Exact centered second moment of a weighted square array of actual cells.
The normalization is `N⁻²` before averaging and `N⁻⁴` in the covariance sum.
Only the previously proved pairwise integrability is used. -/
theorem integral_cumulativeCellObservable_centered_gridAverage_sq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (c : Fin N × Fin N → Lattice)
    (F : (Rect.Face U → ℝ) → ℝ) (m : ℝ) :
    (∫ ω, ((((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N, cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω) - m) ^ 2 ∂D.π) =
      (((N : ℝ) ^ 2)⁻¹) ^ 2 *
        ∑ q : Fin N × Fin N, ∑ q' : Fin N × Fin N,
          ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m) *
            (cumulativeCellObservable D hfinite Ncut σ U θ F (c q') ω - m) ∂D.π := by
  let X : Fin N × Fin N → Environment → ℝ := fun q ω =>
    cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m
  have hprod : ∀ q q', Integrable (fun ω => X q ω * X q' ω) D.π := by
    intro q q'
    exact integrable_cumulativeCellObservable_centered_mul
      D hfinite Ncut σ U θ F (c q) (c q') m m
  have hcenter (ω : Environment) :
      (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N, cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω) - m =
        ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N, X q ω := by
    dsimp only [X]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [Fintype.card_prod]
    field_simp [hn]
  simp_rw [hcenter]
  simp only [mul_pow]
  rw [integral_const_mul]
  congr 1
  have he (ω : Environment) : (∑ q : Fin N × Fin N, X q ω) ^ 2 =
      ∑ q : Fin N × Fin N, ∑ q' : Fin N × Fin N, X q ω * X q' ω := by
    rw [pow_two, Finset.sum_mul_sum]
  simp only [he]
  rw [integral_finsetSum Finset.univ]
  · apply Finset.sum_congr rfl
    intro q _
    rw [integral_finsetSum Finset.univ]
    intro q' _
    exact hprod q q'
  · intro q _
    exact integrable_finsetSum _ (fun q' _ => hprod q q')

end
end SquareIce.ComponentBandBridge.O3ActualCellCentering
