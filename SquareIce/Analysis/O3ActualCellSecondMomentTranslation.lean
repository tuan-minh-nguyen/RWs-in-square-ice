/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ActualCellSecondMomentNear

/-!
# Translation of actual-cell centered second moments

Even translations act on the literal cumulative phase field without changing
its fixed checkerboard phase.  Restricting the field to a cell also shifts the
grid offset.  This file keeps that offset shift explicit, transports ordinary
and centered moments by stationarity, and identifies the stronger same-offset
condition `offsetCast U z = 0`.

For the explicit cell-period grid with displacements `(2*U.m*i, 2*U.n*j)`,
both parity and same-offset conditions hold.  Its centered second-moment
budget is therefore the number of cells times the moment at the base cell.
No equal-energy premise, independence, or covariance-decay hypothesis is used.
-/

open scoped BigOperators
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3ActualCellMixingAverage O3ActualCellSecondMomentNear
open SquareIce.CellAveraging
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

noncomputable section

/-- Pointwise covariance of the literal fixed-phase cell observable under an
even translation.  The same cell shape is retained, and the offset and sample
point shift by exactly the displacement appearing in `cellAnchor_translate`. -/
theorem cumulativeCellObservable_translate_of_even
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (z : Lattice) (hz : EvenFace z)
    (x : Lattice) (ω : Environment) :
    cumulativeCellObservable D hfinite Ncut σ U (θ - offsetCast U z) F
        (x - z) (SquareIce.translate z ω) =
      cumulativeCellObservable D hfinite Ncut σ U θ F x ω := by
  have h := congrArg F (augmentedCellFaceData_translate
    (cumulativeAugmentedFaceField D hfinite Ncut) U z x ((ω, σ), θ))
  simpa only [cumulativeCellObservable, augmentedJointTranslate,
    PhaseAugmented.augTranslate, phaseIncrement_eq_zero_of_even hz, zero_add] using h

/-- Stationarity transports every scalar function of the actual cell value.
This is an equality of ordinary integrals, not merely equality in distribution. -/
theorem integral_cumulativeCellObservable_comp_translate_of_even
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (z : Lattice) (hz : EvenFace z)
    (x : Lattice) (Φ : ℝ → ℝ) :
    (∫ ω, Φ (cumulativeCellObservable D hfinite Ncut σ U θ F x ω) ∂D.π) =
      ∫ ω, Φ (cumulativeCellObservable D hfinite Ncut σ U
        (θ - offsetCast U z) F (x - z) ω) ∂D.π := by
  let g : Environment → ℝ := fun ω =>
    Φ (cumulativeCellObservable D hfinite Ncut σ U
      (θ - offsetCast U z) F (x - z) ω)
  have htrans : (∫ ω, g (SquareIce.translate z ω) ∂D.π) = ∫ ω, g ω ∂D.π :=
    MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) g
  calc
    (∫ ω, Φ (cumulativeCellObservable D hfinite Ncut σ U θ F x ω) ∂D.π) =
        ∫ ω, g (SquareIce.translate z ω) ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω =>
        congrArg Φ (cumulativeCellObservable_translate_of_even
          D hfinite Ncut σ U θ F z hz x ω).symm
    _ = ∫ ω, g ω ∂D.π := htrans

/-- The ordinary first moment of an actual cell is invariant under the exact
translated cell and offset. -/
theorem integral_cumulativeCellObservable_translate_of_even
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (z : Lattice) (hz : EvenFace z)
    (x : Lattice) :
    (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x ω ∂D.π) =
      ∫ ω, cumulativeCellObservable D hfinite Ncut σ U
        (θ - offsetCast U z) F (x - z) ω ∂D.π := by
  simpa only [] using integral_cumulativeCellObservable_comp_translate_of_even
    D hfinite Ncut σ U θ F z hz x (fun t => t)

/-- The centered second moment transports with the same deterministic center
on both sides. -/
theorem integral_cumulativeCellObservable_centered_sq_translate_of_even
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (z : Lattice) (hz : EvenFace z)
    (x : Lattice) (m : ℝ) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - m) ^ 2 ∂D.π) =
      ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U
        (θ - offsetCast U z) F (x - z) ω - m) ^ 2 ∂D.π := by
  simpa only [] using integral_cumulativeCellObservable_comp_translate_of_even
    D hfinite Ncut σ U θ F z hz x (fun t => (t - m) ^ 2)

/-- The signed centered product at two cells transports under one common even
translation, with both centers retained. -/
theorem integral_cumulativeCellObservable_centered_mul_translate_of_even
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (z : Lattice) (hz : EvenFace z)
    (x y : Lattice) (mx my : ℝ) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) *
        (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my) ∂D.π) =
      ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U
          (θ - offsetCast U z) F (x - z) ω - mx) *
        (cumulativeCellObservable D hfinite Ncut σ U
          (θ - offsetCast U z) F (y - z) ω - my) ∂D.π := by
  let g : Environment → ℝ := fun ω =>
    (cumulativeCellObservable D hfinite Ncut σ U
        (θ - offsetCast U z) F (x - z) ω - mx) *
      (cumulativeCellObservable D hfinite Ncut σ U
        (θ - offsetCast U z) F (y - z) ω - my)
  have htrans : (∫ ω, g (SquareIce.translate z ω) ∂D.π) = ∫ ω, g ω ∂D.π :=
    MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) g
  calc
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) *
        (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my) ∂D.π) =
        ∫ ω, g (SquareIce.translate z ω) ∂D.π := by
      apply integral_congr_ae
      apply ae_of_all
      intro ω
      dsimp only [g]
      rw [cumulativeCellObservable_translate_of_even
          D hfinite Ncut σ U θ F z hz x ω,
        cumulativeCellObservable_translate_of_even
          D hfinite Ncut σ U θ F z hz y ω]
    _ = ∫ ω, g ω ∂D.π := htrans

/-- The complete centered second-moment budget transports by translating every
sample point and retaining its center.  The empty grid is included. -/
theorem cumulativeCellObservable_centeredSecondMomentBudget_translate_of_even
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (c : Fin N × Fin N → Lattice) (F : (Rect.Face U → ℝ) → ℝ)
    (m : Fin N × Fin N → ℝ) (z : Lattice) (hz : EvenFace z) :
    cumulativeCellObservable_centeredSecondMomentBudget
        D hfinite Ncut σ U θ c F m =
      cumulativeCellObservable_centeredSecondMomentBudget
        D hfinite Ncut σ U (θ - offsetCast U z) (fun q => c q - z) F m := by
  unfold cumulativeCellObservable_centeredSecondMomentBudget
  apply Finset.sum_congr rfl
  intro q _hq
  exact integral_cumulativeCellObservable_centered_sq_translate_of_even
    D hfinite Ncut σ U θ F z hz (c q) (m q)

/-- A same-offset copy of a centered second moment requires precisely the
additional offset-period condition, in addition to even parity. -/
theorem integral_cumulativeCellObservable_centered_sq_eq_of_period_translate
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (z : Lattice) (hz : EvenFace z)
    (hzoff : offsetCast U z = 0) (x : Lattice) (m : ℝ) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - m) ^ 2 ∂D.π) =
      ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F (x - z) ω - m) ^ 2
        ∂D.π := by
  simpa only [hzoff, sub_zero] using
    integral_cumulativeCellObservable_centered_sq_translate_of_even
      D hfinite Ncut σ U θ F z hz x m

/-- If every grid point is an even, offset-period translate of one base point,
then the whole near budget is the grid cardinal times the base centered second
moment.  The translation witnesses and the common center are explicit. -/
theorem cumulativeCellObservable_centeredSecondMomentBudget_eq_card_mul_of_period_translates
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (c : Fin N × Fin N → Lattice) (x₀ : Lattice)
    (F : (Rect.Face U → ℝ) → ℝ) (m₀ : ℝ)
    (hc : ∀ q, ∃ z : Lattice, EvenFace z ∧ offsetCast U z = 0 ∧ c q - z = x₀) :
    cumulativeCellObservable_centeredSecondMomentBudget
        D hfinite Ncut σ U θ c F (fun _ => m₀) =
      (N : ℝ) ^ 2 *
        ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2
          ∂D.π := by
  have hterm (q : Fin N × Fin N) :
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m₀) ^ 2
          ∂D.π) =
        ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2
          ∂D.π := by
    obtain ⟨z, hz, hzoff, hq⟩ := hc q
    rw [integral_cumulativeCellObservable_centered_sq_eq_of_period_translate
      D hfinite Ncut σ U θ F z hz hzoff (c q) m₀, hq]
  unfold cumulativeCellObservable_centeredSecondMomentBudget
  simp_rw [hterm]
  simp [Finset.sum_const, nsmul_eq_mul, pow_two]

/-- The rectangular grid whose coordinate displacements are twice the cell
periods.  It is an explicit family of even, offset-period translates. -/
def cumulativeCellPeriodicGrid (U : Rect) {N : ℕ} (x₀ : Lattice) :
    Fin N × Fin N → Lattice := fun q =>
  x₀ + (2 * (U.m : ℤ) * (q.1.val : ℤ), 2 * (U.n : ℤ) * (q.2.val : ℤ))

/-- On the explicit cell-period grid, the centered second-moment budget is
exactly `N²` times the base moment. -/
theorem cumulativeCellObservable_centeredSecondMomentBudget_periodicGrid
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (x₀ : Lattice) (F : (Rect.Face U → ℝ) → ℝ) (m₀ : ℝ) :
    cumulativeCellObservable_centeredSecondMomentBudget
        D hfinite Ncut σ U θ (cumulativeCellPeriodicGrid U (N := N) x₀) F (fun _ => m₀) =
      (N : ℝ) ^ 2 *
        ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2
          ∂D.π := by
  apply cumulativeCellObservable_centeredSecondMomentBudget_eq_card_mul_of_period_translates
  intro q
  refine ⟨(2 * (U.m : ℤ) * (q.1.val : ℤ),
    2 * (U.n : ℤ) * (q.2.val : ℤ)), ?_, ?_, ?_⟩
  · change Even (2 * (U.m : ℤ) * (q.1.val : ℤ) +
      2 * (U.n : ℤ) * (q.2.val : ℤ))
    simpa only [mul_assoc] using
      (even_two_mul ((U.m : ℤ) * (q.1.val : ℤ))).add
        (even_two_mul ((U.n : ℤ) * (q.2.val : ℤ)))
  · apply Prod.ext <;> simp [offsetCast, mul_assoc]
  · dsimp only [cumulativeCellPeriodicGrid]
    abel

/-- The actual-cell near/far estimate on the explicit periodic grid.  Only the
signed far-covariance premise remains; the near term is the base centered
second moment times `(2*d+1)²`, with no extra grid-size factor. -/
theorem integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_far_covariance
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (x₀ : Lattice) (F : (Rect.Face U → ℝ) → ℝ)
    (m₀ : ℝ) (d : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hfar : ∀ q q', q' ∉ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F
          (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀) *
        (cumulativeCellObservable D hfinite Ncut σ U θ F
          (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω - m₀) ∂D.π) ≤ B) :
    (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ F
            (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀)) ^ 2 ∂D.π) ≤
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2
          ∂D.π) * (2 * (d : ℝ) + 1) ^ 2 + B := by
  have hmain := integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_far_covariance
    D hfinite Ncut σ U θ hN (cumulativeCellPeriodicGrid U (N := N) x₀)
    F (fun _ => m₀) d hB hfar
  rw [cumulativeCellObservable_centeredSecondMomentBudget_periodicGrid] at hmain
  calc
    (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ F
            (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀)) ^ 2 ∂D.π) ≤
        ((N : ℝ) ^ 2 *
          ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2
            ∂D.π) * ((2 * (d : ℝ) + 1) / (N : ℝ)) ^ 2 + B := hmain
    _ = (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2
          ∂D.π) * (2 * (d : ℝ) + 1) ^ 2 + B := by
      have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp
end
end SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation
