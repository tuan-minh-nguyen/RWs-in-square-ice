import SquareIce.Analysis.O3ActualCellMixingAverage
import SquareIce.Probability.TiledCorrectorQbrsumResidualOccupation

/-!
# Second-moment control of near actual-cell covariances

For an arbitrary deterministic centering of the literal cumulative cell, the
sum of its individual centered second moments bounds every signed centered
pair integral.  The proof is integral Cauchy--Schwarz followed by monotonicity
of the finite sum of nonnegative second moments.  Consequently the near
hypothesis in the accepted near/far grid estimate can be removed, leaving only
the genuinely statistical far hypothesis.

No centering value is required to be a mean, no equal-energy hypothesis is
used, and no covariance rate is asserted.
-/

open scoped BigOperators
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3ActualCellMixingAverage
open SquareIce.CellAveraging

noncomputable section

/-- The explicit sum of the individual centered second moments of the actual
cell observables.  Centers may differ from cell to cell and need not be means. -/
noncomputable def cumulativeCellObservable_centeredSecondMomentBudget
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (c : Fin N × Fin N → Lattice)
    (F : (Rect.Face U → ℝ) → ℝ) (m : Fin N × Fin N → ℝ) : ℝ :=
  ∑ q : Fin N × Fin N,
    ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q) ^ 2 ∂D.π

/-- The second-moment budget is nonnegative, including for the empty grid. -/
theorem cumulativeCellObservable_centeredSecondMomentBudget_nonneg
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (c : Fin N × Fin N → Lattice)
    (F : (Rect.Face U → ℝ) → ℝ) (m : Fin N × Fin N → ℝ) :
    0 ≤ cumulativeCellObservable_centeredSecondMomentBudget
      D hfinite Ncut σ U θ c F m := by
  unfold cumulativeCellObservable_centeredSecondMomentBudget
  exact Finset.sum_nonneg fun q _ => integral_nonneg fun ω => sq_nonneg _

/-- Every signed centered product integral, near or far, is at most the sum of
all individual centered second moments.  On a probability law this is a
Cauchy--Schwarz bound, not an assertion of independence or covariance decay. -/
theorem integral_cumulativeCellObservable_centered_mul_le_secondMomentBudget
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (c : Fin N × Fin N → Lattice)
    (F : (Rect.Face U → ℝ) → ℝ) (m : Fin N × Fin N → ℝ)
    (q q' : Fin N × Fin N) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q) *
      (cumulativeCellObservable D hfinite Ncut σ U θ F (c q') ω - m q') ∂D.π) ≤
      cumulativeCellObservable_centeredSecondMomentBudget
        D hfinite Ncut σ U θ c F m := by
  let X : Fin N × Fin N → Environment → ℝ := fun r ω =>
    cumulativeCellObservable D hfinite Ncut σ U θ F (c r) ω - m r
  let A : ℝ := ∑ r : Fin N × Fin N, ∫ ω, X r ω ^ 2 ∂D.π
  change (∫ ω, X q ω * X q' ω ∂D.π) ≤ A
  have hprod : ∀ r r', Integrable (fun ω => X r ω * X r' ω) D.π := by
    intro r r'
    exact integrable_cumulativeCellObservable_centered_mul
      D hfinite Ncut σ U θ F (c r) (c r') (m r) (m r')
  have hsq (r : Fin N × Fin N) : Integrable (fun ω => X r ω ^ 2) D.π := by
    simpa only [pow_two] using hprod r r
  have hsecond (r : Fin N × Fin N) : 0 ≤ ∫ ω, X r ω ^ 2 ∂D.π :=
    integral_nonneg fun ω => sq_nonneg _
  have hA : 0 ≤ A := Finset.sum_nonneg fun r _ => hsecond r
  have hsingle (r : Fin N × Fin N) : (∫ ω, X r ω ^ 2 ∂D.π) ≤ A := by
    exact Finset.single_le_sum (fun s _ => hsecond s) (Finset.mem_univ r)
  have hcs : |∫ ω, X q ω * X q' ω ∂D.π| ≤
      Real.sqrt (∫ ω, X q ω ^ 2 ∂D.π) *
        Real.sqrt (∫ ω, X q' ω ^ 2 ∂D.π) := by
    apply InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
      (hsq q) (hsq q')
      (ae_of_all _ fun ω => sq_nonneg _) (ae_of_all _ fun ω => sq_nonneg _)
    filter_upwards [] with ω
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_mul]
  calc
    (∫ ω, X q ω * X q' ω ∂D.π) ≤ |∫ ω, X q ω * X q' ω ∂D.π| := le_abs_self _
    _ ≤ Real.sqrt (∫ ω, X q ω ^ 2 ∂D.π) *
        Real.sqrt (∫ ω, X q' ω ^ 2 ∂D.π) := hcs
    _ = Real.sqrt ((∫ ω, X q ω ^ 2 ∂D.π) * ∫ ω, X q' ω ^ 2 ∂D.π) :=
      (Real.sqrt_mul (hsecond q) _).symm
    _ ≤ Real.sqrt (A * A) := Real.sqrt_le_sqrt
      (mul_le_mul (hsingle q) (hsingle q') (hsecond q') hA)
    _ = A := Real.sqrt_mul_self hA

/-- Actual-cell grid covariance estimate with the near premise discharged by
the explicit second-moment budget.  Only the signed far-covariance premise and
its nonnegativity remain, together with the positive grid-size premise of the
accepted near/far summation theorem. -/
theorem integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_far_covariance
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (c : Fin N × Fin N → Lattice)
    (F : (Rect.Face U → ℝ) → ℝ) (m : Fin N × Fin N → ℝ)
    (d : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hfar : ∀ q q', q' ∉ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q) *
        (cumulativeCellObservable D hfinite Ncut σ U θ F (c q') ω - m q') ∂D.π) ≤ B) :
    (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q)) ^ 2 ∂D.π) ≤
      cumulativeCellObservable_centeredSecondMomentBudget D hfinite Ncut σ U θ c F m *
        ((2 * (d : ℝ) + 1) / (N : ℝ)) ^ 2 + B := by
  apply integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_covariance
    D hfinite Ncut σ U θ hN c F m d
    (cumulativeCellObservable_centeredSecondMomentBudget_nonneg
      D hfinite Ncut σ U θ c F m) hB _ hfar
  intro q q' _hnear
  exact integral_cumulativeCellObservable_centered_mul_le_secondMomentBudget
    D hfinite Ncut σ U θ c F m q q'

end
end SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear
