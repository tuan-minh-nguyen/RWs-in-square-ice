/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.NormalizedGridRateOneReturn

/-!
# Cell-level outer and slit bounds for the normalized rate-one return

This module removes two redundant layers of hypotheses from the concrete
normalized coefficient-one return.  The outer-layer error constant is obtained
from the compact-local envelope already used for Morera continuation: the
closed radial layer and its Joukowski image are compact.  On the real focal
slit, a uniform pointwise error bound for the native finite-cell coarse matrix
integrates to an error bound for its normalized expectation under a probability
law.

The remaining pointwise cell estimate is deliberately not proved here.  The
rectangle is fixed, the normalization is fixed, and no scale-uniform,
changing-cell, physical-response, QIP, or moment statement is asserted.
-/

open Set Function Matrix Complex Filter
open scoped Topology BigOperators ComplexOrder InnerProductSpace

namespace SquareIce.Analysis.NormalizedGridRateOneCellBound

noncomputable section

open MeasureTheory
open SquareIce.FiniteCell SquareIce.CellGrid
open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.Analysis.GridComplexCellContinuation
open SquareIce.Analysis.GridRealCellIdentification
open SquareIce.Analysis.JoukowskiTwoConstants
open SquareIce.Analysis.NormalizedExpectedCellContinuation
open SquareIce.Analysis.NormalizedGridRateOneReturn

private abbrev gridDatumIndex :=
  Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))

/-- The closed radial layer is compact, including degenerate choices of its
outer radius. -/
theorem isCompact_radialLayer (Q : ℝ) : IsCompact (radialLayer Q) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · have hb : Bornology.IsBounded (Metric.closedBall (0 : ℂ) Q) :=
      Metric.isBounded_closedBall
    apply hb.subset
    intro w hw
    simpa [radialLayer, Metric.mem_closedBall, dist_zero_right] using hw.2

/-- The Joukowski image of a closed radial layer is compact: the lower radial
bound excludes the pole at zero. -/
theorem isCompact_joukowskiLayer (c L Q : ℝ) :
    IsCompact (joukowskiLayer c L Q) := by
  apply (isCompact_radialLayer Q).image_of_continuousOn
  unfold joukowski
  apply ContinuousOn.add continuousOn_const
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.add continuousOn_id
  apply continuousOn_id.inv₀
  intro w hw
  have hw1 : 1 ≤ ‖w‖ := hw.1
  exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le zero_lt_one hw1))

/-- A compact-local `L¹` envelope bounds the centered normalized expected entry
on every compact subset of the right half-plane.  This strengthens the existing
uncentered compact bound without adding an error hypothesis. -/
theorem normalizedExpectedGridCoarseMatrix_sub_one_boundedOn_compact
    (R : Rect) (μ : Measure (R.Face → ℝ)) [SFinite μ]
    (w : gridDatumIndex → ℝ) {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ rightHalfPlane)
    (hdom : ∀ i j, CompactL1Dominated (fun z h => gridCoarseContinuation R h z i j)
      μ rightHalfPlane) (i j : gridDatumIndex) :
    ∃ M : ℝ, ∀ z ∈ K,
      ‖(normalizedExpectedGridCoarseMatrix R μ w z - (1 : Matrix
        gridDatumIndex gridDatumIndex ℂ)) i j‖ ≤ M := by
  obtain ⟨M, hM⟩ := normalizedExpectedGridCoarseMatrix_boundedOn_compact
    R μ w hK hsub hdom i j
  refine ⟨M + 1, fun z hz => ?_⟩
  calc
    ‖(normalizedExpectedGridCoarseMatrix R μ w z - (1 : Matrix
        gridDatumIndex gridDatumIndex ℂ)) i j‖ ≤
        ‖normalizedExpectedGridCoarseMatrix R μ w z i j‖ +
          ‖(1 : Matrix gridDatumIndex gridDatumIndex ℂ) i j‖ := by
      simpa only [Matrix.sub_apply] using norm_sub_le
        (normalizedExpectedGridCoarseMatrix R μ w z i j)
        ((1 : Matrix gridDatumIndex gridDatumIndex ℂ) i j)
    _ ≤ M + 1 := by
      apply add_le_add (hM z hz)
      classical
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma rateOneLayer_subset_rightHalfPlane :
    joukowskiLayer (8 / 3 : ℝ) (1 / 2 : ℝ) (7 / 2 : ℝ) ⊆ rightHalfPlane := by
  apply subset_closure.trans
  apply closure_joukowskiLayer_subset_rightHalfPlane <;> norm_num

/-- The explicit outer-error constant selected from the already-required
compact-local `L¹` envelope at the rate-one Joukowski geometry. -/
noncomputable def rateOneOuterErrorBound
    (R : Rect) (μ : Measure (R.Face → ℝ)) [SFinite μ]
    (w : gridDatumIndex → ℝ)
    (hdom : ∀ i j, CompactL1Dominated (fun z h => gridCoarseContinuation R h z i j)
      μ rightHalfPlane) (i j : gridDatumIndex) : ℝ :=
  Classical.choose
    (normalizedExpectedGridCoarseMatrix_sub_one_boundedOn_compact R μ w
      (isCompact_joukowskiLayer (8 / 3 : ℝ) (1 / 2 : ℝ) (7 / 2 : ℝ))
      rateOneLayer_subset_rightHalfPlane hdom i j)

/-- Specification of the envelope-derived outer error constant on the complete
literal Joukowski layer used by the rate-one return. -/
theorem rateOneOuterErrorBound_spec
    (R : Rect) (μ : Measure (R.Face → ℝ)) [SFinite μ]
    (w : gridDatumIndex → ℝ)
    (hdom : ∀ i j, CompactL1Dominated (fun z h => gridCoarseContinuation R h z i j)
      μ rightHalfPlane) (i j : gridDatumIndex) :
    ∀ z ∈ joukowskiLayer (8 / 3 : ℝ) (1 / 2 : ℝ) (7 / 2 : ℝ),
      ‖(normalizedExpectedGridCoarseMatrix R μ w z - (1 : Matrix
        gridDatumIndex gridDatumIndex ℂ)) i j‖ ≤
        rateOneOuterErrorBound R μ w hdom i j := by
  exact Classical.choose_spec
    (normalizedExpectedGridCoarseMatrix_sub_one_boundedOn_compact R μ w
      (isCompact_joukowskiLayer (8 / 3 : ℝ) (1 / 2 : ℝ) (7 / 2 : ℝ))
      rateOneLayer_subset_rightHalfPlane hdom i j)

/-- At a positive real rate, a pointwise error bound for the actual native
finite-cell coarse matrix integrates to the same error bound for the centered
normalized expected entry.  The probability normalization is exact. -/
theorem normalizedExpectedGridCoarseMatrix_norm_sub_one_le_of_pointwise_nativeCoarse
    (R : Rect) (μ : Measure (R.Face → ℝ)) [IsProbabilityMeasure μ]
    (w : gridDatumIndex → ℝ) (i j : gridDatumIndex) {y ε : ℝ}
    (hy : 0 < y)
    (hmeas : AEStronglyMeasurable (fun h => gridCoarseContinuation R h (y : ℂ) i j) μ)
    (hpoint : ∀ h, |w i * FiniteCell.coarseMatrix
      (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) y hy
      (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
      (Rect.potZero R) (Rect.solZero R) i j * w j -
      (1 : Matrix gridDatumIndex gridDatumIndex ℝ) i j| ≤ ε) :
    ‖(normalizedExpectedGridCoarseMatrix R μ w (y : ℂ) - (1 : Matrix
      gridDatumIndex gridDatumIndex ℂ)) i j‖ ≤ ε := by
  classical
  let f : (R.Face → ℝ) → ℂ := fun h =>
    (w i : ℂ) * gridCoarseContinuation R h (y : ℂ) i j * (w j : ℂ)
  let δ : ℂ := (1 : Matrix gridDatumIndex gridDatumIndex ℂ) i j
  have hfmeas : AEStronglyMeasurable f μ := (hmeas.const_mul (w i : ℂ)).mul_const (w j : ℂ)
  have hpointC (h : R.Face → ℝ) : ‖f h - δ‖ ≤ ε := by
    have heq : f h - δ = ((w i * FiniteCell.coarseMatrix
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) y hy
        (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j * w j -
        (1 : Matrix gridDatumIndex gridDatumIndex ℝ) i j : ℝ) : ℂ) := by
      dsimp only [f, δ]
      rw [gridCoarseContinuation_ofReal_eq_coarseMatrix y hy R h]
      simp only [ofRealMatrix, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> norm_cast
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    exact hpoint h
  have hδ : ‖δ‖ ≤ 1 := by
    dsimp only [δ]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hfInt : Integrable f μ := by
    apply Integrable.of_bound hfmeas (ε + 1)
    filter_upwards [] with h
    calc
      ‖f h‖ ≤ ‖f h - δ‖ + ‖δ‖ := by
        simpa only [sub_add_cancel] using norm_add_le (f h - δ) δ
      _ ≤ ε + 1 := add_le_add (hpointC h) hδ
  change ‖(∫ h, f h ∂μ) - δ‖ ≤ ε
  calc
    ‖(∫ h, f h ∂μ) - δ‖ = ‖∫ h, (f h - δ) ∂μ‖ := by
      rw [MeasureTheory.integral_sub hfInt (integrable_const δ)]
      simp
    _ ≤ ε * μ.real Set.univ :=
      MeasureTheory.norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall hpointC)
    _ = ε := by simp

/-- **Coefficient-one return from a pointwise native-cell slit estimate.**
The outer constant is constructed from the compact-local envelope rather than
assumed separately.  The only remaining error estimate is the displayed
pointwise native finite-cell minimizer bound on the focal slit. -/
theorem normalizedExpectedGridCoarseMatrix_rate_one_entry_norm_sub_one_le_of_pointwise_nativeCoarse
    (R : Rect) (μ : Measure (R.Face → ℝ)) [IsProbabilityMeasure μ]
    (w : gridDatumIndex → ℝ)
    (hmeas : ∀ i j, ∀ z ∈ rightHalfPlane,
      AEStronglyMeasurable (fun h => gridCoarseContinuation R h z i j) μ)
    (hdom : ∀ i j, CompactL1Dominated (fun z h => gridCoarseContinuation R h z i j)
      μ rightHalfPlane)
    (hFubini : ∀ i j z₁ z₂, Rectangle z₁ z₂ ⊆ rightHalfPlane →
      RectangleFubiniIntegrable (fun z h => gridCoarseContinuation R h z i j) μ z₁ z₂)
    (i j : gridDatumIndex) {ε : ℝ}
    (hpoint : ∀ y ∈ focalSlit (8 / 3 : ℝ) (1 / 2 : ℝ), ∀ hy : 0 < y, ∀ h,
      |w i * FiniteCell.coarseMatrix
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) y hy
        (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j * w j -
        (1 : Matrix gridDatumIndex gridDatumIndex ℝ) i j| ≤ ε) :
    ‖(normalizedExpectedGridCoarseMatrix R μ w (1 : ℂ) - (1 : Matrix
      gridDatumIndex gridDatumIndex ℂ)) i j‖ ≤
      ε ^ (1 - Real.log 3 / Real.log (7 / 2 : ℝ)) *
        (rateOneOuterErrorBound R μ w hdom i j) ^
          (Real.log 3 / Real.log (7 / 2 : ℝ)) := by
  apply normalizedExpectedGridCoarseMatrix_rate_one_entry_norm_sub_one_le
    R μ w hmeas hdom hFubini i j (rateOneOuterErrorBound_spec R μ w hdom i j)
  intro y hy
  have hypos : 0 < y := by
    have hlo := hy.1
    change (8 / 3 : ℝ) - 2 * (1 / 2 : ℝ) ≤ y at hlo
    norm_num at hlo ⊢
    linarith
  apply normalizedExpectedGridCoarseMatrix_norm_sub_one_le_of_pointwise_nativeCoarse
    R μ w i j hypos (hmeas i j (y : ℂ) (by simpa [rightHalfPlane] using hypos))
  intro h
  exact hpoint y hy hypos h

end
end SquareIce.Analysis.NormalizedGridRateOneCellBound
