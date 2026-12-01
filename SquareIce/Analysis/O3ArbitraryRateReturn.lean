import SquareIce.Analysis.NormalizedGridRateOneReturn

/-! Return to rate one from any fixed interval of sufficiently large rates.
The ellipse has a strictly positive distance from the imaginary axis.
The statistical bounds remain hypotheses on the same expected matrix. -/

open Set Function Matrix Complex Filter
open scoped Topology BigOperators ComplexOrder InnerProductSpace

namespace SquareIce.Analysis.NormalizedGridRateOneReturn

noncomputable section

open MeasureTheory
open SquareIce.FiniteCell SquareIce.CellGrid
open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.Analysis.GridComplexCellContinuation
open SquareIce.Analysis.GridRealCellIdentification
open SquareIce.Analysis.JoukowskiTwoConstants
open SquareIce.Analysis.NormalizedExpectedCellContinuation

private abbrev datumIndex :=
  Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))

theorem arbitraryRate_slit (ν₀ : ℝ) :
    focalSlit (ν₀ + 1 / 2) (1 / 4) = Set.Icc ν₀ (ν₀ + 1) := by
  unfold focalSlit
  congr 1 <;> ring

theorem arbitraryRate_radius_bounds {ν₀ : ℝ} (hν₀ : 1 < ν₀) :
    1 < joukowskiRadius (4 * ν₀ - 2) ∧
      joukowskiRadius (4 * ν₀ - 2) < 4 * ν₀ - 1 := by
  have ht : 2 < 4 * ν₀ - 2 := by linarith
  have hq := one_lt_joukowskiRadius ht
  have he := joukowskiRadius_spec ht
  have hp : 0 < (joukowskiRadius (4 * ν₀ - 2))⁻¹ :=
    inv_pos.mpr (lt_trans zero_lt_one hq)
  exact ⟨hq, by linarith⟩

theorem arbitraryRate_slitWeight_pos {ν₀ : ℝ} (hν₀ : 1 < ν₀) :
    0 < 1 - Real.log (joukowskiRadius (4 * ν₀ - 2)) /
      Real.log (4 * ν₀ - 1) :=
  slitWeight_pos (arbitraryRate_radius_bounds hν₀).1
    (arbitraryRate_radius_bounds hν₀).2

theorem arbitraryRate_return {f : ℂ → ℂ} {ν₀ ε M : ℝ}
    (hν₀ : 1 < ν₀) (hf : DifferentiableOn ℂ f rightHalfPlane)
    (hM : ∀ z ∈ joukowskiLayer (ν₀ + 1 / 2) (1 / 4) (4 * ν₀ - 1),
      ‖f z‖ ≤ M)
    (hε : ∀ y ∈ Set.Icc ν₀ (ν₀ + 1), ‖f (y : ℂ)‖ ≤ ε) :
    ‖f 1‖ ≤ ε ^ (1 - Real.log (joukowskiRadius (4 * ν₀ - 2)) /
      Real.log (4 * ν₀ - 1)) *
      M ^ (Real.log (joukowskiRadius (4 * ν₀ - 2)) / Real.log (4 * ν₀ - 1)) := by
  have hL : (0 : ℝ) < 1 / 4 := by norm_num
  have hx : (1 : ℝ) < ν₀ + 1 / 2 - 2 * (1 / 4) := by linarith
  have hmargin : 0 < ν₀ + 1 / 2 - (1 / 4) * ((4 * ν₀ - 1) + 1) := by linarith
  have harg : ((ν₀ + 1 / 2) - 1) / (1 / 4) = 4 * ν₀ - 2 := by ring
  have hQ : joukowskiRadius (((ν₀ + 1 / 2) - 1) / (1 / 4)) < 4 * ν₀ - 1 := by
    rw [harg]
    exact (arbitraryRate_radius_bounds hν₀).2
  have he : ∀ y ∈ focalSlit (ν₀ + 1 / 2) (1 / 4), ‖f (y : ℂ)‖ ≤ ε := by
    rw [arbitraryRate_slit]
    exact hε
  have h := norm_ofReal_left_le_of_differentiableOn hL hx hQ
    (closure_joukowskiLayer_subset_rightHalfPlane hL.le hmargin) hf hM he
  simpa only [harg, Complex.ofReal_one] using h

theorem normalizedExpectedGridCoarseMatrix_arbitraryRate_return
    (R : Rect) (μ : Measure (R.Face → ℝ)) [SFinite μ]
    (w : datumIndex → ℝ)
    (hmeas : ∀ i j, ∀ z ∈ rightHalfPlane,
      AEStronglyMeasurable (fun h => gridCoarseContinuation R h z i j) μ)
    (hdom : ∀ i j, CompactL1Dominated (fun z h => gridCoarseContinuation R h z i j)
      μ rightHalfPlane)
    (hFubini : ∀ i j z₁ z₂, Rectangle z₁ z₂ ⊆ rightHalfPlane →
      RectangleFubiniIntegrable (fun z h => gridCoarseContinuation R h z i j) μ z₁ z₂)
    (i j : datumIndex) {ν₀ ε M : ℝ} (hν₀ : 1 < ν₀)
    (hM : ∀ z ∈ joukowskiLayer (ν₀ + 1 / 2) (1 / 4) (4 * ν₀ - 1),
      ‖(normalizedExpectedGridCoarseMatrix R μ w z -
        (1 : Matrix datumIndex datumIndex ℂ)) i j‖ ≤ M)
    (hε : ∀ y ∈ Set.Icc ν₀ (ν₀ + 1), ∀ hy : 0 < y,
      ‖(((∫ h, w i * FiniteCell.coarseMatrix
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) y hy
        (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j * w j ∂μ : ℝ) : ℝ) : ℂ) -
        (1 : Matrix datumIndex datumIndex ℂ) i j‖ ≤ ε) :
    ‖(normalizedExpectedGridCoarseMatrix R μ w 1 -
      (1 : Matrix datumIndex datumIndex ℂ)) i j‖ ≤
      ε ^ (1 - Real.log (joukowskiRadius (4 * ν₀ - 2)) / Real.log (4 * ν₀ - 1)) *
      M ^ (Real.log (joukowskiRadius (4 * ν₀ - 2)) / Real.log (4 * ν₀ - 1)) := by
  have hdiffMatrix := normalizedExpectedGridCoarseMatrix_differentiableOn
    R μ w hmeas hdom hFubini
  have hentry : DifferentiableOn ℂ
      (fun z => normalizedExpectedGridCoarseMatrix R μ w z i j) rightHalfPlane := by
    exact (differentiableOn_pi (𝕜 := ℂ)
      (Φ := fun z => normalizedExpectedGridCoarseMatrix R μ w z i)).mp
      ((differentiableOn_pi (𝕜 := ℂ)
        (Φ := normalizedExpectedGridCoarseMatrix R μ w)).mp hdiffMatrix i) j
  have hdiff : DifferentiableOn ℂ (fun z =>
      (normalizedExpectedGridCoarseMatrix R μ w z -
        (1 : Matrix datumIndex datumIndex ℂ)) i j) rightHalfPlane := by
    simp only [Matrix.sub_apply]
    fun_prop (disch := assumption)
  apply arbitraryRate_return hν₀ hdiff hM
  intro y hy
  have hypos : 0 < y := by linarith [hy.1]
  rw [Matrix.sub_apply,
    normalizedExpectedGridCoarseMatrix_ofReal_eq_ofReal_integral_nativeCoarse
      R μ w y hypos i j]
  exact hε y hy hypos

end
end SquareIce.Analysis.NormalizedGridRateOneReturn
