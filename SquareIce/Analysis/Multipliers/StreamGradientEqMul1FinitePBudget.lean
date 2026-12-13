import SquareIce.InfiniteVolume.MassiveStreamGradientCoefficients

/-!
# Exact finite-exponent vector budget for `eq:mul1`

For a finite exponent `p`, the norm on `PiLp p` is the `ℓ^p` norm of the four
entry norms. Consequently, entrywise bounds with constants `c k` assemble with
constant `(∑ k, |c k| ^ p.toReal) ^ (1 / p.toReal)`. This file proves that
assembly for both genuine stream correctors and isolates the literal operator-
norm estimates on their eight convolution rows.

The matrix-budget theorems are conditional on those row bounds. They make no
assertion that the mass-dependent `64 / μ` raw estimates are uniform, and do
not claim `thm:main`, `qip`, or the full finite-`p` multiplier lemma. Unlike a
sum of entry norms, the assembly below is the actual `PiLp p` norm required by
`eq:mul1`.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1FiniteP

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent

noncomputable section

/-- The exact coefficient of a finite `PiLp` entrywise norm budget. -/
noncomputable def piLpCoefficientBudget (p : ℝ≥0∞) {ι : Type*} [Fintype ι]
    (c : ι → ℝ) : ℝ :=
  (∑ i, |c i| ^ p.toReal) ^ (1 / p.toReal)

lemma piLpCoefficientBudget_nonneg (p : ℝ≥0∞) {ι : Type*} [Fintype ι]
    (c : ι → ℝ) : 0 ≤ piLpCoefficientBudget p c := by
  unfold piLpCoefficientBudget
  positivity

/-- Entrywise estimates assemble in the genuine finite-`p` product norm.
The use of absolute values avoids any sign hypothesis on the coefficients. -/
theorem norm_piLp_le_piLpCoefficientBudget {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)]
    (hpTop : p ≠ ∞) (x : PiLp p β) (c : ι → ℝ) (r : ℝ)
    (hx : ∀ i, ‖x i‖ ≤ c i * r) (hr : 0 ≤ r) :
    ‖x‖ ≤ piLpCoefficientBudget p c * r := by
  have hpReal : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hpTop
  rw [PiLp.norm_eq_sum hpReal]
  have hterm (i : ι) : ‖x i‖ ^ p.toReal ≤ (|c i| * r) ^ p.toReal := by
    apply Real.rpow_le_rpow (norm_nonneg _) _ hpReal.le
    exact (hx i).trans (mul_le_mul_of_nonneg_right (le_abs_self (c i)) hr)
  have hsum : (∑ i, (|c i| * r) ^ p.toReal) =
      (∑ i, |c i| ^ p.toReal) * r ^ p.toReal := by
    simp_rw [Real.mul_rpow (abs_nonneg _) hr]
    rw [Finset.sum_mul]
  calc
    (∑ i, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) ≤
        (∑ i, (|c i| * r) ^ p.toReal) ^ (1 / p.toReal) := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      exact Finset.sum_le_sum fun i _ => hterm i
    _ = piLpCoefficientBudget p c * r := by
      rw [hsum, piLpCoefficientBudget, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hr]
      have hcancel : p.toReal * (1 / p.toReal) = 1 := by field_simp
      rw [hcancel, Real.rpow_one]

/-- Conditional finite-`p` entry budget for the first genuine corrector. -/
theorem norm_phaseFaceMapLp_streamCorrectorOne_le_budget
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpTop : p ≠ ∞)
    (μ : ℝ) (c : Fin 4 → ℝ) (ψ : Lp ℂ p (law D))
    (hentry : ∀ k, ‖phaseComponentLp D p k (streamCorrectorOne D p μ ψ)‖ ≤
      c k * ‖ψ‖) :
    ‖phaseFaceMapLp D p (streamCorrectorOne D p μ ψ)‖ ≤
      piLpCoefficientBudget p c * ‖ψ‖ :=
  norm_piLp_le_piLpCoefficientBudget hpTop _ c ‖ψ‖ hentry (norm_nonneg _)

/-- Conditional finite-`p` entry budget for the second genuine corrector. -/
theorem norm_phaseFaceMapLp_streamCorrectorTwo_le_budget
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpTop : p ≠ ∞)
    (μ : ℝ) (c : Fin 4 → ℝ) (ψ : Lp ℂ p (law D))
    (hentry : ∀ k, ‖phaseComponentLp D p k (streamCorrectorTwo D p μ ψ)‖ ≤
      c k * ‖ψ‖) :
    ‖phaseFaceMapLp D p (streamCorrectorTwo D p μ ψ)‖ ≤
      piLpCoefficientBudget p c * ‖ψ‖ :=
  norm_piLp_le_piLpCoefficientBudget hpTop _ c ‖ψ‖ hentry (norm_nonneg _)

/-- The multiplication matrix for `D u₁`: alternating B1A1 and B2A1 rows,
with `faceScale` multiplying each full raw strong-constant parameter.
At `p = 2`, parameters `1` and `2` recover the established budget. -/
noncomputable def correctorOneRowConstants (cB1A1 cB2A1 : ℝ) : Fin 4 → ℝ :=
  ![SquareIce.Stream.faceScale * cB1A1, SquareIce.Stream.faceScale * cB2A1,
    SquareIce.Stream.faceScale * cB1A1, SquareIce.Stream.faceScale * cB2A1]

/-- The multiplication matrix for `D u₂`: alternating B2A1 and B2A2 rows,
with `faceScale` multiplying each full raw strong-constant parameter.
At `p = 2`, parameters `2` and `1` recover the established budget. -/
noncomputable def correctorTwoRowConstants (cB2A1 cB2A2 : ℝ) : Fin 4 → ℝ :=
  ![SquareIce.Stream.faceScale * cB2A1, SquareIce.Stream.faceScale * cB2A2,
    SquareIce.Stream.faceScale * cB2A1, SquareIce.Stream.faceScale * cB2A2]

/-- Exact first-corrector reduction to its four literal convolution-row operator
norm bounds. The row constants may depend on `p` and `μ`; no uniformity is
silently introduced. -/
theorem norm_phaseFaceMapLp_streamCorrectorOne_of_row_bounds
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpTop : p ≠ ∞)
    {μ : ℝ} (hμ : 0 < μ) {cB1A1 cB2A1 : ℝ}
    (hrow : ∀ k, ‖convolutionOperator D p (streamGradientKernelOne μ k)‖ ≤
      correctorOneRowConstants cB1A1 cB2A1 k) (ψ : Lp ℂ p (law D)) :
    ‖phaseFaceMapLp D p (streamCorrectorOne D p μ ψ)‖ ≤
      piLpCoefficientBudget p (correctorOneRowConstants cB1A1 cB2A1) * ‖ψ‖ := by
  apply norm_phaseFaceMapLp_streamCorrectorOne_le_budget D p hpTop μ
  intro k
  rw [← ContinuousLinearMap.comp_apply,
    phaseComponentLp_comp_streamCorrectorOne D p hμ]
  exact (convolutionOperator D p (streamGradientKernelOne μ k)).le_of_opNorm_le
    (hrow k) ψ

/-- Exact second-corrector reduction to its four literal convolution-row
operator norm bounds, again with no hidden assertion of mass uniformity. -/
theorem norm_phaseFaceMapLp_streamCorrectorTwo_of_row_bounds
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpTop : p ≠ ∞)
    {μ : ℝ} (hμ : 0 < μ) {cB2A1 cB2A2 : ℝ}
    (hrow : ∀ k, ‖convolutionOperator D p (streamGradientKernelTwo μ k)‖ ≤
      correctorTwoRowConstants cB2A1 cB2A2 k) (ψ : Lp ℂ p (law D)) :
    ‖phaseFaceMapLp D p (streamCorrectorTwo D p μ ψ)‖ ≤
      piLpCoefficientBudget p (correctorTwoRowConstants cB2A1 cB2A2) * ‖ψ‖ := by
  apply norm_phaseFaceMapLp_streamCorrectorTwo_le_budget D p hpTop μ
  intro k
  rw [← ContinuousLinearMap.comp_apply,
    phaseComponentLp_comp_streamCorrectorTwo D p hμ]
  exact (convolutionOperator D p (streamGradientKernelTwo μ k)).le_of_opNorm_le
    (hrow k) ψ

/-- The complete first face corrector at any fixed exponent and mass. -/
noncomputable def streamFaceCorrectorOneLp (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (μ : ℝ) : Lp ℂ p (law D) →L[ℂ] PiLp p (fun _ : Fin 4 => Lp ℂ p (law D)) :=
  (phaseFaceMapLp D p).comp (streamCorrectorOne D p μ)

/-- The complete second face corrector at any fixed exponent and mass. -/
noncomputable def streamFaceCorrectorTwoLp (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (μ : ℝ) : Lp ℂ p (law D) →L[ℂ] PiLp p (fun _ : Fin 4 => Lp ℂ p (law D)) :=
  (phaseFaceMapLp D p).comp (streamCorrectorTwo D p μ)

@[simp] lemma streamFaceCorrectorOneLp_apply (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (μ : ℝ) (ψ : Lp ℂ p (law D)) :
    streamFaceCorrectorOneLp D p μ ψ = phaseFaceMapLp D (p := p)
      (streamCorrectorOne D p μ ψ) := rfl

@[simp] lemma streamFaceCorrectorTwoLp_apply (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (μ : ℝ) (ψ : Lp ℂ p (law D)) :
    streamFaceCorrectorTwoLp D p μ ψ = phaseFaceMapLp D (p := p)
      (streamCorrectorTwo D p μ ψ) := rfl

/-- Operator-norm form of the first exact finite-`p` matrix reduction. -/
theorem norm_streamFaceCorrectorOneLp_of_row_bounds
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpTop : p ≠ ∞)
    {μ : ℝ} (hμ : 0 < μ) {cB1A1 cB2A1 : ℝ}
    (hrow : ∀ k, ‖convolutionOperator D p (streamGradientKernelOne μ k)‖ ≤
      correctorOneRowConstants cB1A1 cB2A1 k) :
    ‖streamFaceCorrectorOneLp D p μ‖ ≤
      piLpCoefficientBudget p (correctorOneRowConstants cB1A1 cB2A1) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (piLpCoefficientBudget_nonneg _ _)
  intro ψ
  simpa only [streamFaceCorrectorOneLp_apply] using
    norm_phaseFaceMapLp_streamCorrectorOne_of_row_bounds D p hpTop hμ hrow ψ

/-- Operator-norm form of the second exact finite-`p` matrix reduction. -/
theorem norm_streamFaceCorrectorTwoLp_of_row_bounds
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpTop : p ≠ ∞)
    {μ : ℝ} (hμ : 0 < μ) {cB2A1 cB2A2 : ℝ}
    (hrow : ∀ k, ‖convolutionOperator D p (streamGradientKernelTwo μ k)‖ ≤
      correctorTwoRowConstants cB2A1 cB2A2 k) :
    ‖streamFaceCorrectorTwoLp D p μ‖ ≤
      piLpCoefficientBudget p (correctorTwoRowConstants cB2A1 cB2A2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (piLpCoefficientBudget_nonneg _ _)
  intro ψ
  simpa only [streamFaceCorrectorTwoLp_apply] using
    norm_phaseFaceMapLp_streamCorrectorTwo_of_row_bounds D p hpTop hμ hrow ψ

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1FiniteP
