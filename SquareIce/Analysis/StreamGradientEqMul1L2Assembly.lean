import SquareIce.InfiniteVolume.MassiveStreamGradientCoefficients

/-!
# Exact `L²` vector assembly for the massive stream-gradient identity

The paper's `eq:mul1` concerns the whole four-face vector. At `p = 2`, its
`PiLp` norm is the square root of the sum of the squared entry norms, not the
sum of the entry norms. This file isolates that assembly and the exact scalar
operator bounds still needed for a mass-uniform `L²` conclusion.

The final two theorems are conditional on the literal action-space row bounds
in their hypotheses. They do not assert those bounds, and hence do not by
themselves prove `eq:mul1`, even at `p = 2`. No raw counting-measure estimate
is treated as a phase-action estimate.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1L2

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveMultiplier

noncomputable section

/-- Exact finite-product `L²` assembly with entry-dependent constants. -/
theorem norm_piLp_two_le_sqrt_sum_sq {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)]
    (x : PiLp 2 β) (c : ι → ℝ) (r : ℝ)
    (hx : ∀ i, ‖x i‖ ≤ c i * r) (hr : 0 ≤ r) :
    ‖x‖ ≤ Real.sqrt (∑ i, c i ^ 2) * r := by
  rw [PiLp.norm_eq_of_L2]
  have hterm (i : ι) : ‖x i‖ ^ 2 ≤ (c i * r) ^ 2 := by
    have hi := hx i
    have hx0 : 0 ≤ ‖x i‖ := norm_nonneg _
    have hnonneg : 0 ≤ c i * r := (norm_nonneg _).trans hi
    nlinarith
  calc
    Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ Real.sqrt (∑ i, (c i * r) ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hterm i)
    _ = Real.sqrt (∑ i, c i ^ 2) * r := by
      simp_rw [mul_pow]
      rw [← Finset.sum_mul,
        Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg (c i)),
        Real.sqrt_sq hr]

/-- The same assembly in squared-norm form, useful in energy budgets. -/
theorem norm_piLp_two_sq_le_sum_sq {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)]
    (x : PiLp 2 β) (c : ι → ℝ) (r : ℝ)
    (hx : ∀ i, ‖x i‖ ≤ c i * r) :
    ‖x‖ ^ 2 ≤ (∑ i, c i ^ 2) * r ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hterm (i : ι) : ‖x i‖ ^ 2 ≤ (c i * r) ^ 2 := by
    have hi := hx i
    have hx0 : 0 ≤ ‖x i‖ := norm_nonneg _
    have hnonneg : 0 ≤ c i * r := (norm_nonneg _).trans hi
    nlinarith
  simpa only [mul_pow, Finset.sum_mul] using
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i)

/-- Conditional whole-vector `L²` budget for `D u₁`, in the literal `PiLp 2`
norm. -/
theorem norm_phaseFaceMapLp_streamCorrectorOne_two_le_budget
    (D : StationaryModel) (μ : ℝ) (c : Fin 4 → ℝ)
    (hentry : ∀ k (ψ : Lp ℂ 2 (law D)),
      ‖phaseComponentLp D 2 k (streamCorrectorOne D 2 μ ψ)‖ ≤ c k * ‖ψ‖)
    (ψ : Lp ℂ 2 (law D)) :
    ‖phaseFaceMapLp D 2 (streamCorrectorOne D 2 μ ψ)‖ ≤
      Real.sqrt (∑ k, c k ^ 2) * ‖ψ‖ :=
  norm_piLp_two_le_sqrt_sum_sq _ c ‖ψ‖ (fun k => hentry k ψ) (norm_nonneg _)

/-- The corresponding conditional whole-vector budget for `D u₂`. -/
theorem norm_phaseFaceMapLp_streamCorrectorTwo_two_le_budget
    (D : StationaryModel) (μ : ℝ) (c : Fin 4 → ℝ)
    (hentry : ∀ k (ψ : Lp ℂ 2 (law D)),
      ‖phaseComponentLp D 2 k (streamCorrectorTwo D 2 μ ψ)‖ ≤ c k * ‖ψ‖)
    (ψ : Lp ℂ 2 (law D)) :
    ‖phaseFaceMapLp D 2 (streamCorrectorTwo D 2 μ ψ)‖ ≤
      Real.sqrt (∑ k, c k ^ 2) * ‖ψ‖ :=
  norm_piLp_two_le_sqrt_sum_sq _ c ‖ψ‖ (fun k => hentry k ψ) (norm_nonneg _)

/-- Squared form of the first conditional whole-vector budget. -/
theorem norm_phaseFaceMapLp_streamCorrectorOne_two_sq_le_budget
    (D : StationaryModel) (μ : ℝ) (c : Fin 4 → ℝ)
    (hentry : ∀ k (ψ : Lp ℂ 2 (law D)),
      ‖phaseComponentLp D 2 k (streamCorrectorOne D 2 μ ψ)‖ ≤ c k * ‖ψ‖)
    (ψ : Lp ℂ 2 (law D)) :
    ‖phaseFaceMapLp D 2 (streamCorrectorOne D 2 μ ψ)‖ ^ 2 ≤
      (∑ k, c k ^ 2) * ‖ψ‖ ^ 2 :=
  norm_piLp_two_sq_le_sum_sq _ c ‖ψ‖ (fun k => hentry k ψ)

/-- Squared form of the second conditional whole-vector budget. -/
theorem norm_phaseFaceMapLp_streamCorrectorTwo_two_sq_le_budget
    (D : StationaryModel) (μ : ℝ) (c : Fin 4 → ℝ)
    (hentry : ∀ k (ψ : Lp ℂ 2 (law D)),
      ‖phaseComponentLp D 2 k (streamCorrectorTwo D 2 μ ψ)‖ ≤ c k * ‖ψ‖)
    (ψ : Lp ℂ 2 (law D)) :
    ‖phaseFaceMapLp D 2 (streamCorrectorTwo D 2 μ ψ)‖ ^ 2 ≤
      (∑ k, c k ^ 2) * ‖ψ‖ ^ 2 :=
  norm_piLp_two_sq_le_sum_sq _ c ‖ψ‖ (fun k => hentry k ψ)

/-- Raw-channel constants for B1A1, B2A1, B1A1, B2A1 in `D u₁`.
This is bookkeeping, not a proof of the corresponding action estimates. -/
def rawL2BudgetOne : Fin 4 → ℝ := ![1, 2, 1, 2]

/-- Raw-channel constants for B1A2, B2A2, B1A2, B2A2 in `D u₂`. -/
def rawL2BudgetTwo : Fin 4 → ℝ := ![2, 1, 2, 1]

/-- Gradient row constants are one face normalization times one raw constant. -/
def scaledRawL2Budget (c : Fin 4 → ℝ) : Fin 4 → ℝ := fun k =>
  SquareIce.Stream.faceScale * c k

lemma sum_sq_rawL2BudgetOne : ∑ k, rawL2BudgetOne k ^ 2 = 10 := by
  norm_num [rawL2BudgetOne, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

lemma sum_sq_rawL2BudgetTwo : ∑ k, rawL2BudgetTwo k ^ 2 = 10 := by
  norm_num [rawL2BudgetTwo, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

lemma sum_sq_scaledRawL2BudgetOne :
    ∑ k, scaledRawL2Budget rawL2BudgetOne k ^ 2 = 5 := by
  simp_rw [scaledRawL2Budget, mul_pow]
  rw [← Finset.mul_sum, sum_sq_rawL2BudgetOne]
  have hs := SquareIce.Stream.faceScale_sq
  nlinarith

lemma sum_sq_scaledRawL2BudgetTwo :
    ∑ k, scaledRawL2Budget rawL2BudgetTwo k ^ 2 = 5 := by
  simp_rw [scaledRawL2Budget, mul_pow]
  rw [← Finset.mul_sum, sum_sq_rawL2BudgetTwo]
  have hs := SquareIce.Stream.faceScale_sq
  nlinarith

/-- **Exact remaining scalar inputs for a `√5` `L²` bound on `D u₁`.** If the
four literal gradient convolution operators have respective mass-independent
constants `faceScale * ![1,2,1,2]`, then the actual four-face corrector vector
has norm at most `√5 * ‖ψ‖`. No row estimate is supplied by this theorem. -/
theorem norm_phaseFaceMapLp_streamCorrectorOne_two_le_sqrt_five_of_row_bounds
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (hrow : ∀ k, ‖convolutionOperator D 2 (streamGradientKernelOne μ k)‖ ≤
      scaledRawL2Budget rawL2BudgetOne k)
    (ψ : Lp ℂ 2 (law D)) :
    ‖phaseFaceMapLp D 2 (streamCorrectorOne D 2 μ ψ)‖ ≤
      Real.sqrt 5 * ‖ψ‖ := by
  have hentry : ∀ k (v : Lp ℂ 2 (law D)),
      ‖phaseComponentLp D 2 k (streamCorrectorOne D 2 μ v)‖ ≤
        scaledRawL2Budget rawL2BudgetOne k * ‖v‖ := by
    intro k v
    rw [← ContinuousLinearMap.comp_apply,
      phaseComponentLp_comp_streamCorrectorOne D 2 hμ]
    exact (convolutionOperator D 2 (streamGradientKernelOne μ k)).le_of_opNorm_le
      (hrow k) v
  rw [← sum_sq_scaledRawL2BudgetOne]
  exact norm_phaseFaceMapLp_streamCorrectorOne_two_le_budget D μ _ hentry ψ

/-- The corresponding exact `√5` reduction for `D u₂`, with row constants
`faceScale * ![2,1,2,1]`. -/
theorem norm_phaseFaceMapLp_streamCorrectorTwo_two_le_sqrt_five_of_row_bounds
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (hrow : ∀ k, ‖convolutionOperator D 2 (streamGradientKernelTwo μ k)‖ ≤
      scaledRawL2Budget rawL2BudgetTwo k)
    (ψ : Lp ℂ 2 (law D)) :
    ‖phaseFaceMapLp D 2 (streamCorrectorTwo D 2 μ ψ)‖ ≤
      Real.sqrt 5 * ‖ψ‖ := by
  have hentry : ∀ k (v : Lp ℂ 2 (law D)),
      ‖phaseComponentLp D 2 k (streamCorrectorTwo D 2 μ v)‖ ≤
        scaledRawL2Budget rawL2BudgetTwo k * ‖v‖ := by
    intro k v
    rw [← ContinuousLinearMap.comp_apply,
      phaseComponentLp_comp_streamCorrectorTwo D 2 hμ]
    exact (convolutionOperator D 2 (streamGradientKernelTwo μ k)).le_of_opNorm_le
      (hrow k) v
  rw [← sum_sq_scaledRawL2BudgetTwo]
  exact norm_phaseFaceMapLp_streamCorrectorTwo_two_le_budget D μ _ hentry ψ

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1L2
