import SquareIce.Analysis.ConstantStreamFiniteTrial

/-!
# Exact primal and dual defects for the finite-cell problem

The existing `celmin` and `celj` statements identify the optimum values.  This
module records the stronger completing-the-square identities: the excess of
any admissible primal energy is the residual-transform energy of its distance
to the true minimizer, and the shortfall of any adjoint-harmonic dual
competitor is exactly `(ν / 2)` times its squared distance to `R - F`.
No new cell problem or response hypothesis is introduced.
-/

namespace SquareIce.FiniteCell.VariationalGap

open scoped BigOperators InnerProductSpace
open SquareIce SquareIce.FiniteCell
open SquareIce.FiniteCell.CellIsotropy SquareIce.FiniteCell.Perturbation

noncomputable section

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

/-- Every affine competitor differs from the projected minimizer by a member
of the zero-datum variation space. -/
lemma competitor_sub_primalMinimizer_mem
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D)
    (Y : PairSpace E) (v : PairSpace E)
    (hY : Y = constantMap c Q + v) (hv : v ∈ pairSubspace U S) :
    Y - primalMinimizer ν hν K c U S Q ∈ pairSubspace U S := by
  let X := primalMinimizer ν hν K c U S Q
  have hd : constantMap c Q - X ∈ pairSubspace U S :=
    constant_sub_primalMinimizer_mem ν hν K c U S Q
  have heq : Y - X = v + (constantMap c Q - X) := by
    rw [hY]
    abel
  rw [heq]
  exact (pairSubspace U S).add_mem hv hd

/-- **Exact primal energy gap.**  Orthogonality in the residual-transformed
space, not positivity, is the reason that the coarse quadratic is the minimum. -/
theorem streamEnergy_competitor_eq_coarse_add_gap
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D)
    (Y : PairSpace E) (v : PairSpace E)
    (hY : Y = constantMap c Q + v) (hv : v ∈ pairSubspace U S) :
    streamEnergy ν K Y =
      inner ℝ Q (coarseOperator ν hν K c U S Q) +
        ‖residualTransform ν hν K
          (Y - primalMinimizer ν hν K c U S Q)‖ ^ 2 := by
  let X := primalMinimizer ν hν K c U S Q
  have hd : Y - X ∈ pairSubspace U S :=
    competitor_sub_primalMinimizer_mem ν hν K c U S Q Y v hY hv
  have he := primalMinimizer_euler ν hν K c U S Q (Y - X) hd
  have hdecomp : residualTransform ν hν K Y =
      residualTransform ν hν K X + residualTransform ν hν K (Y - X) := by
    rw [← map_add]
    congr 1
    abel
  calc
    streamEnergy ν K Y = ‖residualTransform ν hν K Y‖ ^ 2 :=
      (norm_residualTransform_sq ν hν K Y).symm
    _ = ‖residualTransform ν hν K X + residualTransform ν hν K (Y - X)‖ ^ 2 := by
      rw [hdecomp]
    _ = ‖residualTransform ν hν K X‖ ^ 2 +
        ‖residualTransform ν hν K (Y - X)‖ ^ 2 := by
      rw [norm_add_sq_real, he]
      ring
    _ = _ := by rw [norm_residualTransform_sq, coarseOperator_energy]

/-- The same gap in the unscaled physical residual normalization. -/
theorem streamEnergy_competitor_eq_coarse_add_streamEnergy_sub
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D)
    (Y : PairSpace E) (v : PairSpace E)
    (hY : Y = constantMap c Q + v) (hv : v ∈ pairSubspace U S) :
    streamEnergy ν K Y =
      inner ℝ Q (coarseOperator ν hν K c U S Q) +
        streamEnergy ν K (Y - primalMinimizer ν hν K c U S Q) := by
  rw [streamEnergy_competitor_eq_coarse_add_gap ν hν K c U S Q Y v hY hv,
    norm_residualTransform_sq]

/-- A least-energy affine competitor is the actual projected minimizer. -/
theorem eq_primalMinimizer_of_streamEnergy_eq_coarse
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D)
    (Y : PairSpace E) (v : PairSpace E)
    (hY : Y = constantMap c Q + v) (hv : v ∈ pairSubspace U S)
    (he : streamEnergy ν K Y =
      inner ℝ Q (coarseOperator ν hν K c U S Q)) :
    Y = primalMinimizer ν hν K c U S Q := by
  let X := primalMinimizer ν hν K c U S Q
  have hgap := streamEnergy_competitor_eq_coarse_add_gap
    ν hν K c U S Q Y v hY hv
  rw [he] at hgap
  have hz : ‖residualTransform ν hν K (Y - X)‖ ^ 2 = 0 := by linarith
  have htz : residualTransform ν hν K (Y - X) = 0 := by
    apply norm_eq_zero.mp
    exact sq_eq_zero_iff.mp hz
  apply sub_eq_zero.mp
  apply (residualTransform ν hν K).injective
  simpa using htz

/-- **Exact dual objective defect.**  This is the pointwise identity behind
`celj`, with the coarse residual value evaluated using `celj_peak_value`. -/
theorem dualRuntimeObjective_eq_celj_sub_gap
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (Pot U : Submodule ℝ E) (hUP : U ≤ Pot)
    (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x))
    (hmc : ∀ d, m (c d) = d) (hcPot : ∀ d, c d ∈ Pot)
    (hcSol : ∀ d, c d ∈ Uᗮ) (Q : PairSpace D)
    (w : E) (hw : w ∈ adjointHarmonic ν K Pot U) :
    dualRuntimeObjective ν K m Q w =
      ((inner ℝ Q (coarseOperator ν hν K c U Potᗮ Q)) / 2 -
        inner ℝ (WithLp.fst Q) (WithLp.snd Q)) -
      (ν / 2) * ‖w -
        (residual ν K (primalMinimizer ν hν K c U Potᗮ Q) -
          WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q))‖ ^ 2 := by
  rw [dualRuntimeObjective_eq ν hν K c m Pot U hUP hcm Q w hw]
  rw [← celj_peak_value ν hν K hK c m Pot U hUP hcm hmc hcPot hcSol Q]
  let v : E := residual ν K (primalMinimizer ν hν K c U Potᗮ Q) -
    WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q)
  change -(ν / 2) * ‖w‖ ^ 2 + ν * inner ℝ v w =
    (ν / 2) * ‖v‖ ^ 2 - (ν / 2) * ‖w - v‖ ^ 2
  have hsq : ‖w - v‖ ^ 2 = ‖w‖ ^ 2 - 2 * inner ℝ v w + ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm w v]
  rw [hsq]
  ring

/-- Equality in `celj` forces the dual competitor to be the corrector
gradient `R - F`. -/
theorem eq_correctorGradient_of_dualRuntimeObjective_eq_celj
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (hK : SkewAdjoint K) (c : D →ₗ[ℝ] E) (m : E →ₗ[ℝ] D)
    (Pot U : Submodule ℝ E) (hUP : U ≤ Pot)
    (hcm : ∀ d x, inner ℝ (c d) x = inner ℝ d (m x))
    (hmc : ∀ d, m (c d) = d) (hcPot : ∀ d, c d ∈ Pot)
    (hcSol : ∀ d, c d ∈ Uᗮ) (Q : PairSpace D)
    (w : E) (hw : w ∈ adjointHarmonic ν K Pot U)
    (he : dualRuntimeObjective ν K m Q w =
      (inner ℝ Q (coarseOperator ν hν K c U Potᗮ Q)) / 2 -
        inner ℝ (WithLp.fst Q) (WithLp.snd Q)) :
    w = residual ν K (primalMinimizer ν hν K c U Potᗮ Q) -
      WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q) := by
  let v := residual ν K (primalMinimizer ν hν K c U Potᗮ Q) -
    WithLp.fst (primalMinimizer ν hν K c U Potᗮ Q)
  have hgap := dualRuntimeObjective_eq_celj_sub_gap
    ν hν K hK c m Pot U hUP hcm hmc hcPot hcSol Q w hw
  rw [he] at hgap
  have hz : ‖w - v‖ ^ 2 = 0 := by
    have hν2 : 0 < ν / 2 := by positivity
    nlinarith [sq_nonneg ‖w - v‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

end

end SquareIce.FiniteCell.VariationalGap


namespace SquareIce.FiniteCell.CellIsotropy

open scoped BigOperators InnerProductSpace
open SquareIce SquareIce.CellGrid SquareIce.FiniteCell
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.FiniteCell.VariationalGap SquareIce.FiniteCell.Perturbation

noncomputable section

/-- Actual rectangular-grid `cellInf`: the excess over the infimum is exactly
the energy of the difference from the minimizing field. -/
theorem cellEnergy_eq_cellInf_add_gap
    (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (K : Rect.EdgeField U →ₗ[ℝ] Rect.EdgeField U) (X : Datum)
    (u j : Rect.EdgeField U) (hu : u ∈ Rect.potZero U) (hj : j ∈ Rect.solZero U) :
    FiniteCell.streamEnergy ν K
        (FiniteCell.pair (Rect.dataEmbedding U X.1 + u)
          (Rect.dataEmbedding U X.2 + j)) =
      cellInf ν K (Rect.dataEmbedding U X.1) (Rect.dataEmbedding U X.2)
        (Rect.potZero U) (Rect.pot U) +
      FiniteCell.streamEnergy ν K
        (FiniteCell.pair (Rect.dataEmbedding U X.1 + u)
            (Rect.dataEmbedding U X.2 + j) -
          primalMinimizer ν hν K (datumConstant U)
            (Rect.potZero U) (Rect.solZero U) (pairOf X)) := by
  let Y := FiniteCell.pair (Rect.dataEmbedding U X.1 + u)
    (Rect.dataEmbedding U X.2 + j)
  let v := FiniteCell.pair u j
  have hv : v ∈ pairSubspace (Rect.potZero U) (Rect.solZero U) := by
    exact ⟨hu, hj⟩
  have hY : Y = constantMap (datumConstant U) (pairOf X) + v := by
    apply pair_ext <;> rfl
  rw [cellInf_eq_coarseQuadratic U ν hν K X]
  exact streamEnergy_competitor_eq_coarse_add_streamEnergy_sub
    ν hν K (datumConstant U) (Rect.potZero U) (Rect.solZero U)
    (pairOf X) Y v hY hv

/-- Literal `cellInf/celj` dual-defect formula on the rectangular grid. -/
theorem cellDualObjective_eq_cellInf_sub_gap
    (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (K : Rect.EdgeField U →ₗ[ℝ] Rect.EdgeField U) (hK : SkewAdjoint K)
    (X : Datum) (w : Rect.EdgeField U)
    (hw : w ∈ adjointHarmonic ν K (Rect.pot U) (Rect.potZero U)) :
    dualRuntimeObjective ν K (datumMean U) (pairOf X) w =
      (cellInf ν K (Rect.dataEmbedding U X.1) (Rect.dataEmbedding U X.2)
          (Rect.potZero U) (Rect.pot U)) / 2 -
        inner ℝ (WithLp.fst (pairOf X)) (WithLp.snd (pairOf X)) -
      (ν / 2) * ‖w -
        (residual ν K (primalMinimizer ν hν K (datumConstant U)
            (Rect.potZero U) (Rect.solZero U) (pairOf X)) -
          WithLp.fst (primalMinimizer ν hν K (datumConstant U)
            (Rect.potZero U) (Rect.solZero U) (pairOf X)))‖ ^ 2 := by
  rw [dualRuntimeObjective_eq_celj_sub_gap ν hν K hK
    (datumConstant U) (datumMean U) (Rect.pot U) (Rect.potZero U)
    (Rect.potZero_le_pot U) (datum_constant_inner U) (datum_mean_constant U)
    (datum_constant_pot U) (datum_constant_sol U) (pairOf X) w hw]
  rw [cellInf_eq_coarseQuadratic U ν hν K X]
  rfl

end

end SquareIce.FiniteCell.CellIsotropy

#print axioms SquareIce.FiniteCell.VariationalGap.streamEnergy_competitor_eq_coarse_add_gap
#print axioms SquareIce.FiniteCell.VariationalGap.streamEnergy_competitor_eq_coarse_add_streamEnergy_sub
#print axioms SquareIce.FiniteCell.VariationalGap.eq_primalMinimizer_of_streamEnergy_eq_coarse
#print axioms SquareIce.FiniteCell.VariationalGap.dualRuntimeObjective_eq_celj_sub_gap
#print axioms SquareIce.FiniteCell.VariationalGap.eq_correctorGradient_of_dualRuntimeObjective_eq_celj
#print axioms SquareIce.FiniteCell.CellIsotropy.cellEnergy_eq_cellInf_add_gap
#print axioms SquareIce.FiniteCell.CellIsotropy.cellDualObjective_eq_cellInf_sub_gap
