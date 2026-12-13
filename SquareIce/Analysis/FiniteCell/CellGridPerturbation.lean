import SquareIce.Analysis.FiniteCell.CellGrid
import SquareIce.Analysis.FiniteCell.CellPerturbation

/- The exact finite-rectangle inputs to the projected cell perturbation. -/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators Matrix

noncomputable section

variable (U : Rect)

/-- The paper's constant two-vector embedded in the weighted edge space. -/
def dataEmbedding : FiniteCell.Perturbation.Plane →ₗ[ℝ] EdgeField U where
  toFun p := constantField U ![p.1, p.2]
  map_add' p q := by
    funext e
    cases e <;> rfl
  map_smul' c p := by
    funext e
    cases e <;> rfl

@[simp] lemma dataEmbedding_apply (p : FiniteCell.Perturbation.Plane) :
    dataEmbedding U p = constantField U ![p.1, p.2] := rfl

/-- Additivity of the actual Riesz-represented stream operator in its height. -/
lemma streamOperator_add (g ψ : Face U → ℝ) :
    streamOperator U (fun x => g x + ψ x) =
      streamOperator U g + streamOperator U ψ := by
  apply LinearMap.ext
  intro F
  apply ext_inner_left ℝ
  intro H
  rw [LinearMap.add_apply, inner_add_right, streamOperator_inner,
    streamOperator_inner, streamOperator_inner]
  simp only [streamForm, add_mul, Finset.sum_add_distrib]
  ring

/-- Compatibility with the `Plane = ℝ × ℝ` shear data of `CellPerturbation`. -/
lemma streamOperator_const_dataEmbedding (c : ℝ) (p : FiniteCell.Perturbation.Plane) :
    streamOperator U (fun _ => c) (dataEmbedding U p) =
      dataEmbedding U (FiniteCell.Perturbation.constantData c p) := by
  rw [dataEmbedding_apply]
  have hp : dataEmbedding U (FiniteCell.Perturbation.constantData c p) =
      constantField U (gaugeMap c ![p.1, p.2]) := by
    rw [dataEmbedding_apply]
    funext e
    cases e <;> simp [gaugeMap, FiniteCell.Perturbation.constantData]
  rw [hp]
  exact streamOperator_const_constant U c ![p.1, p.2]

/-- Full `celosc2` on a genuine finite rectangle, with the grid operator norm
 instantiated as `η = 2δ`. -/
theorem celosc2_grid {ν : ℝ} (hν : 0 < ν)
    (g ψ : Face U → ℝ) (c δ : ℝ)
    (hδ : ∀ x, |ψ x - c| ≤ δ) (X : FiniteCell.Perturbation.Datum) :
    (1 + (2 * δ) / ν)⁻¹ ^ 2 *
        FiniteCell.Perturbation.cellForm ν (streamOperator U g) (dataEmbedding U)
          (potZero U) (pot U) (FiniteCell.Perturbation.shear c X) ≤
        FiniteCell.Perturbation.cellForm ν (streamOperator U (fun x => g x + ψ x))
          (dataEmbedding U) (potZero U) (pot U) X ∧
      FiniteCell.Perturbation.cellForm ν (streamOperator U (fun x => g x + ψ x))
          (dataEmbedding U) (potZero U) (pot U) X ≤
        (1 + (2 * δ) / ν) ^ 2 *
        FiniteCell.Perturbation.cellForm ν (streamOperator U g) (dataEmbedding U)
          (potZero U) (pot U) (FiniteCell.Perturbation.shear c X) := by
  let K : EdgeField U →ₗ[ℝ] EdgeField U := streamOperator U g
  let C : EdgeField U →ₗ[ℝ] EdgeField U := streamOperator U (fun _ => c)
  let D : EdgeField U →ₗ[ℝ] EdgeField U := streamOperator U (fun x => ψ x - c)
  have hδ0 : 0 ≤ δ := delta_nonneg_of_bound U hδ
  have hC : (potZero U).map C ≤ (pot U)ᗮ := by
    exact streamOperator_const_map_potZero U c
  have hconst : ∀ p, C (dataEmbedding U p) =
      dataEmbedding U (FiniteCell.Perturbation.constantData c p) := by
    exact streamOperator_const_dataEmbedding U c
  have hD : ∀ x : EdgeField U, ‖D x‖ ≤ (2 * δ) * ‖x‖ := by
    intro x
    exact streamOperator_norm_apply_le U (fun x => ψ x - c) x hδ
  have hosc := FiniteCell.Perturbation.celosc2 hν (mul_nonneg (by norm_num) hδ0)
    K C D c (dataEmbedding U) (potZero U) (pot U) hC hconst hD X
  have htotal : (K + C) + D = streamOperator U (fun x => g x + ψ x) := by
    dsimp [K, C, D]
    rw [← streamOperator_add, ← streamOperator_add]
    congr 1
    funext x
    ring
  simpa only [htotal] using hosc

end

end SquareIce.CellGrid.Rect
