import SquareIce.Analysis.CellMeanZeroPoincare
import SquareIce.Analysis.CellJoinedQjoin

/-!
# Local cell energy and potential bounds

The constant competitor is estimated using the normalized face square
sum of the height, not its maximum. This distinction is required by
eq:local.cell.moments in the manuscript. The potential estimate uses
Dirichlet Poincare for u and mean-zero Poincare for the residual psi.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators InnerProductSpace
open SquareIce FiniteCell FiniteCell.Grid
open SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

/-- The normalized second moment of the stream field on its unit faces. -/
def cellFaceMeanSq (U : Rect) (g : Face U → ℝ) : ℝ :=
  (area U)⁻¹ * ∑ z : Face U, g z ^ 2

lemma cellFaceMeanSq_nonneg (U : Rect) (g : Face U → ℝ) :
    0 ≤ cellFaceMeanSq U g :=
  mul_nonneg (inv_nonneg.mpr (area_pos U).le)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Pairing with a constant vector uses only the mean square of the
stream, rather than the supremum norm. -/
theorem streamOperator_constant_pairing_sq_le (U : Rect)
    (g : Face U → ℝ) (p : Fin 2 → ℝ) (B : EdgeField U) :
    (inner ℝ B (streamOperator U g (constantField U p))) ^ 2 ≤
      4 * cellFaceMeanSq U g * ‖constantField U p‖ ^ 2 * ‖B‖ ^ 2 := by
  let D : Face U → ℝ := fun z => faceA U B z * p 1 - faceB U B z * p 0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Face U)) g D
  have hdet (z : Face U) :
      D z ^ 2 ≤ (p 0 ^ 2 + p 1 ^ 2) *
        (faceA U B z ^ 2 + faceB U B z ^ 2) := by
    dsimp [D]
    nlinarith only [sq_nonneg (faceA U B z * p 0 + faceB U B z * p 1)]
  have hp : 0 ≤ p 0 ^ 2 + p 1 ^ 2 := by positivity
  have hs : (∑ z : Face U, D z ^ 2) ≤
      (p 0 ^ 2 + p 1 ^ 2) * unnormalizedEnergy U B := by
    calc
      _ ≤ ∑ z : Face U, (p 0 ^ 2 + p 1 ^ 2) *
          (faceA U B z ^ 2 + faceB U B z ^ 2) :=
        Finset.sum_le_sum fun z _ => hdet z
      _ = (p 0 ^ 2 + p 1 ^ 2) *
          ((∑ z : Face U, faceA U B z ^ 2) +
            ∑ z : Face U, faceB U B z ^ 2) := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := by
        rw [unnormalizedEnergy_eq]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (sum_faceA_sq_le U B) (sum_faceB_sq_le U B)) hp
  have hprod :
      (∑ z : Face U, g z * D z) ^ 2 ≤
      (∑ z : Face U, g z ^ 2) *
        ((p 0 ^ 2 + p 1 ^ 2) * unnormalizedEnergy U B) :=
    hcs.trans (mul_le_mul_of_nonneg_left hs
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [streamOperator_inner]
  unfold streamForm
  simp only [faceA_constant, faceB_constant]
  change (-(2 / area U) * ∑ z : Face U, g z * D z) ^ 2 ≤ _
  rw [mul_pow]
  calc
    _ ≤ (-(2 / area U)) ^ 2 *
        ((∑ z : Face U, g z ^ 2) *
          ((p 0 ^ 2 + p 1 ^ 2) * unnormalizedEnergy U B)) :=
      mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
    _ = _ := by
      rw [constantField_norm_sq, norm_sq_eq_unnormalizedEnergy U B]
      unfold cellFaceMeanSq
      field_simp [area_ne_zero U] <;> ring

/-- Exact L2 estimate for the stream applied to a constant datum. -/
theorem streamOperator_constant_norm_sq_le_meanSq (U : Rect)
    (g : Face U → ℝ) (p : Fin 2 → ℝ) :
    ‖streamOperator U g (constantField U p)‖ ^ 2 ≤
      4 * cellFaceMeanSq U g * ‖constantField U p‖ ^ 2 := by
  let W := streamOperator U g (constantField U p)
  change ‖W‖ ^ 2 ≤ _
  by_cases hW : W = 0
  · rw [hW, norm_zero]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (cellFaceMeanSq_nonneg U g))
        (sq_nonneg ‖constantField U p‖))
  have hpos : 0 < ‖W‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hW)
  have h := streamOperator_constant_pairing_sq_le U g p W
  change (inner ℝ W W) ^ 2 ≤ _ at h
  rw [real_inner_self_eq_norm_sq] at h
  apply le_of_mul_le_mul_right _ hpos
  nlinarith only [h]

/-- Constant-competitor bound for the full minimizing energy at symmetric
coefficient one, with no maximum-height factor. Both F and R are controlled
on the same actual cell. -/
theorem localMinimizer_energy_le_faceMeanSq (U : Rect)
    (g : Face U → ℝ) (P : Datum2) :
    ‖WithLp.fst (localPrimalMinimizer U 1 one_pos g P)‖ ^ 2 +
      ‖FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P)‖ ^ 2 ≤
      (1 + 8 * cellFaceMeanSq U g) * ‖WithLp.fst P‖ ^ 2 +
        2 * ‖WithLp.snd P‖ ^ 2 := by
  let p := datumConstant U (WithLp.fst P)
  let q := datumConstant U (WithLp.snd P)
  let K := streamOperator U g
  have h := primalMinimizer_energy_le 1 one_pos K
    (datumConstant U) (potZero U) (solZero U) P 0
    (pairSubspace (potZero U) (solZero U)).zero_mem
  simp only [add_zero] at h
  change streamEnergy 1 K (localPrimalMinimizer U 1 one_pos g P) ≤ _ at h
  rw [FiniteCell.Response.streamEnergy_eq_residual_sum 1 one_pos] at h
  simp only [one_mul] at h
  have htrial : streamEnergy 1 K (constantMap (datumConstant U) P) =
      ‖p‖ ^ 2 + ‖q - K p‖ ^ 2 := by
    unfold streamEnergy
    simp only [constantMap_fst, constantMap_snd, one_mul, inv_one, p, q]
  rw [htrial] at h
  have hK : ‖K p‖ ^ 2 ≤ 4 * cellFaceMeanSq U g * ‖p‖ ^ 2 :=
    streamOperator_constant_norm_sq_le_meanSq U g (WithLp.fst P).ofLp
  have hsrc : ‖q - K p‖ ^ 2 ≤ 2 * (‖q‖ ^ 2 + ‖K p‖ ^ 2) := by
    have hsub := (sq_le_sq₀ (norm_nonneg (q - K p))
      (add_nonneg (norm_nonneg q) (norm_nonneg (K p)))).mpr (norm_sub_le q (K p))
    nlinarith only [hsub, sq_nonneg (‖q‖ - ‖K p‖)]
  have hp : ‖p‖ ^ 2 = ‖WithLp.fst P‖ ^ 2 :=
    FiniteCell.Response.Grid.datumConstant_norm_sq U _
  have hq : ‖q‖ ^ 2 = ‖WithLp.snd P‖ ^ 2 :=
    FiniteCell.Response.Grid.datumConstant_norm_sq U _
  dsimp only [K] at h hK hsrc
  rw [hp] at h
  rw [hp] at hK
  rw [hq] at hsrc
  linarith only [h,hK,hsrc]

/-- The datum is orthogonal to the zero-boundary part of the actual
minimizing primal field. Both the datum comparison and the bound on the
potential gradient follow from this exact identity. -/
theorem localMinimizer_primal_norm_sq_split (U : Rect)
    (g : Face U → ℝ) (P : Datum2) :
    ‖WithLp.fst (localPrimalMinimizer U 1 one_pos g P)‖ ^ 2 =
      ‖datumConstant U (WithLp.fst P)‖ ^ 2 +
      ‖gradient U (localPotential U 1 one_pos g P).1‖ ^ 2 := by
  rw [gradient_localPotential U 1 one_pos g P]
  rw [norm_add_sq_real]
  have h : inner ℝ (datumConstant U (WithLp.fst P))
      (dirichletGradient U (localPotential U 1 one_pos g P)) = 0 := by
    rw [datum_constant_inner, datum_mean_potZero U _ ⟨_, rfl⟩, inner_zero_right]
  have h' : inner ℝ (dirichletGradient U (localPotential U 1 one_pos g P))
      (datumConstant U (WithLp.fst P)) = 0 := by
    rw [real_inner_comm, h]
  simp only [h, h']
  change _ = ‖datumConstant U (WithLp.fst P)‖ ^ 2 +
      ‖dirichletGradient U (localPotential U 1 one_pos g P)‖ ^ 2
  ring

theorem localMinimizer_datum_norm_le_primal (U : Rect)
    (g : Face U → ℝ) (P : Datum2) :
    ‖datumConstant U (WithLp.fst P)‖ ≤
      ‖WithLp.fst (localPrimalMinimizer U 1 one_pos g P)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [localMinimizer_primal_norm_sq_split]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Combined potential second moment, using the same residual
representative and the exact zero-boundary and mean-zero estimates. -/
theorem localPotential_residual_vertexInner_le (U : Rect) (hU : U.m = U.n)
    (g : Face U → ℝ) (P : Datum2) (ψ : Vertex U → ℝ)
    (hm : vertexMean U ψ = 0)
    (hψ : gradient U ψ = FiniteCell.residual 1 (streamOperator U g)
      (localPrimalMinimizer U 1 one_pos g P)) :
    vertexInner U (localPotential U 1 one_pos g P).1
        (localPotential U 1 one_pos g P).1 + vertexInner U ψ ψ ≤
      (U.m : ℝ) ^ 2 *
        (‖WithLp.fst (localPrimalMinimizer U 1 one_pos g P)‖ ^ 2 +
          ‖FiniteCell.residual 1 (streamOperator U g)
            (localPrimalMinimizer U 1 one_pos g P)‖ ^ 2) := by
  have hu := FiniteCell.Response.Grid.dirichlet_poincare_horizontal U
    (localPotential U 1 one_pos g P)
  have hv := vertexInner_meanZero_le_squareEnergy U hU ψ hm
  rw [hψ] at hv
  have hgrad :
      ‖gradient U (localPotential U 1 one_pos g P).1‖ ^ 2 ≤
        ‖WithLp.fst (localPrimalMinimizer U 1 one_pos g P)‖ ^ 2 := by
    rw [localMinimizer_primal_norm_sq_split]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hu' := hu.trans (mul_le_mul_of_nonneg_left hgrad (sq_nonneg (U.m : ℝ)))
  calc
    _ ≤ _ := add_le_add hu' hv
    _ = _ := by ring

end

end SquareIce.CellGrid.Rect
