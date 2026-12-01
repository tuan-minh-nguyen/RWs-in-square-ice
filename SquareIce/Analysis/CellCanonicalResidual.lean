import SquareIce.Analysis.CellJoinedPhysicalSource
import SquareIce.Analysis.CellLocalEnergyMoments
import SquareIce.Analysis.CellLocalCurrent

/-!
# One centred residual potential for the local density and maximum equations

Uniqueness is obtained from the weighted mean-zero Poincare inequality.
Consequently the choices in the current and maximum arguments agree.
All subsequent local observables are functions of the same face data.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators InnerProductSpace
open SquareIce FiniteCell FiniteCell.Grid
open SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

/-- The zero-mean representative of the actual residual gradient. -/
def canonicalCellResidual (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    Vertex U → ℝ :=
  Classical.choose (qjoin_at_one_centered_forall_tests U g P)

theorem canonicalCellResidual_mean (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    vertexMean U (canonicalCellResidual U g P) = 0 :=
  (Classical.choose_spec (qjoin_at_one_centered_forall_tests U g P)).1

theorem canonicalCellResidual_gradient (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    gradient U (canonicalCellResidual U g P) =
      FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P) :=
  (Classical.choose_spec (qjoin_at_one_centered_forall_tests U g P)).2.1

private theorem vertexInner_sub_self (U : Rect) (v w : Vertex U → ℝ)
    (h : vertexInner U (v-w) (v-w) ≤ 0) : v = w := by
  classical
  have hp (x : Vertex U) : 0 ≤ vertexWeight U x * (v x-w x)^2 :=
    mul_nonneg (vertexWeight_pos U x).le (sq_nonneg _)
  have he : vertexInner U (v-w) (v-w) =
      (area U)⁻¹ * ∑ x : Vertex U, vertexWeight U x * (v x-w x)^2 := by
    unfold vertexInner
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    simp only [Pi.sub_apply]
    ring
  rw [he] at h
  have hsum : (∑ x : Vertex U, vertexWeight U x * (v x-w x)^2) ≤ 0 := by
    exact nonpos_of_mul_nonpos_left (by simpa only [mul_comm] using h) (inv_pos.mpr (area_pos U))
  funext x
  have hx : vertexWeight U x * (v x-w x)^2 ≤ 0 :=
    (Finset.single_le_sum (fun y _ => hp y) (Finset.mem_univ x)).trans hsum
  have hsq : (v x-w x)^2 ≤ 0 :=
    nonpos_of_mul_nonpos_left (by simpa only [mul_comm] using hx) (vertexWeight_pos U x)
  have hz : (v x-w x)^2 = 0 := le_antisymm hsq (sq_nonneg _)
  rw [pow_two] at hz
  rcases mul_eq_zero.mp hz with h | h <;> exact sub_eq_zero.mp h

/-- Any centred representative of the same gradient is the canonical one. -/
theorem centeredResidual_unique_square (U : Rect) (hU : U.m = U.n)
    (v w : Vertex U → ℝ) (hv : vertexMean U v = 0)
    (hw : vertexMean U w = 0) (hg : gradient U v = gradient U w) :
    v = w := by
  have hm : vertexMean U (v-w) = 0 := by
    unfold vertexMean vertexInner at *
    simp only [Pi.sub_apply, mul_one, mul_sub, Finset.sum_sub_distrib] at *
    rw [mul_sub,hv,hw,sub_zero]
  have hg0 : gradient U (v-w) = 0 := by
    rw [map_sub,hg,sub_self]
  have h := vertexInner_meanZero_le_squareEnergy U hU (v-w) hm
  rw [hg0,norm_zero] at h
  apply vertexInner_sub_self
  simpa using h

theorem canonicalCellResidual_eq (U : Rect) (hU : U.m = U.n)
    (g : Face U → ℝ) (P : Datum2) (ψ : Vertex U → ℝ)
    (hm : vertexMean U ψ = 0)
    (hg : gradient U ψ = FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P)) :
    ψ = canonicalCellResidual U g P :=
  centeredResidual_unique_square U hU ψ _
    hm (canonicalCellResidual_mean U g P)
    (hg.trans (canonicalCellResidual_gradient U g P).symm)

/-- The pointwise density equations hold for this single canonical choice. -/
theorem canonicalCellResidual_density (U : Rect) (hU : U.m = U.n)
    (g : Face U → ℝ) (P : Datum2) :
    let p := datumConstant U (WithLp.fst P)
    let q := datumConstant U (WithLp.snd P)
    let F := WithLp.fst (localPrimalMinimizer U 1 one_pos g P)
    let J := localFlux U 1 one_pos g P
    let R := FiniteCell.residual 1 (streamOperator U g)
      (localPrimalMinimizer U 1 one_pos g P)
    let u := (localPotential U 1 one_pos g P).1
    let ψ := canonicalCellResidual U g P
    ∀ x : Vertex U,
      (cellProductDensity U F F x + cellProductDensity U R R x =
        cellProductDensity U p F x +
        cellProductDensity U (q - streamOperator U g p) R x +
        cellGradientAdjoint U (cellEnergyCurrent U g p q F J R u ψ) x) ∧
      (cellProductDensity U (F-R) (F-R) x =
        cellProductDensity U p F x +
        cellProductDensity U (q - streamOperator U g p) R x -
        2 * cellProductDensity U p J x +
        cellGradientAdjoint U (cellResidualCurrent U g p q F J R u ψ) x) := by
  dsimp only
  obtain ⟨ψ,hm,hg,h⟩ := exists_centered_localCurrent_pointwise U g P
  rw [canonicalCellResidual_eq U hU g P ψ hm hg] at h
  exact h

/-- The two potentials have a common squared maximum majorant with the
correct cell-side factor. The source constants are retained explicitly. -/
theorem canonicalCellResidual_pointwise_sq_le (U : Rect) (hU : U.m = U.n)
    (g : Face U → ℝ) (P : Datum2)
    (hgrad : ∀ z w : Face U,
      (z.1 = w.1 ∧ z.2.val + 1 = w.2.val) ∨
      (z.2 = w.2 ∧ z.1.val + 1 = w.1.val) → |g w-g z| ≤ 1)
    {H M N : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hg : ∀ z, |g z| ≤ H)
    (hp : ∀ j, |(WithLp.fst P).ofLp j| ≤ M)
    (hq : ∀ j, |(WithLp.snd P).ofLp j| ≤ N)
    (x : Vertex U) :
    canonicalCellResidual U g P x ^ 2 +
      (localPotential U 1 one_pos g P).1 x ^ 2 ≤
      (2:ℝ)^17 * (U.m:ℝ)^2 *
        (localCellEnergy U g P + (N+2*H*M)^2) := by
  obtain ⟨ψ,hm,hψ,hmax⟩ :=
    exists_centered_cellMaximum_sq_of_adjacent_faces U hU g P
      hgrad hH hM hN hg hp hq
  have hP := localPotential_residual_vertexInner_le U hU g P ψ hm hψ
  have he (v : Vertex U → ℝ) :
      (area U)⁻¹ * FiniteCell.Response.Grid.vertexSq U v = vertexInner U v v := rfl
  have hbound := hmax x
  rw [mul_add,he,he] at hbound
  have hsum : vertexInner U ψ ψ +
      vertexInner U (localPotential U 1 one_pos g P).1
        (localPotential U 1 one_pos g P).1 ≤
      (U.m:ℝ)^2 * localCellEnergy U g P := by
    rw [add_comm]
    exact hP
  rw [canonicalCellResidual_eq U hU g P ψ hm hψ] at hbound
  calc
    _ ≤ _ := hbound
    _ ≤ (2:ℝ)^17 * ((U.m:ℝ)^2 * localCellEnergy U g P +
        ((U.m:ℝ)*(N+2*H*M))^2) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hsum _) (by positivity)
    _ = _ := by ring

end
end SquareIce.CellGrid.Rect
