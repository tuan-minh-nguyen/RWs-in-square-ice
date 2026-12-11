import SquareIce.Analysis.PlanarLongIntermediateScales
import SquareIce.Components.AESaturatedFairLocalStatistics

/-! # Energy of the minimizing fields in Proposition 6.7 -/

set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal
open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.FiniteCell.CellIsotropy SquareIce.FiniteCell.Perturbation
open SquareIce.FiniteCell.ConstantStreamResponse
open SquareIce.CelisoDuality.AEChangingCellResidual

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- We evaluate the expected quadratic form at the datum of Proposition 6.7. -/
theorem integral_cellCoarse_of_scalar_mean
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {U : Rect} (g : FiniteRangeMap α (Face U → ℝ)) {ν s d : ℝ} (hν : 0 < ν) (hs : 0 < s)
    (hmean : (fun i j => ∫ ω, rawCellMatrix4 U (g.toFun ω) ν hν i j ∂μ) =
      Matrix.diagonal ![s * (1 + d / 2), s * (1 + d / 2), s⁻¹, s⁻¹])
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    let P := pair p (s • p)
    (∫ ω, inner ℝ P (CelisoDuality.cellCoarse U (g.toFun ω) ν hν P) ∂μ) =
      2 * s + s * d / 2 := by
  intro P
  let x := datum2Coordinates P
  let A := fun ω => rawCellMatrix4 U (g.toFun ω) ν hν
  have hval (ω : α) :
      inner ℝ P (CelisoDuality.cellCoarse U (g.toFun ω) ν hν P) = star x ⬝ᵥ (A ω *ᵥ x) :=
    (rawCellMatrix4_quadratic U (g.toFun ω) ν hν P).symm
  have hE : (∫ ω, star x ⬝ᵥ (A ω *ᵥ x) ∂μ) =
      star x ⬝ᵥ (Matrix.diagonal ![s * (1 + d / 2), s * (1 + d / 2), s⁻¹, s⁻¹] *ᵥ x) := by
    rw [← hmean]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [integral_const_mul, integral_mul_const]
      · exact fun j _ => (g.integrable_comp (fun f => rawCellMatrix4 U f ν hν i j)
          |>.mul_const (x j)).const_mul (star x i)
    · intro i _
      apply integrable_finsetSum
      exact fun j _ => (g.integrable_comp (fun f => rawCellMatrix4 U f ν hν i j)
        |>.mul_const (x j)).const_mul (star x i)
  simp_rw [hval]
  rw [hE]
  calc
    _ = (2 * s + s * d / 2) * ‖p‖ ^ 2 := by
      simp [x, P, datum2Coordinates_eq_datumCoord, datumCoord, datumOf, planeOf,
        Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      field_simp
      ring
    _ = _ := by rw [hp, mul_one]

/-- Both energy identities, the zero-boundary potential estimate and
the comparison of the massive energy on the actual planar cell. -/
theorem planar_massive_cell_energy (plane : E1.BalancedPlaneLimit)
    {r : ℕ} (hr : 0 < r) (R : ℝ) {ν : ℝ} (hν : 0 < ν)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    let D := plane.model
    let U := smallSquare r hr
    let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0
    let A : Mat := fun i j => ∫ ω, rawCellMatrix4 U (g.toFun ω) ν hν i j ∂law D
    let s := (A 2 2)⁻¹
    let d := 2 * (A 0 0 * A 2 2 - 1)
    let P := pair p (s • p)
    let m := ((r : ℝ) ^ 2 * s ^ 2)⁻¹
    d ≤ 1 →
    ν * (localGradientMoment U g (law D) ν hν P + localResidualMoment U g (law D) ν hν P) =
      2 * s + s * d / 2 ∧
    ν * localDifferenceMoment U g (law D) ν hν P = s * d / 2 ∧
    |ν * cellGradientMoment U g (law D) ν hν P - (s - ν)| ≤ s * Real.sqrt d ∧
    cellPotentialMoment U g (law D) ν hν P ≤ 2 * ν⁻¹ * r ^ 2 * s ∧
    |m * cellPotentialMoment U g (law D) ν hν P +
      ν * cellGradientMoment U g (law D) ν hν P - (s - ν)| ≤
        2 * ν⁻¹ * s⁻¹ + s * Real.sqrt d := by
  intro D U g A s d P m hd
  obtain ⟨hνs, hd₀, hmean⟩ := planar_long_old_mean plane hr R hν
  change ν ≤ s at hνs
  change 0 ≤ d at hd₀
  have hs := hν.trans_le hνs
  have he := integral_cellCoarse_of_scalar_mean (μ := law D) g hν hs (d := d) hmean p hp
  have hg := abs_cellGradientMoment_sub_celiso_le U g (law D) ν hν hνs hd₀ hd p hp he
  have hP := cellPotentialMoment_le_commonScale_of_celiso U g (law D) ν hν hνs hd₀ hd p hp
    (r := (r : ℝ)) rfl he
  refine ⟨(localEnergy_eq_integral_cellCoarse U g (law D) ν hν P).trans he, ?_, hg, hP, ?_⟩
  · rw [localDifference_moment_eq]
    change (∫ ω, inner ℝ P (CelisoDuality.cellCoarse U (g.toFun ω) ν hν P) ∂law D) =
      2 * s + s * d / 2 at he
    rw [he]
    simp only [P, withLp_fst_pair, withLp_snd_pair, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hp]
    ring
  · have hm : 0 < m := by dsimp only [m]; positivity
    rw [add_sub_assoc]
    refine (abs_add_le _ _).trans (add_le_add ?_ hg)
    rw [abs_of_nonneg (mul_nonneg hm.le (cellPotentialMoment_nonneg _ _ _ _ _ _))]
    refine (mul_le_mul_of_nonneg_left hP hm.le).trans_eq ?_
    dsimp only [m]
    field_simp

end
end SquareIce.FiniteCell.ShortInterval
