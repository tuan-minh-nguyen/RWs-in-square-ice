import SquareIce.Analysis.PlanarShortComparison
import SquareIce.Analysis.RadiusCutoffCellAveraging

/-! # Spatial averaging of the old cutoff in the short comparison -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Matrix.Norms.L2Operator BigOperators
open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.RaySpinka
open SquareIce.ComponentBandBridge.RealRadiusCutoff

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem matrix_norm_sq_le_sum_sq (A : Mat) :
    ‖A‖ ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
  let S : ℝ := ∑ i, ∑ j, A i j ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)
  let T := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) A
  have hu : ‖A‖ ≤ Real.sqrt S := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    apply T.opNorm_le_bound (Real.sqrt_nonneg S)
    intro x
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hS]
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq (T x), EuclideanSpace.real_norm_sq_eq x]
    simp only [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, S]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ (A i) x.ofLp
  have h := pow_le_pow_left₀ (norm_nonneg A) hu 2
  rwa [Real.sq_sqrt hS] at h

private theorem planarChangedCell_oldTile_eq {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    {R L : ℝ} (hRL : R ≤ L) {M K : ℕ}
    (hM : L - 2 ≤ (M : ℝ) + 1) (hK : R - 2 ≤ (K : ℝ) + 1)
    (a : Ω) (k : Fin N × Fin N) :
    (planarChangedCellTileData hN hr 0 hRL hM a).oldTile k =
      (cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) (smallSquare r hr)
        (((k.1.val : ℤ) * r), ((k.2.val : ℤ) * r))).toFun a := by
  funext f
  let hOld : Iic (R - 2) ⊆ Iic ((M : ℝ) + 1) :=
    Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hM)
  change phaseValue (Iic (R - 2)) M a.2
      (0 + (((k.1.val * r + f.1.val : ℕ) : ℤ), ((k.2.val * r + f.2.val : ℕ) : ℤ))) a.1 =
    phaseValue (Iic (R - 2)) K a.2
      ((((k.1.val : ℤ) * r), ((k.2.val : ℤ) * r)) + ((f.1.val : ℤ), (f.2.val : ℤ))) a.1
  simp only [zero_add, Nat.cast_add, Nat.cast_mul, Prod.mk_add_mk, phaseValue]
  exact value_eq_of_bounds _ hOld (Iic_subset_Iic.mpr hK) _ _

private lemma tileMass_eq_inv_sq (N r : ℕ) (hN : 0 < N) (hr : 0 < r) :
    tileMass N r hN hr = ((N : ℝ) ^ 2)⁻¹ := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [tileMass, area, smallSquare, largeSquare, partitionSquare, Nat.cast_mul]
  field_simp

/-- The second-moment estimate for the old response matrix of the actual
planar-cutoff comparison, centred at the mean of a single old cell.
The observation box uses the radius `K` of the old cutoff. -/
theorem exists_integral_planarChangedCell_oldAverage_sub_mean_sq_le
    (D : StationaryModel) (hmix : ConditionalLocalMixing D) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ (N r : ℕ) (hN : 0 < N) (hr : 0 < r), Odd N → Odd r →
      ∀ {R L : ℝ} (hRL : R ≤ L) {M K : ℕ}
      (hM : L - 2 ≤ (M : ℝ) + 1) (hK : R - 2 ≤ (K : ℝ) + 1)
      (ν : ℝ) (hν : 0 < ν) (t W : ℝ),
      0 ≤ W → 4 * (r + K + 3) ≤ N * r →
      let Q := smallSquare r hr
      let B (a : Ω) := normalizedCellMatrix4 Q
        ((cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q 0).toFun a) ν hν t
      let mean : Mat := fun i j => ∫ a, B a i j ∂law D
      (∀ i j σ, (∫ ω, B (ω, σ) i j ^ 4 ∂D.π) ≤ W ^ 4) →
      (∫ a, ‖(planarChangedCellTileData hN hr 0 hRL hM a).oldAverage ν hν t - mean‖ ^ 2 ∂law D) ≤
        C * W ^ 2 * (((((r + K + 3 : ℕ) : ℝ)) / (N * (r : ℝ))) ^ η + ((N : ℝ) ^ 4)⁻¹) := by
  obtain ⟨η, C, hη, hC, hav⟩ := exists_integral_radiusCutoff_average_sub_mean_sq_le D hmix
  refine ⟨η, 16 * C, hη, by positivity, ?_⟩
  intro N r hN hr hn hro R L hRL M K hM hK ν hν t W hW hsize Q B mean hfour
  let Z (a : Ω) := (planarChangedCellTileData hN hr 0 hRL hM a).oldAverage ν hν t - mean
  let F (i j : Fin 4) (g : Face Q → ℝ) := normalizedCellMatrix4 Q g ν hν t i j
  have hz (a : Ω) (i j : Fin 4) :
      Z a i j = ((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin N × Fin N,
        F i j ((cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q
          (((k.1.val : ℤ) * r), ((k.2.val : ℤ) * r))).toFun a) - mean i j := by
    simp only [Z, ChangedCellTileData.oldAverage, convexCombination, Matrix.sub_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ChangedCellTileData.oldMatrix,
      planarChangedCell_oldTile_eq hN hr hRL hM hK, tileMass_eq_inv_sq, Finset.mul_sum, F, Q]
  have hi (i j : Fin 4) : Integrable (fun a => Z a i j ^ 2) (law D) := by
    let G := cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hM))
      (largeSquare N r hN hr) 0
    exact G.integrable_comp (fun g =>
      ((convexCombination Finset.univ (fun _ => tileMass N r hN hr)
        (fun k => normalizedCellMatrix4 Q (restrictTileFace N r hN hr k g) ν hν t)) i j -
        mean i j) ^ 2)
  let J := (((r + K + 3 : ℕ) : ℝ) / (N * (r : ℝ))) ^ η + ((N : ℝ) ^ 4)⁻¹
  have h (i j : Fin 4) : (∫ a, Z a i j ^ 2 ∂law D) ≤ C * W ^ 2 * J := by
    simp_rw [hz]
    exact hav (Iic_subset_Iic.mpr hK) N r hN hr hn hro (F i j) W hW hsize (hfour i j)
  change (∫ a, ‖Z a‖ ^ 2 ∂law D) ≤ 16 * C * W ^ 2 * J
  calc
    _ ≤ ∫ a, ∑ i, ∑ j, Z a i j ^ 2 ∂law D :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j)
        (ae_of_all _ fun a => matrix_norm_sq_le_sum_sq (Z a))
    _ = ∑ i, ∑ j, ∫ a, Z a i j ^ 2 ∂law D := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, C * W ^ 2 * J :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp [Finset.sum_const]; ring

end
end SquareIce.FiniteCell.ShortInterval
