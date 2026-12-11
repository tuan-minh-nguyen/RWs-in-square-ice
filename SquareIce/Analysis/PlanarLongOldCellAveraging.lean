import SquareIce.Analysis.CellQuadraticAveraging
import SquareIce.Analysis.PlanarShortCellAveraging
import SquareIce.Analysis.LocalRegularizationMoment

/-! # Expected old-cell energy on an intermediate planar square -/

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory Set InnerProductSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal

namespace SquareIce.FiniteCell.ShortInterval

open SquareIce.CellGrid.Rect SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.FiniteCell.Grid SquareIce.TorusLimit SquareIce.RaySpinka
open SquareIce.ComponentBandBridge.RealRadiusCutoff

noncomputable section

/-- Spatial averaging of the old planar matrices controls the expected
quadratic energy with variable data. The error from freezing the datum
is controlled in fourth moment. -/
theorem exists_integral_planarOldQuadratic_sub_mean_le
    (D : StationaryModel) (hmix : ConditionalLocalMixing D) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ (N r : ℕ) (hN : 0 < N) (hr : 0 < r), Odd N → Odd r →
      ∀ {R L : ℝ} (hRL : R ≤ L) {M K : ℕ}
      (hM : L - 2 ≤ (M : ℝ) + 1) (hK : R - 2 ≤ (K : ℝ) + 1)
      (ν : ℝ) (hν : 0 < ν) (t W : ℝ), 0 ≤ W → 4 * (r + K + 3) ≤ N * r →
      let Q := smallSquare r hr
      let B (ω : Ω) := normalizedCellMatrix4 Q
        ((cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q 0).toFun ω) ν hν t
      let mean : Mat := fun i j => ∫ ω, B ω i j ∂law D
      let A (q : Fin N × Fin N) (ω : Ω) :=
        Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
          ((planarChangedCellTileData hN hr 0 hRL hM ω).oldMatrix ν hν t q - mean)
      (∀ i j σ, (∫ ω, B (ω, σ) i j ^ 4 ∂D.π) ≤ W ^ 4) →
      ∀ (z : Ω → EuclideanSpace ℝ (Fin 4)) (Z : (Fin N × Fin N) → Ω → EuclideanSpace ℝ (Fin 4))
      {M₄ ε C₂ : ℝ}, 0 ≤ M₄ → 0 ≤ ε → 0 ≤ C₂ →
      MemLp z 4 (law D) → lpNorm z 4 (law D) ≤ M₄ →
      (∀ q, MemLp (Z q) 4 (law D)) → (∀ q, lpNorm (Z q) 4 (law D) ≤ M₄) →
      (∀ q, lpNorm (Z q - z) 4 (law D) ≤ ε) →
      (∀ q, lpNorm (A q) 2 (law D) ≤ C₂) →
      |∫ ω, ∑ q, tileMass N r hN hr * inner ℝ (Z q ω) (A q ω (Z q ω)) ∂law D| ≤
        Real.sqrt (C * W ^ 2 * (((((r + K + 3 : ℕ) : ℝ)) / (N * (r : ℝ))) ^ η +
          ((N : ℝ) ^ 4)⁻¹)) * M₄ ^ 2 + 2 * C₂ * M₄ * ε := by
  obtain ⟨η, C, hη, hC, hav⟩ := exists_integral_planarChangedCell_oldAverage_sub_mean_sq_le D hmix
  refine ⟨η, C, hη, hC, ?_⟩
  intro N r hN hr hNodd hrodd R L hRL M K hM hK ν hν t W hW hsize Q B mean A hfour
    z Z M₄ ε C₂ hM₄ hε hC₂ hz hzM hZ hZM hclose hA₂
  let w := tileMass N r hN hr
  have hw : 0 ≤ w := tileMass_nonneg N r hN hr
  have hsum : (∑ _q : Fin N × Fin N, w) = 1 := sum_tileMass N r hN hr
  have hA (q : Fin N × Fin N) : MemLp (A q) 2 (law D) := by
    have he (ω : Ω) :
        A q ω = Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (normalizedCellMatrix4 Q
          ((cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q
            (((q.1.val : ℤ) * r), ((q.2.val : ℤ) * r))).toFun ω) ν hν t - mean) := by
      dsimp only [A, ChangedCellTileData.oldMatrix]
      rw [planarChangedCell_oldTile_eq hN hr hRL hM hK]
    rw [funext he]
    exact (cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) Q _).memLp_comp 2
      (fun g => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (normalizedCellMatrix4 Q g ν hν t - mean))
  let Abar (ω : Ω) := ∑ q : Fin N × Fin N, w • A q ω
  have hAbar : MemLp Abar 2 (law D) :=
    memLp_finsetSum Finset.univ (f := fun q ω => w • A q ω)
      (fun q _ => (hA q).const_smul w)
  have he (ω : Ω) : Abar ω =
      Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) ((planarChangedCellTileData hN hr 0 hRL hM ω).oldAverage ν hν t - mean) := by
    let T := (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
    let Bq := (planarChangedCellTileData hN hr 0 hRL hM ω).oldMatrix ν hν t
    change (∑ q, w • T (Bq q - mean)) = T ((∑ q, w • Bq q) - mean)
    simp only [← map_smul, ← map_sum, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      hsum, one_smul]
  have hab := hav N r hN hr hNodd hrodd hRL hM hK ν hν t W hW hsize hfour
  have hb : (lpNorm Abar 2 (law D)) ^ 2 = ∫ ω, ‖Abar ω‖ ^ 2 ∂law D := by
    rw [← toReal_eLpNorm hAbar.aestronglyMeasurable, ← Lp.norm_toLp Abar hAbar,
      SquareIce.Analysis.norm_Lp_pow_eq_integral (by decide : 0 < (2 : ℕ))]
    apply integral_congr_ae
    filter_upwards [hAbar.coeFn_toLp] with ω hω
    rw [hω]
  have hnorm : lpNorm Abar 2 (law D) ≤
      Real.sqrt (C * W ^ 2 * (((((r + K + 3 : ℕ) : ℝ)) / (N * (r : ℝ))) ^ η +
        ((N : ℝ) ^ 4)⁻¹)) := by
    apply Real.le_sqrt_of_sq_le
    rw [hb]
    simp_rw [he, Matrix.l2_opNorm_toEuclideanCLM]
    exact hab
  exact abs_integral_averaged_quadratic_le Finset.univ (fun _ => w) (fun _ _ => hw) hsum
    A z Z hC₂ hM₄ hε hz hzM (fun q _ => hZ q) (fun q _ => hZM q)
      (fun q _ => hclose q) (fun q _ => hA q) (fun q _ => hA₂ q) hnorm

end
end SquareIce.FiniteCell.ShortInterval
