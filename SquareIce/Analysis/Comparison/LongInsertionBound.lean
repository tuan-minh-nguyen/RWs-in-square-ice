import SquareIce.Analysis.Comparison.LongMatrixEstimate
import SquareIce.Analysis.Comparison.LongGauge

/-! # Quantitative control of the two terms in the insertion estimate -/

set_option autoImplicit false
set_option maxHeartbeats 950000

open MeasureTheory Set InnerProductSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume StationaryCellTrial PhaseAugmented
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing
open SquareIce.Analysis.RealPlanarRadiusSpectral
open SquareIce.ComponentBandBridge.RealRadiusCutoff

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

theorem long_log_rate_le {s ν : ℝ} (hν : 1 ≤ ν) (hνs : ν ≤ s) :
    Real.log s / s ^ 2 ≤ Real.log s / (ν * s) := by
  have hs := hν.trans hνs
  have hν₀ := zero_lt_one.trans_le hν
  have hs₀ := zero_lt_one.trans_le hs
  exact div_le_div_of_nonneg_left (Real.log_nonneg hs) (by positivity)
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hνs hs₀.le)

private theorem weighted_error_le {s ν A B u v : ℝ} (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (hs : 1 ≤ Real.log s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : u ≤ A * (Real.log s / (ν * s))) (hv : v ≤ B * s⁻¹ ^ 10) :
    (1 + (s ^ 2)⁻¹) * u + (1 + ((s ^ 2)⁻¹)⁻¹) * v ≤
      (2 * A + 2 * B) * (Real.log s / (ν * s)) := by
  have hs₁ := hν.trans hνs
  have hs₀ := zero_lt_one.trans_le hs₁
  have hν₀ := zero_lt_one.trans_le hν
  have hl := zero_le_one.trans hs
  have hs₂ := one_le_pow₀ hs₁ (n := 2)
  rw [inv_inv, add_mul (2 * A)]
  apply add_le_add
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [inv_le_one_of_one_le₀ hs₂]) (by positivity))
  calc
    _ ≤ (1 + s ^ 2) * (B * s⁻¹ ^ 10) := by gcongr
    _ ≤ (2 * s ^ 2) * (B * s⁻¹ ^ 10) := by gcongr; linarith only [hs₂]
    _ = 2 * B * s⁻¹ ^ 8 := by field_simp
    _ ≤ 2 * B * s⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ hs₁) (by norm_num)) (by positivity)
    _ ≤ 2 * B * (Real.log s / s ^ 2) := by
      rw [inv_pow, ← one_div]
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (long_log_rate_le hν hνs) (by positivity)

/-- The centred old energy is signed. Its expectation can be bounded
before multiplying by the positive coefficient from Young's inequality. -/
theorem planarInsertionError_le {D : StationaryModel} {W N r n l : ℕ}
    (hW : 0 < W) (hN : 0 < N) (hr : 0 < r) (hnl : n ≤ l)
    {ν s d A B : ℝ} (hν : 1 ≤ ν) (hνs : ν ≤ s) (hs : 1 ≤ Real.log s)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    {F J : Ω → EdgeField (largeSquare (W * N) r (Nat.mul_pos hW hN) hr)}
    (hF : MemLp F 2 (law D)) (hJ : MemLp J 2 (law D)) :
    let hν₀ := zero_lt_one.trans_le hν
    let hw := Nat.mul_pos hW hN
    let U := largeSquare (W * N) r hw hr
    let Q := smallSquare r hr
    let R : ℝ := 2 ^ n
    let L : ℝ := 2 ^ l
    let hRL : R ≤ L := pow_le_pow_right₀ (by norm_num) hnl
    let hM : L - 2 ≤ (⌈L⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil L]
    let T := planarChangedCellTileData hw hr 0 hRL hM
    let Y := fun ω => J ω - streamOperator U ((T ω).newField - (T ω).oldField) (F ω)
    let P := fun ω => blockMeanDatum W N r hW hN hr (F ω) (Y ω)
    let Z := fun q ω => normalizedTileDatum s (P ω (enclosingTile q))
    let H := fun q ω => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
      ((T ω).oldMatrix ν hν₀ (Real.sqrt s)⁻¹ q - CelnewGoodEvent.celnewMeanMatrix d)
    (∀ j, MemLp (fun ω => P ω j) 2 (law D)) →
    (∫ ω, ∑ q, tileMass (W * N) r hw hr * inner ℝ (Z q ω) (H q ω (Z q ω)) ∂law D) ≤
      A * (Real.log s / (ν * s)) →
    (∫ ω, ∑ q, tileMass (W * N) r hw hr *
      insertionDefectEnergy Q ν hν₀ ((T ω).oldTile q) ((T ω).increment q)
        (P ω (enclosingTile q)) (restrictTileEdge (W * N) r hw hr q (F ω))
        (restrictTileEdge (W * N) r hw hr q (J ω)) ∂law D) ≤ B * s⁻¹ ^ 10 →
    planarInsertionError D hW hN hr hnl hν₀ s d F J ≤
      (2 * A + 2 * B) * (Real.log s / (ν * s)) := by
  intro hν₀ hw U Q R L hRL hM T Y P Z H hP hu hv
  let X := fun ω (q : Fin (W * N) × Fin (W * N)) => P ω (enclosingTile q)
  have hX (q) : MemLp (fun ω => X ω q) 2 (law D) := hP _
  have h₁ := integrable_planar_centeredTile (hN := hw) (hr := hr) hRL hM ν hν₀ s
    (CelnewGoodEvent.celnewMeanMatrix d) (P := X) hX
  have h₂ := integrable_planar_insertionDefectEnergy hRL hM ν hν₀ (P := X) hX hF hJ
  unfold planarInsertionError insertionRemainder
  dsimp only
  rw [integral_add, integral_const_mul, integral_const_mul]
  · exact weighted_error_le hν hνs hs hA hB hu hv
  · exact (integrable_finsetSum _ fun q _ => (h₁ q).const_mul _).const_mul _
  · exact (integrable_finsetSum _ fun q _ => (h₂ q).const_mul _).const_mul _

end
end SquareIce.FiniteCell.ShortInterval
