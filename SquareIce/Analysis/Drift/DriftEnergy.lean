import SquareIce.Analysis.Drift.DriftOffset
import SquareIce.Analysis.Drift.DriftTail

/-! # Second moment of the omitted current in Lemma 6.14 -/

set_option autoImplicit false
set_option maxHeartbeats 850000

open MeasureTheory Set Filter
open scoped ENNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance


private theorem young_scaled {s : ℝ} (hs : 1 ≤ s) (x y : ℝ) :
    x ^ 2 * y ^ 2 ≤ s ^ 104 * x ^ 4 + s⁻¹ ^ 104 * y ^ 4 := by
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have h := sq_nonneg (s ^ 52 * x ^ 2 - s⁻¹ ^ 52 * y ^ 2)
  have he : s ^ 52 * s⁻¹ ^ 52 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs₀.ne', one_pow]
  nlinarith only [h, congrArg (fun t => t * (x ^ 2 * y ^ 2)) he,
    mul_nonneg (sq_nonneg x) (sq_nonneg y)]

private theorem drift_product_bound (U : Rect) (D : StationaryModel) (R : ℝ) (P : Datum2)
    {A B s : ℝ} (hs : 1 ≤ s)
    (hX : lpNorm (omittedCellMap R U).toFun 4 (law D) ≤ A * s⁻¹ ^ 100)
    (hY : (∫ b, ‖localGradient U 1 one_pos ((driftCellData R U).toFun b) P‖ ^ 4 ∂law D) ≤ B * s ^ 4) :
    (∫ b, ‖(omittedCellMap R U).toFun b‖ ^ 2 *
      ‖localGradient U 1 one_pos ((driftCellData R U).toFun b) P‖ ^ 2 ∂law D) ≤
        (A ^ 4 + B) * s⁻¹ ^ 100 := by
  let X := omittedCellMap R U
  let Y := driftCellData R U
  let f := fun b => ‖X.toFun b‖
  let g := fun b => ‖localGradient U 1 one_pos (Y.toFun b) P‖
  have hf : Integrable (fun b => f b ^ 4) (law D) := X.integrable_comp (fun t => ‖t‖ ^ 4)
  have hg : Integrable (fun b => g b ^ 4) (law D) :=
    Y.integrable_comp (fun t => ‖localGradient U 1 one_pos t P‖ ^ 4)
  have hx : (∫ b, f b ^ 4 ∂law D) ≤ (A * s⁻¹ ^ 100) ^ 4 := by
    have hmem : MemLp X.toFun 4 (law D) := X.memLp_comp 4 id
    rw [← lpNorm_fourth_pow hmem]
    exact pow_le_pow_left₀ lpNorm_nonneg hX 4
  have hs₀ := zero_lt_one.trans_le hs
  calc
    _ ≤ ∫ b, s ^ 104 * f b ^ 4 + s⁻¹ ^ 104 * g b ^ 4 ∂law D := by
      apply integral_mono ((X.pair Y).integrable_comp (fun t =>
        ‖t.1‖ ^ 2 * ‖localGradient U 1 one_pos t.2 P‖ ^ 2))
        ((hf.const_mul _).add (hg.const_mul _))
      exact fun b => young_scaled hs (f b) (g b)
    _ ≤ s ^ 104 * (A * s⁻¹ ^ 100) ^ 4 + s⁻¹ ^ 104 * (B * s ^ 4) := by
      rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
        (mul_le_mul_of_nonneg_left hY (by positivity))
    _ = A ^ 4 * s⁻¹ ^ 296 + B * s⁻¹ ^ 100 := by field_simp
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hs) (by decide))
        (by positivity)) le_rfl

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height) (hS : CoherentE3Input D)

include S hS

/-- Uniform-offset second moment for each component of the current in the
pointwise drift decomposition, at the real-radius cutoff of Proposition 6.12. -/
theorem exists_integral_planarDriftCurrent_sq_bound
    {K a : ℝ} (hK : 0 < K) (ha : 0 < a) (hβ : 824 ≤ a * S.beta) :
    ∃ C > (0 : ℝ), ∀ {r n : ℕ} (hr : 0 < r) {s : ℝ}, 1 ≤ s →
      4 ≤ (r : ℝ) → (r : ℝ) ≤ 2 ^ n / 16 →
      5 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ K * s ^ 2 →
      1 + Real.log (2 + 2 ^ n) ≤ K * s ^ 2 →
      (r : ℝ) / 2 ^ n ≤ 10 * s ^ (-a) →
      ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ^ 2 = 1 → ∀ i : Axis,
      let U := smallSquare r hr
      (∫ b, planarDriftCurrent (2^n) U (pair p (s • p)) i b ^ 2 ∂(law D).prod (offsetLaw U)) ≤
        C * s⁻¹ ^ 100 := by
  let E := UnpinnedDKKLM.toCrossingArmTails S
  have hf := ae_finiteComponentAt_of_source S
  obtain ⟨A, hA, hX⟩ := exists_omittedCell_lpNorm_bound S hS 4 (by decide) hK ha
    (by norm_num; exact hβ)
  obtain ⟨B, hB, hY⟩ := exists_planar_massive_cell_fourth E
    (O1PhysicalNesting.CommonPlane.UnpinnedSource.aeInterface S hf) hS hf hK
  refine ⟨4 * (A ^ 4 + B), by positivity, ?_⟩
  intro r n hr s hs hr₄ hrR hlog hR hratio p hp i U
  have hx := hX hr hs hr₄ hrR (by norm_num; exact hlog) hratio
  have hy := (hY U le_rfl hs (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)) hR p hp).1
  rw [mul_assoc]
  exact (integral_planarDriftCurrent_sq_le D _ U _ i).trans
    (mul_le_mul_of_nonneg_left (drift_product_bound U D _ (pair p (s • p)) hs hx hy) (by norm_num))

end
end SquareIce.FiniteCell.ShortInterval
