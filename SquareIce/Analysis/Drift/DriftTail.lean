import SquareIce.Analysis.Drift.DriftHeight
import SquareIce.Components.Radius.RealPlanarRadiusMoments

/-! # Oscillation of the whole omitted height in Lemma 6.14 -/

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

open SquareIce.ComponentBandBridge.RealRadiusCutoff (cellData)

/-- Finite dyadic approximations of the omitted increment on a square. -/
theorem omittedCellMap_sub_le {r : ℕ} (hr : 0 < r) {R L : ℝ}
    (hRL : R ≤ L) (b : Ω) :
    let U := smallSquare r hr
    let hM : L - 2 ≤ (⌈L⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil L]
    ‖(omittedCellMap R U).toFun b - (omittedCellMap L U).toFun b‖ ≤
      (planarChangedCellTileData Nat.one_pos hr 0 hRL hM b).oscillation (0, 0) := by
  intro U hM
  let T := planarChangedCellTileData Nat.one_pos hr 0 hRL hM b
  let q : Fin 1 × Fin 1 := (0, 0)
  have hold := planarChangedCell_oldTile_eq Nat.one_pos hr hRL hM
    (by linarith [Nat.le_ceil R] : R - 2 ≤ (⌈R⌉₊ : ℝ) + 1) b q
  have hq : (((q.1.val : ℤ) * r), ((q.2.val : ℤ) * r)) = (0 : Lattice) := by
    ext <;> simp [q]
  rw [hq] at hold
  have hi (f : Face U) : T.increment q f =
      (planarAugmentedFaceField L).toFun b (driftFacePoint f) -
      (planarAugmentedFaceField R).toFun b (driftFacePoint f) := by
    have hnew : T.newTile q f = (planarAugmentedFaceField L).toFun b (driftFacePoint f) := by
      change (planarAugmentedFaceField L).toFun b
        (0 + (((0 * r + f.1.val : ℕ) : ℤ), ((0 * r + f.2.val : ℕ) : ℤ))) = _
      simp [driftFacePoint]
    change T.newTile q f - (planarChangedCellTileData _ _ _ _ _ _).oldTile q f = _
    rw [hnew, hold]
    change _ - (planarAugmentedFaceField R).toFun b (0 + driftFacePoint f) = _
    rw [zero_add]
  let o : Face U := (⟨0, hr⟩, ⟨0, hr⟩)
  have h₀ : driftFacePoint o = 0 := by ext <;> simp [driftFacePoint, o]
  apply (pi_norm_le_iff_of_nonneg (T.oscillation_nonneg q)).mpr
  intro f
  have h : |T.increment q f - T.increment q o| ≤ T.oscillation q :=
    T.abs_increment_sub_centre_le_oscillation q f
  rw [hi, hi, h₀] at h
  rw [Real.norm_eq_abs]
  refine le_trans (le_of_eq ?_) h
  simp only [Pi.sub_apply, omittedCellMap, omittedHeight]
  congr 1
  ring

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height) (hS : CoherentE3Input D)

include S hS

/-- We let the upper cutoff tend to infinity. Every increment on the
finite cell eventually equals the corresponding full-plane increment. -/
theorem exists_omittedCell_lpNorm_bound (p : ℕ) (hp : 1 ≤ p)
    {K a : ℝ} (hK : 0 < K) (ha : 0 < a) (hβ : 206 * (p : ℝ) ≤ a * S.beta) :
    ∃ C > (0 : ℝ), ∀ {r n : ℕ} (hr : 0 < r) {s : ℝ}, 1 ≤ s →
      4 ≤ (r : ℝ) → (r : ℝ) ≤ 2 ^ n / 16 →
      (p : ℝ) + 1 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ K * s ^ 2 →
      (r : ℝ) / 2 ^ n ≤ 10 * s ^ (-a) →
      lpNorm (omittedCellMap (2^n) (smallSquare r hr)).toFun p (law D) ≤ C * s⁻¹ ^ 100 := by
  let E := UnpinnedDKKLM.toCrossingArmTails S
  have hf := ae_finiteComponentAt_of_source S
  obtain ⟨C, hC, h⟩ := exists_lpNorm_planar_massive_tail S E
    (O1PhysicalNesting.CommonPlane.UnpinnedSource.aeInterface S hf) hS hf p hp hK ha hβ
  refine ⟨C, hC, ?_⟩
  intro r n hr s hs hr₄ hrR hlog hratio
  let U := smallSquare r hr
  let X := fun m : ℕ => (omittedCellMap (2^m) U).toFun
  have hX (m : ℕ) : MemLp (X m) p (law D) := (omittedCellMap (2^m) U).memLp_comp p id
  rw [← toReal_eLpNorm (hX n).aestronglyMeasurable]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal (by positivity))
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun m => X n - X m)
  · filter_upwards [eventually_ge_atTop n] with m hnm
    have hM : (2 : ℝ)^m - 2 ≤ (⌈(2 : ℝ)^m⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil ((2 : ℝ)^m)]
    have hRL := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hnm
    rw [← ofReal_lpNorm ((hX n).sub (hX m))]
    exact ENNReal.ofReal_le_ofReal ((lpNorm_mono_real
      (memLp_planarChangedCell_oscillation Nat.one_pos hr D 0 (0, 0) hRL hM p)
      (fun b => omittedCellMap_sub_le hr hRL b)).trans
        (h Nat.one_pos hr 0 (0, 0) hnm hM hs hr₄ hrR hlog hratio))
  · exact fun m => ((hX n).sub (hX m)).aestronglyMeasurable
  · filter_upwards [ae_forall_finiteComponentAt_phase D hf] with b hb
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventual_omitted_cell_zero b hb U] with m hm
    simp only [Pi.sub_apply, X, hm, sub_zero]

end
end SquareIce.FiniteCell.ShortInterval
