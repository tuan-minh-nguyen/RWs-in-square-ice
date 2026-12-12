import SquareIce.Analysis.PlanarDriftTail

/-! # A dyadic cutoff for estimating increments up to distance $\sqrt{T}$ -/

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


private theorem band_count {r R : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R) :
    (BandMoments.bandJ r R : ℝ) ≤ (3 + (Real.log 2)⁻¹) * (1 + Real.log (R / r)) := by
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h := Real.log_nonneg ((one_le_div (zero_lt_one.trans_le hr)).2 hrR)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 (R / r) by
    rw [Real.logb]; positivity)
  rw [Real.logb, div_eq_mul_inv] at hceil
  rw [BandMoments.bandJ, Nat.cast_add, Real.logb]
  norm_num
  rw [div_eq_mul_inv (Real.log (R / r))]
  linarith only [hceil, h, inv_nonneg.mpr h₂.le]

theorem one_le_log_two_add_scale {s : ℝ} (hs : 1 ≤ s) : 1 ≤ Real.log (2 + s) :=
  (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])

private theorem log_side_bound {s t r R K : ℝ} (hK : 0 < K) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hr : 4 ≤ r) (hr' : r ≤ 6 * t) (hR : 1 ≤ R)
    (hl : 1 + Real.log (2 + R) ≤ K * s ^ 2)
    (h : |Real.log (t / R)| ≤ K * Real.log (2 + s)) :
    9 + Real.logb 2 (2 + r ^ 2) ≤ (9 + (40 + 6 * K) / Real.log 2) * s ^ 2 := by
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ht₀ := zero_lt_one.trans_le ht
  have hr₀ : 0 < r := by linarith
  have hR₀ := zero_lt_one.trans_le hR
  have hs₂ := one_le_pow₀ hs (n := 2)
  have hls : Real.log (2 + s) ≤ 2 * s ^ 2 := by
    nlinarith only [Real.log_le_sub_one_of_pos (show 0 < 2 + s by linarith), hs₂,
      le_self_pow₀ hs (by decide : 2 ≠ 0)]
  rw [Real.log_div ht₀.ne' hR₀.ne'] at h
  have hlt : Real.log t ≤ 3 * K * s ^ 2 := by
    linarith only [(abs_le.mp h).2, mul_le_mul_of_nonneg_left hls hK.le,
      Real.log_le_log hR₀ (show R ≤ 2 + R by linarith), hl]
  have hlr := Real.log_le_log hr₀ hr'
  rw [Real.log_mul (by norm_num) ht₀.ne'] at hlr
  have hlr' := Real.log_le_log (show 0 < 2 + r ^ 2 by positivity)
    (show 2 + r ^ 2 ≤ 2 * r ^ 2 by nlinarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlr'
  have hb : Real.log (2 + r ^ 2) ≤ (40 + 6 * K) * s ^ 2 := by
    push_cast at hlr'
    linarith only [hlr', hlt, hlr, hs₂,
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
  rw [Real.logb, add_mul, div_mul_eq_mul_div]
  exact add_le_add (by linarith only [hs₂]) (div_le_div_of_nonneg_right hb h₂.le)

theorem exists_drift_scales {K a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    ∃ J B : ℝ, 0 < J ∧ 0 < B ∧
      ∀ {R t s : ℝ}, 1 ≤ R → 1 ≤ t → 1 ≤ s → 1 + Real.log (2 + R) ≤ K * s ^ 2 →
        |Real.log (t / R)| ≤ K * Real.log (2 + s) →
        let r : ℕ := ⌈t⌉₊ + 4
        ∃ m : ℕ, R ≤ 2 ^ m ∧ 4 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 ^ m / 16 ∧
          9 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ J * s ^ 2 ∧
          (r : ℝ) / 2 ^ m ≤ 10 * s ^ (-a) ∧
          (BandMoments.bandJ R (2 ^ m) : ℝ) ≤ B * Real.log (2 + s) := by
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨9 + (40 + 6 * K) / Real.log 2, (3 + (Real.log 2)⁻¹) * (200 + K + a),
    by positivity, by positivity, ?_⟩
  intro R t s hR ht hs hl h r
  have ht₀ := zero_lt_one.trans_le ht
  have hs₀ := zero_lt_one.trans_le hs
  have hR₀ := zero_lt_one.trans_le hR
  have hr : 4 ≤ (r : ℝ) := by simp [r]
  have hr₀ : 0 < (r : ℝ) := by linarith only [hr]
  have hr' : (r : ℝ) ≤ 6 * t := by
    dsimp only [r]
    push_cast
    linarith only [ht, Nat.ceil_lt_add_one ht₀.le]
  let u := max R (16 * (r : ℝ) * s ^ a)
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near (hR.trans (le_max_left R (16 * (r : ℝ) * s ^ a)))
    (by norm_num : (1 : ℝ) < 2)
  have hRL := (le_max_left _ _).trans hm'.le
  have hu := (le_max_right _ _).trans hm'.le
  have hsa := Real.one_le_rpow hs ha.le
  have hL : (2 : ℝ) ^ (m+1) ≤ 2 * u := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hm (by norm_num)
  refine ⟨m+1, hRL, hr, ?_, log_side_bound hK hs ht hr hr' hR hl h, ?_, ?_⟩
  · linarith only [hu, mul_le_mul_of_nonneg_left hsa hr₀.le]
  · rw [Real.rpow_neg hs₀.le, ← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by linarith only [hu, mul_pos hr₀ (Real.rpow_pos_of_pos hs₀ a)])
  refine (band_count hR hRL).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hls := one_le_log_two_add_scale hs
  have haux := Real.log_le_log (show 0 < (2 : ℝ) ^ (m+1) / R by positivity)
    (div_le_div_of_nonneg_right hL hR₀.le)
  refine (add_le_add le_rfl haux).trans ?_
  rcases max_choice R (16 * (r : ℝ) * s ^ a) with he | he
  · change u = R at he
    rw [he, mul_div_cancel_right₀ _ hR₀.ne']
    linarith only [hls, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_pos (add_pos hK ha) (zero_lt_one.trans_le hls)]
  · change u = _ at he
    rw [he, Real.log_div (by positivity) hR₀.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hr₀.ne',
      Real.log_rpow hs₀]
    rw [Real.log_div ht₀.ne' hR₀.ne'] at h
    have hlr := Real.log_le_log hr₀ hr'
    rw [Real.log_mul (by norm_num) ht₀.ne'] at hlr
    linarith only [hls, hlr, (abs_le.mp h).2, mul_le_mul_of_nonneg_left
      (Real.log_le_log hs₀ (show s ≤ 2 + s by linarith)) ha.le,
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]


end
end SquareIce.FiniteCell.ShortInterval
