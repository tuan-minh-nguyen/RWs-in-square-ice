import SquareIce.Analysis.PlanarDriftEstimate
import SquareIce.Analysis.PlanarOccupationMeasurable
import SquareIce.Analysis.PlanarNormalization

/-! # Summability of the omitted scalar forcing in the proof of Theorem 1.1 -/

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Filter Set
open scoped ENNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.TorusLimit SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

theorem commonOccupation_eighth_probability (D : StationaryModel) (U : ℕ → Rect)
    {F : CommonEnvironment U → ℝ} (hF : Measurable F) {H b B : ℝ}
    (hb : 0 < b) (hB : 0 ≤ B)
    (h : (∫⁻ q, ⨆ t : Icc (0 : ℝ) H, ENNReal.ofReal
      (commonOccupation U F q.1 0 t.val q.2 ^ 8) ∂commonQuenchedLaw D U 0) ≤ ENNReal.ofReal B) :
    (commonQuenchedLaw D U 0).real {q | ∃ t ∈ Icc 0 H, b < |commonOccupation U F q.1 0 t q.2|} ≤
      B / b ^ 8 := by
  let X (t : Icc (0 : ℝ) H) (q : CommonEnvironment U × QuenchedSpace) :=
    ENNReal.ofReal (commonOccupation U F q.1 0 t.val q.2 ^ 8)
  have hx : Measurable (fun q => ⨆ t, X t q) := by
    have hm (t) : Measurable (X t) :=
      ((measurable_commonOccupation U hF 0 t.val).pow_const 8).ennreal_ofReal
    have hc (q : CommonEnvironment U × QuenchedSpace) : Continuous (fun t => X t q) :=
      ENNReal.continuous_ofReal.comp ((continuousOn_commonOccupation U F q.1 0 q.2 H).domRestrict.pow 8)
    rw [show (fun q => ⨆ t, X t q) = ⨆ t, X t by funext q; rw [iSup_apply]]
    exact measurable_iSup_of_lowerSemicontinuous hm (fun q => (hc q).lowerSemicontinuous)
  have he := (mul_meas_ge_le_lintegral (μ := commonQuenchedLaw D U 0)
    hx (ENNReal.ofReal (b ^ 8))).trans h
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ b ^ 8),
    ENNReal.toReal_ofReal hB] at h'
  rw [le_div_iff₀ (by positivity : 0 < b ^ 8), mul_comm]
  apply le_trans _ h'
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_
  rintro q ⟨t, ht, hq⟩
  change ENNReal.ofReal (b ^ 8) ≤ ⨆ s, X s q
  apply le_iSup_of_le (⟨t, ht⟩ : Icc (0 : ℝ) H)
  apply ENNReal.ofReal_le_ofReal
  simpa only [Even.pow_abs (by decide : Even 8)] using pow_le_pow_left₀ hb.le hq.le 8

private theorem omitted_ratio_le {T s ε b B : ℝ}
    (hT : 0 < T) (hs : 1 ≤ s) (hε : 0 < ε) (hb : 0 < b)
    (hB : 0 < B) (hr : T * s / b ^ 2 ≤ 2) :
    B * T ^ 4 * Real.log (2 + s) ^ 8 / (ε * b) ^ 8 ≤
      (B * 8 ^ 8 * 3 * 2 ^ 4 / ε ^ 8) * s ^ (-3 : ℝ) := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have ht : 1 ≤ 2 + s := by linarith
  have hl : Real.log (2 + s) ^ 8 ≤ 8 ^ 8 * (3 * s) := by
    have h₁ : Real.log (2 + s) ≤ 8 * (2 + s) ^ (1/8 : ℝ) := by
      linarith only [Real.log_le_rpow_div (zero_le_one.trans ht) (by norm_num : (0 : ℝ) < 1/8)]
    refine (pow_le_pow_left₀ (Real.log_nonneg ht) h₁ 8).trans ?_
    rw [mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans ht)]
    norm_num
    linarith
  have h₂ := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mp hr) 4
  rw [Real.rpow_neg hs'.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ T^4 * s^3 by positivity), h₂]

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)

include S hS P hmix

/-- The scalar term in the corrected drift is uniformly negligible over
each time interval, with summable exceptional probabilities. -/
theorem summable_planar_omitted_forcing {x : ℕ} {C₀ γ A m ε : ℝ}
    (hd : PlanarDriftEstimate plane.model x C₀ γ) (hA₀ : 0 < A)
    (hA : 100 < γ * (A - x)) (hm : 0 < m) (hε : 0 < ε) (T₀ : ℝ) (i : Axis) :
    let D := plane.model
    let U := occupationCells D A
    Summable (fun n : ℕ =>
      let T := (2 : ℝ) ^ n
      let R := occupationCutoff D x C₀ A n
      let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
      let v := commonOmittedForcing U R p.ofLp
      (commonQuenchedLaw D U 0).real {q | ∃ t ∈ Icc 0 (m * T),
        ε * planarSpatialScale D T₀ T < |commonOccupation U v q.1 0 t q.2|}) := by
  intro D U
  obtain ⟨_, _, n₀, _, hv⟩ := hd hA
  obtain ⟨B, hB, hmax⟩ := hv hm
  have hb := tendsto_planarSpatialScale_dyadic plane S hS P hmix T₀ hA₀
  have hs := tendsto_occupationScale plane S hS P hmix hA₀
  apply Summable.of_norm_bounded_eventually_nat
    ((summable_occupationScale_rpow plane S hS P hmix hA₀ (by norm_num : (-3:ℝ) < -2)).mul_left
      (B * 8 ^ 8 * 3 * 2 ^ 4 / ε ^ 8))
  filter_upwards [eventually_ge_atTop n₀, hs.eventually (eventually_ge_atTop 1),
    hb.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),
    hb.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hs' hr hr'
  let T := (2:ℝ)^n
  let b := planarSpatialScale D T₀ T
  have hb₀ : 0 < b := by
    have hnn : 0 ≤ b := Real.sqrt_nonneg _
    refine hnn.lt_of_ne (fun h => ?_)
    change 0 < T * occupationScale D A n / b ^ 2 at hr'
    simp [← h] at hr'
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact (commonOccupation_eighth_probability D U (measurable_commonOmittedForcing U _ _)
    (mul_pos hε hb₀) (by positivity) (hmax n hn i)).trans
    (omitted_ratio_le (by positivity) hs' hε hb₀ hB hr)

end
end SquareIce.FiniteCell.ShortInterval
