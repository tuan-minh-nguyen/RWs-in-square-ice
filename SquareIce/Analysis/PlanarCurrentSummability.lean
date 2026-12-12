import SquareIce.Analysis.PlanarCommonBracket
import SquareIce.Analysis.PlanarOccupationEvent
import SquareIce.Analysis.PlanarNormalization

/-! # Summability of the truncation and drift-current bounds

We take the clipping level $a_T s^{-δ}$. The fourth moment controls
the residual at this level. For the drift current we apply the same
second moment estimate to the truncation and the integrated energy.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

open Filter MeasureTheory
open scoped Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private lemma current_scale_bounds {T r s b δ m ε B C D Z c : ℝ}
    (hT : 0 < T) (hs : 1 ≤ s) (hb : 0 < b) (hδ : δ < 1/8)
    (hm : 0 < m) (hε : 0 < ε) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hr : r ^ 2 / T ≤ B * s ^ (-29 : ℝ)) (hscale : T * s / b ^ 2 ≤ 2)
    (hZ₀ : 0 ≤ Z) (hc₀ : 0 ≤ c) (hZ : Z ≤ 8 * (C * r ^ 2 * s ^ 8)) (hc : c ≤ D * s⁻¹ ^ 100) :
    ‖2 * (m*T) * (8 * Z / (b * s ^ (-δ)) ^ 3 + 2 * c / (b * s ^ (-δ))) / (ε*b)‖ ≤
      (512*m*C*B/ε + 8*m*D/ε) * s ^ (-12 : ℝ) ∧
    ‖4 * (m*T) * c / (T * s ^ (1-δ))‖ ≤ (4*m*D) * s ^ (-12 : ℝ) := by
  have hs₀ := zero_lt_one.trans_le hs
  have hclip : b/s ≤ b*s^(-δ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs (by linarith only [hδ])) hb.le
  have hc' : c ≤ D * s ^ (-12 : ℝ) := by
    refine hc.trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hs₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have he : s ^ (-29 : ℝ) * s ^ (9 : ℕ) ≤ s ^ (-12 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs₀]
    exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  constructor
  · rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ 2 * (m*T) * (8 * (8 * (C * r ^ 2 * s ^ 8)) / (b/s) ^ 3 +
            2 * c / (b/s)) / (ε*b) := by gcongr
      _ = (128*m*C/ε) * (T*s/b^2)^2 * (r^2/T) * s^9 +
          (4*m/ε) * (T*s/b^2) * c := by field_simp; ring
      _ ≤ (128*m*C/ε) * (2:ℝ)^2 * (B*s^(-29:ℝ)) * s^9 +
          (4*m/ε) * 2 * (D*s^(-12:ℝ)) := by gcongr
      _ = (512*m*C*B/ε) * (s^(-29:ℝ) * s^9) + (8*m*D/ε) * s^(-12:ℝ) := by ring
      _ ≤ _ := by rw [add_mul]; gcongr
  · have hl : 1 ≤ s^(1-δ) := Real.one_le_rpow hs (by linarith only [hδ])
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ 4 * (m*T) * (D*s^(-12:ℝ)) / (T * 1) := by gcongr
      _ = _ := by field_simp

/-- We sum the right side of the truncation probability bound at
threshold $εa_T$ and the contribution from the energy of the drift
current at threshold $Ts^{1-δ}$. -/
theorem summable_planar_current_tails {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    {C C₀ a K γ A δ m ε : ℝ} {x : ℕ}
    (hC : 1 ≤ C) (hK : 0 < K)
    (hparam : PlanarOccupationParameters plane.model S.beta x C C₀ a K)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hA : 100 < γ * (A - x))
    (hδ : 0 < δ) (hδa : δ < a) (hδ' : δ < 1 / 8) (hm : 0 < m) (hε : 0 < ε)
    (T₀ : ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ^ 2 = 1) :
    let D := plane.model
    let U := occupationCells D A
    let c (n : ℕ) := commonDriftCurrent U n (occupationCutoff D x C₀ A n)
      (pair p (occupationScale D A n • p))
    let C₂ (n : ℕ) := ∫ w, ∑ i, c n i w ^ 2 ∂commonLaw D U
    Summable (fun n : ℕ =>
      let T := (2:ℝ)^n
      let s := occupationScale D A n
      let aT := planarSpatialScale D T₀ T
      let b := aT * s ^ (-δ)
      let Z := commonResidual U n (occupationCutoff D x C₀ A n) (pair p (s • p))
      let Z₄ := (∫ w, Z 0 w ^ 4 ∂commonLaw D U) + (∫ w, Z 1 w ^ 4 ∂commonLaw D U)
      2 * (m*T) * (8 * Z₄ / b ^ 3 + 2 * C₂ n / b) / (ε*aT)) ∧
    Summable (fun n : ℕ =>
      let T := (2:ℝ)^n
      let s := occupationScale D A n
      4 * (m*T) * C₂ n / (T * s * s ^ (-δ))) := by
  intro D U c C₂
  let s := occupationScale D A
  let aT (n : ℕ) := planarSpatialScale D T₀ (2^n)
  let Z n := commonResidual U n (occupationCutoff D x C₀ A n) (pair p (s n • p))
  let Z₄ n := (∫ w, Z n 0 w ^ 4 ∂commonLaw D U) + (∫ w, Z n 1 w ^ 4 ∂commonLaw D U)
  obtain ⟨J, hJ, hbound⟩ := exists_commonDriftCurrent_bound S hS hK
  obtain ⟨B, hB, hsc⟩ := hparam hγ hγ₁ hA hδ hδa hδ' hm
  have hA₀ : 0 < A := by
    have ht := pos_of_mul_pos_right
      (show 0 < γ * (A - (x : ℝ)) by linarith only [hA]) hγ.le
    linarith only [ht, Nat.cast_nonneg (α := ℝ) x]
  have hscale := tendsto_planarSpatialScale_dyadic plane S hS P hmix T₀ hA₀
  have hsum := summable_occupationScale_neg_twelve plane S hS P hmix hA₀
  have hall : ∀ᶠ n : ℕ in atTop,
      let T := (2:ℝ)^n
      let b := aT n * s n ^ (-δ)
      ‖2 * (m*T) * (8 * Z₄ n / b ^ 3 + 2 * C₂ n / b) / (ε * aT n)‖ ≤
        (512*m*C*B/ε + 8*m*J/ε) * s n ^ (-12:ℝ) ∧
      ‖4 * (m*T) * C₂ n / (T * s n * s n ^ (-δ))‖ ≤ (4*m*J) * s n ^ (-12:ℝ) := by
    filter_upwards [hsc, hscale.eventually (lt_mem_nhds zero_lt_one),
      hscale.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))] with n hn hpos hratio
    intro T b
    obtain ⟨hT, hr, hs, _, _, hside, _, _, _, _, _, R, hleast, _, hrR, hlog, hlog',
      hsmall, _, hloc, _⟩ := hn
    have he : occupationCutoff D x C₀ A n = R := hleast.csInf_eq
    have hb : 0 < aT n := by
      have h : 0 ≤ aT n := by unfold aT; rw [planarSpatialScale, paperSpatialScale_eq]; exact Real.sqrt_nonneg _
      exact h.lt_of_ne fun hzero => by
        change 0 < T * s n / (aT n)^2 at hpos
        simp [← hzero] at hpos
    have hZ : Z₄ n ≤ 8 * (C * (occupationSide D A n : ℝ)^2 * s n ^ 8) := by
      unfold Z₄ Z
      rw [he]
      exact integral_commonResidual_fourth_sum_le U n R D (occupationSide_pos D A n) rfl
        (hloc p (by nlinarith only [hp]))
    have hc : C₂ n ≤ J * (s n)⁻¹ ^ 100 := by
      unfold C₂ c
      rw [he]
      exact hbound U n (occupationSide_pos D A n) rfl hleast.1.1 hs hr hrR hlog hlog' hsmall p hp
    have hZ₀ : 0 ≤ Z₄ n := add_nonneg
      (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)
    have hc₀ : 0 ≤ C₂ n := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hy : T * s n * s n ^ (-δ) = T * s n ^ (1-δ) := by
      rw [sub_eq_add_neg, Real.rpow_add (show 0 < s n from zero_lt_one.trans_le hs),
        Real.rpow_one, mul_assoc]
    rw [hy]
    exact current_scale_bounds (zero_lt_one.trans_le hT) hs hb hδ' hm hε hB
      (zero_lt_one.trans_le hC) hJ hside hratio hZ₀ hc₀ hZ hc
  exact ⟨Summable.of_norm_bounded_eventually_nat
      (hsum.mul_left (512*m*C*B/ε + 8*m*J/ε)) (hall.mono fun _ h => h.1),
    Summable.of_norm_bounded_eventually_nat
      (hsum.mul_left (4*m*J)) (hall.mono fun _ h => h.2)⟩

end
end SquareIce.FiniteCell.ShortInterval
