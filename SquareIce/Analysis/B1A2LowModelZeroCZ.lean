import SquareIce.Analysis.LowModelEndpoints
import SquareIce.Analysis.B1A2LowPhaseStrongOneOne
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# The literal zero low-model convolution as a two-sided CZ kernel

This file develops the lattice geometry and the numerical kernel-to-CZ bridge.
No weak-type theorem or kernel class is assumed in these constructions.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Counting measure of a product ball factors into its two coordinate counts. -/
lemma twoIndex_count_ball (x : TwoIndex) (r : ℝ) :
    (volume : Measure TwoIndex) (Metric.ball x r) =
      ∏ i, Measure.count (Metric.ball (x i) r) := by
  rw [twoIndex_volume_eq_count, ball_pi']
  rw [Measure.count_apply (by measurability), Set.encard_pi_eq_prod_encard]
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  rw [Measure.count_apply measurableSet_ball, Measure.count_apply measurableSet_ball]
  norm_cast

/-- Exact real count for an integer metric ball, in a form useful for comparisons. -/
lemma int_count_ball_toReal (x : ℤ) (r : ℝ) :
    (Measure.count (Metric.ball x r)).toReal = ((2 * ⌈r⌉ - 1).toNat : ℝ) := by
  have h := DiscreteMikhlin.count_int_ball x r
  change Measure.count (Metric.ball x r) =
    ((⌈(x : ℝ) + r⌉ - ⌊(x : ℝ) - r⌋ - 1).toNat : ℝ≥0∞) at h
  have hfloor : ⌊(x : ℝ) - r⌋ = x - ⌈r⌉ := by
    rw [show (x : ℝ) - r = (x : ℝ) + (-r) by ring, Int.floor_intCast_add]
    rw [Int.floor_neg]
    abel
  rw [h, Int.ceil_intCast_add, hfloor]
  simp only [ENNReal.toReal_natCast]
  congr 2
  omega

lemma int_count_ball_ne_top (x : ℤ) (r : ℝ) :
    Measure.count (Metric.ball x r) ≠ (∞ : ℝ≥0∞) := by
  have h := DiscreteMikhlin.count_int_ball x r
  change Measure.count (Metric.ball x r) =
    ((⌈(x : ℝ) + r⌉ - ⌊(x : ℝ) - r⌋ - 1).toNat : ℝ≥0∞) at h
  rw [h]
  exact ENNReal.natCast_ne_top _

/-- Each real coordinate-ball count lies between `r` and `3r` once `r ≥ 1`. -/
lemma dist_le_int_count_ball_toReal {x : ℤ} {r : ℝ} (hr : 0 < r) :
    r ≤ (Measure.count (Metric.ball x r)).toReal := by
  rw [int_count_ball_toReal]
  let c := ⌈r⌉
  have hc : 0 < c := Int.ceil_pos.mpr hr
  have hcr : r ≤ (c : ℝ) := Int.le_ceil r
  have hnonneg : 0 ≤ 2 * c - 1 := by omega
  have hcast : (((2 * c - 1).toNat : ℕ) : ℝ) = ((2 * c - 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnonneg
  rw [hcast]
  push_cast
  by_cases hr1 : 1 ≤ r
  · linarith
  · have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith

lemma int_count_ball_toReal_le_three_mul {x : ℤ} {r : ℝ} (hr : 1 ≤ r) :
    (Measure.count (Metric.ball x r)).toReal ≤ 3 * r := by
  rw [int_count_ball_toReal]
  let c := ⌈r⌉
  have hc : 0 < c := Int.ceil_pos.mpr (by linarith : 0 < r)
  have hcr : (c : ℝ) < r + 1 := Int.ceil_lt_add_one r
  have hnonneg : 0 ≤ 2 * c - 1 := by omega
  have hcast : (((2 * c - 1).toNat : ℕ) : ℝ) = ((2 * c - 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnonneg
  rw [hcast]
  push_cast
  linarith

/-- The coordinate count has the sharp enough doubling factor four. -/
lemma int_count_ball_two_le_four {x : ℤ} {r : ℝ} (hr : 0 < r) :
    Measure.count (Metric.ball x (2 * r)) ≤ 4 * Measure.count (Metric.ball x r) := by
  have hreal : (Measure.count (Metric.ball x (2 * r))).toReal ≤
      (4 * Measure.count (Metric.ball x r)).toReal := by
    rw [ENNReal.toReal_mul]
    simp only [ENNReal.toReal_ofNat]
    rw [int_count_ball_toReal, int_count_ball_toReal]
    let c := ⌈r⌉
    let d := ⌈2 * r⌉
    have hc : 0 < c := Int.ceil_pos.mpr hr
    have hdc : d ≤ 2 * c := by
      dsimp [c, d]
      simpa only [two_mul] using Int.ceil_add_le r r
    have hd : 0 < d := Int.ceil_pos.mpr (by linarith : 0 < 2 * r)
    have hc0 : 0 ≤ 2 * c - 1 := by omega
    have hd0 : 0 ≤ 2 * d - 1 := by omega
    have hccast : (((2 * c - 1).toNat : ℕ) : ℝ) = ((2 * c - 1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hc0
    have hdcast : (((2 * d - 1).toNat : ℕ) : ℝ) = ((2 * d - 1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hd0
    rw [hccast, hdcast]
    push_cast
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hdcR : (d : ℝ) ≤ 2 * (c : ℝ) := by exact_mod_cast hdc
    nlinarith
  have hbig : 4 * Measure.count (Metric.ball x r) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (by norm_num) (int_count_ball_ne_top x r)
  exact (ENNReal.toReal_le_toReal (int_count_ball_ne_top x (2 * r)) hbig).mp hreal

/-- The two-dimensional integer lattice with counting measure has the exact
Carleson doubling constant `defaultA 4 = 16`. -/
lemma twoIndex_count_ball_two_le_sixteen (x : TwoIndex) (r : ℝ) (hr : 0 < r) :
    (volume : Measure TwoIndex) (Metric.ball x (2 * r)) ≤
      16 * (volume : Measure TwoIndex) (Metric.ball x r) := by
  rw [twoIndex_count_ball, twoIndex_count_ball, Fin.prod_univ_two, Fin.prod_univ_two]
  calc
    Measure.count (Metric.ball (x 0) (2 * r)) * Measure.count (Metric.ball (x 1) (2 * r)) ≤
        (4 * Measure.count (Metric.ball (x 0) r)) *
          (4 * Measure.count (Metric.ball (x 1) r)) := by
      exact mul_le_mul (int_count_ball_two_le_four (x := x 0) hr)
        (int_count_ball_two_le_four (x := x 1) hr) (by positivity) (by positivity)
    _ = 16 * (Measure.count (Metric.ball (x 0) r) * Measure.count (Metric.ball (x 1) r)) := by
      ring

instance twoIndexCountIsDoubling : Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4) where
  measure_ball_two_le_same x r := by
    by_cases hr : 0 < r
    · exact twoIndex_count_ball_two_le_sixteen x r hr
    · have hr' : r ≤ 0 := le_of_not_gt hr
      have h2r : 2 * r ≤ 0 := by linarith
      rw [Metric.ball_eq_empty.mpr hr', Metric.ball_eq_empty.mpr h2r]
      simp

lemma twoIndex_realVol_le_nine_dist_sq {x y : TwoIndex} (hxy : x ≠ y) :
    Real.vol x y ≤ 9 * dist x y ^ 2 := by
  have hr : 1 ≤ dist x y := one_le_twoIndex_dist hxy
  have hr0 : 0 < dist x y := by linarith
  rw [Real.vol_def, vol, twoIndex_count_ball, ENNReal.toReal_prod, Fin.prod_univ_two]
  have h0 := int_count_ball_toReal_le_three_mul (x := x 0) (r := dist x y) hr
  have h1 := int_count_ball_toReal_le_three_mul (x := x 1) (r := dist x y) hr
  calc
    (Measure.count (Metric.ball (x 0) (dist x y))).toReal *
        (Measure.count (Metric.ball (x 1) (dist x y))).toReal ≤
      (3 * dist x y) * (3 * dist x y) :=
        mul_le_mul h0 h1 (by positivity) (by positivity)
    _ = 9 * dist x y ^ 2 := by ring

lemma twoIndex_realVol_pos {x y : TwoIndex} (hxy : x ≠ y) : 0 < Real.vol x y := by
  have hr : 0 < dist x y := dist_pos.mpr hxy
  rw [Real.vol_def, vol, twoIndex_count_ball, ENNReal.toReal_prod, Fin.prod_univ_two]
  have h0 := dist_le_int_count_ball_toReal (x := x 0) hr
  have h1 := dist_le_int_count_ball_toReal (x := x 1) hr
  have h0p : 0 < (Measure.count (Metric.ball (x 0) (dist x y))).toReal := hr.trans_le h0
  have h1p : 0 < (Measure.count (Metric.ball (x 1) (dist x y))).toReal := hr.trans_le h1
  positivity

/-- Numerical off-diagonal decay supplies Carleson's fixed size estimate. -/
theorem norm_convolutionCZKernel_le_cK_div_vol_of_decay
    (K : TwoIndex → ℂ) {A : ℝ} (hA : 0 ≤ A) (hAcap : 9 * A ≤ (C_K 4 : ℝ))
    (hK : ∀ n ≠ 0, ‖K n‖ * dist n 0 ^ 2 ≤ A) (x y : TwoIndex) :
    ‖convolutionCZKernel K x y‖ ≤ C_K 4 / Real.vol x y := by
  by_cases hxy : x = y
  · subst y
    rw [convolutionCZKernel_eq_zero_of_eq, norm_zero]
    exact div_nonneg NNReal.zero_le_coe measureReal_nonneg
  have hn : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hr : dist (x - y) 0 = dist x y := by
    rw [dist_eq_norm, sub_zero, ← dist_eq_norm]
  have hKxy := hK (x - y) hn
  rw [hr] at hKxy
  have hVpos := twoIndex_realVol_pos hxy
  have hV := twoIndex_realVol_le_nine_dist_sq hxy
  rw [convolutionCZKernel_of_ne K hxy, le_div_iff₀ hVpos]
  calc
    ‖K (x - y)‖ * Real.vol x y ≤ ‖K (x - y)‖ * (9 * dist x y ^ 2) :=
      mul_le_mul_of_nonneg_left hV (norm_nonneg _)
    _ = 9 * (‖K (x - y)‖ * dist x y ^ 2) := by ring
    _ ≤ 9 * A := mul_le_mul_of_nonneg_left hKxy (by norm_num)
    _ ≤ (C_K 4 : ℝ) := hAcap


/-- The algebraic comparison from cubic decay to the Carleson Hölder right side. -/
lemma cubic_decay_le_quarter_holder {N d r V A C : ℝ}
    (hA : 0 ≤ A) (hAcap : 9 * A ≤ C) (hr : 0 < r) (hVpos : 0 < V)
    (hV : V ≤ 9 * r ^ 2) (hd : 0 ≤ d) (hdr : 2 * d ≤ r)
    (hN : N * r ^ 3 ≤ A * d) :
    N ≤ (d / r) ^ ((4 : ℝ)⁻¹) * (C / V) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  have hmain : N ≤ A * d / r ^ 3 := (le_div_iff₀ hr3).2 hN
  have hq0 : 0 ≤ d / r := div_nonneg hd hr.le
  have hq1 : d / r ≤ 1 := by
    apply (div_le_iff₀ hr).2
    linarith
  have hself : d / r ≤ (d / r) ^ ((4 : ℝ)⁻¹) :=
    Real.self_le_rpow_of_le_one hq0 hq1 (by norm_num)
  have hfactor : A / r ^ 2 ≤ C / V := by
    apply (div_le_div_iff₀ hr2 hVpos).2
    calc
      A * V ≤ A * (9 * r ^ 2) := mul_le_mul_of_nonneg_left hV hA
      _ = (9 * A) * r ^ 2 := by ring
      _ ≤ C * r ^ 2 := mul_le_mul_of_nonneg_right hAcap hr2.le
  calc
    N ≤ A * d / r ^ 3 := hmain
    _ = (d / r) * (A / r ^ 2) := by field_simp [hr.ne']
    _ ≤ (d / r) ^ ((4 : ℝ)⁻¹) * (A / r ^ 2) :=
      mul_le_mul_of_nonneg_right hself (by positivity)
    _ ≤ (d / r) ^ ((4 : ℝ)⁻¹) * (C / V) :=
      mul_le_mul_of_nonneg_left hfactor (Real.rpow_nonneg hq0 _)

/-- Uniform cubic Lipschitz decay gives the right-variable Carleson estimate. -/
theorem norm_convolutionCZKernel_sub_le_of_cubic_decay
    (K : TwoIndex → ℂ) {A : ℝ} (hA : 0 ≤ A) (hAcap : 9 * A ≤ (C_K 4 : ℝ))
    (hK : ∀ {n n' : TwoIndex}, n ≠ 0 → n' ≠ 0 →
      2 * dist n n' ≤ dist n 0 →
      ‖K n - K n'‖ * dist n 0 ^ 3 ≤ A * dist n n')
    {x y y' : TwoIndex} (h : 2 * dist y y' ≤ dist x y) :
    ‖convolutionCZKernel K x y - convolutionCZKernel K x y'‖ ≤
      (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) * (C_K 4 / Real.vol x y) := by
  by_cases hxy : x = y
  · subst x
    simp only [dist_self] at h
    have hd : dist y y' = 0 := by
      nlinarith [(dist_nonneg : (0 : ℝ) ≤ dist y y')]
    have hyy' : y = y' := dist_eq_zero.mp hd
    subst y'
    rw [sub_self, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (div_nonneg NNReal.zero_le_coe measureReal_nonneg)
  have hxy' : x ≠ y' := by
    intro hxy'
    subst y'
    rw [dist_comm y x] at h
    have hzero : dist x y = 0 := by
      nlinarith [(dist_nonneg : (0 : ℝ) ≤ dist x y)]
    exact hxy (dist_eq_zero.mp hzero)
  have hn : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hn' : x - y' ≠ 0 := sub_ne_zero.mpr hxy'
  have hdist : dist (x - y) (x - y') = dist y y' := dist_sub_left x y y'
  have hr : dist (x - y) 0 = dist x y := by
    rw [dist_eq_norm, sub_zero, ← dist_eq_norm]
  have hh : 2 * dist (x - y) (x - y') ≤ dist (x - y) 0 := by
    rw [hdist, hr]
    exact h
  have hb := hK hn hn' hh
  rw [hdist, hr] at hb
  have heq := cubic_decay_le_quarter_holder hA hAcap (dist_pos.mpr hxy)
    (twoIndex_realVol_pos hxy) (twoIndex_realVol_le_nine_dist_sq hxy)
    (dist_nonneg : 0 ≤ dist y y') h hb
  rw [convolutionCZKernel_of_ne K hxy, convolutionCZKernel_of_ne K hxy']
  exact heq

/-- The same numerical hypothesis gives the left-variable estimate; no parity
or reciprocity of the coefficients is used. -/
theorem norm_convolutionCZKernel_left_sub_le_of_cubic_decay
    (K : TwoIndex → ℂ) {A : ℝ} (hA : 0 ≤ A) (hAcap : 9 * A ≤ (C_K 4 : ℝ))
    (hK : ∀ {n n' : TwoIndex}, n ≠ 0 → n' ≠ 0 →
      2 * dist n n' ≤ dist n 0 →
      ‖K n - K n'‖ * dist n 0 ^ 3 ≤ A * dist n n')
    {x x' y : TwoIndex} (h : 2 * dist x x' ≤ dist x y) :
    ‖convolutionCZKernel K x y - convolutionCZKernel K x' y‖ ≤
      (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) * (C_K 4 / Real.vol x y) := by
  by_cases hxy : x = y
  · subst y
    simp only [dist_self] at h
    have hd : dist x x' = 0 := by
      nlinarith [(dist_nonneg : (0 : ℝ) ≤ dist x x')]
    have hxx' : x = x' := dist_eq_zero.mp hd
    subst x'
    rw [sub_self, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (div_nonneg NNReal.zero_le_coe measureReal_nonneg)
  have hx'y : x' ≠ y := by
    intro hx'y
    subst x'
    have hzero : dist x y = 0 := by
      nlinarith [(dist_nonneg : (0 : ℝ) ≤ dist x y)]
    exact hxy (dist_eq_zero.mp hzero)
  have hn : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hn' : x' - y ≠ 0 := sub_ne_zero.mpr hx'y
  have hdist : dist (x - y) (x' - y) = dist x x' := dist_sub_right x x' y
  have hr : dist (x - y) 0 = dist x y := by
    rw [dist_eq_norm, sub_zero, ← dist_eq_norm]
  have hh : 2 * dist (x - y) (x' - y) ≤ dist (x - y) 0 := by
    rw [hdist, hr]
    exact h
  have hb := hK hn hn' hh
  rw [hdist, hr] at hb
  have heq := cubic_decay_le_quarter_holder hA hAcap (dist_pos.mpr hxy)
    (twoIndex_realVol_pos hxy) (twoIndex_realVol_le_nine_dist_sq hxy)
    (dist_nonneg : 0 ≤ dist x x') h hb
  rw [convolutionCZKernel_of_ne K hxy, convolutionCZKernel_of_ne K hx'y]
  exact heq

/-- Package both numerical decay laws as the literal Carleson kernel class. -/
theorem isTwoSidedKernel_convolutionCZKernel_of_decay
    (K : TwoIndex → ℂ) {A B : ℝ}
    (hA : 0 ≤ A) (hAcap : 9 * A ≤ (C_K 4 : ℝ))
    (hB : 0 ≤ B) (hBcap : 9 * B ≤ (C_K 4 : ℝ))
    (hsize : ∀ n ≠ 0, ‖K n‖ * dist n 0 ^ 2 ≤ A)
    (hlip : ∀ {n n' : TwoIndex}, n ≠ 0 → n' ≠ 0 →
      2 * dist n n' ≤ dist n 0 →
      ‖K n - K n'‖ * dist n 0 ^ 3 ≤ B * dist n n') :
    IsTwoSidedKernel 4 (convolutionCZKernel K) where
  measurable_K := measurable_of_countable _
  norm_K_le_vol_inv := norm_convolutionCZKernel_le_cK_div_vol_of_decay K hA hAcap hsize
  norm_K_sub_le := norm_convolutionCZKernel_sub_le_of_cubic_decay K hB hBcap hlip
  enorm_K_sub_le' {x x' y} h := by
    simp_rw [← ofReal_norm, ← ofReal_vol, ← ENNReal.ofReal_coe_nnreal, edist_dist]
    calc
      _ ≤ ENNReal.ofReal ((dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) *
          (C_K 4 / Real.vol x y)) := by
        gcongr
        exact norm_convolutionCZKernel_left_sub_le_of_cubic_decay K hB hBcap hlip h
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul']
        swap
        · exact div_nonneg NNReal.zero_le_coe measureReal_nonneg
        gcongr
        · rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_div_le (by positivity)) (by norm_num)
        · exact ENNReal.ofReal_div_le measureReal_nonneg


/-- The cutoff is literally one on a full two-dimensional neighborhood of zero. -/
lemma b1A2LowCutoff_eventually_one :
    Function.uncurry b1A2LowCutoff =ᶠ[𝓝 ((0, 0) : ℝ × ℝ)] fun _ => 1 := by
  have hc : Continuous (Function.uncurry b1A2LowCutoffRho) :=
    contDiff_b1A2LowCutoffRho.continuous
  have hev : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
      Function.uncurry b1A2LowCutoffRho p < (1 / 16 : ℝ) := by
    apply (tendsto_order.1 hc.continuousAt).2
    norm_num [b1A2LowCutoffRho]
  filter_upwards [hev] with p hp
  change (b1A2LowCutoffReal p.1 p.2 : ℂ) = 1
  rw [b1A2LowCutoffReal_eq_one hp.le]
  simp

/-- On the horizontal section through zero, the literal low model is locally
exactly twice the local Riesz factor. -/
lemma b1A2LowModelZero_section_eventually (μ : ℝ) :
    (fun x => b1A2LowModelZero μ x 0) =ᶠ[𝓝 (0 : ℝ)]
      (fun x => 2 * b1A2LocalRiesz μ x 0) := by
  have ht : Tendsto (fun x : ℝ => (x, 0)) (𝓝 0) (𝓝 ((0, 0) : ℝ × ℝ)) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually b1A2LowCutoff_eventually_one] with x hx
  change b1A2LowCutoff x 0 = 1 at hx
  simp [b1A2LowModelZero, hx]

lemma iteratedDeriv_two_eq_of_hasDerivAt {f f' : ℝ → ℂ} {f'' : ℂ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : HasDerivAt f' f'' 0) :
    iteratedDeriv 2 f 0 = f'' := by
  have heq : deriv f = f' := funext fun x => (hf x).deriv
  rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, heq]
  exact hf'.deriv

/-- Exact blow-up of the local Riesz second derivative at the integer frequency. -/
lemma b1A2LocalRieszRealDxx_zero {μ : ℝ} (hμ : 0 < μ) :
    b1A2LocalRieszRealDxx μ 0 0 = 2 * (2 * Real.pi) ^ 2 / μ := by
  unfold b1A2LocalRieszRealDxx b1A2LocalDenominator b1A2LocalSine
  norm_num [Real.sin_zero, Real.cos_zero, hμ.ne']
  field_simp [hμ.ne']

lemma b1A2LocalRieszDxx_zero {μ : ℝ} (hμ : 0 < μ) :
    b1A2LocalRieszDxx μ 0 0 = (2 * (2 * Real.pi) ^ 2 / μ : ℝ) := by
  rw [b1A2LocalRieszDxx, b1A2LocalRieszRealDxx_zero hμ]

/-- The literal zero model has the same second section derivative blow-up; the
cutoff contributes no derivative near the integer frequency. -/
lemma iteratedDeriv_two_b1A2LowModelZero_section_zero {μ : ℝ} (hμ : 0 < μ) :
    iteratedDeriv 2 (fun x => b1A2LowModelZero μ x 0) 0 =
      (4 * (2 * Real.pi) ^ 2 / μ : ℝ) := by
  rw [(b1A2LowModelZero_section_eventually μ).iteratedDeriv 2 |>.eq_of_nhds]
  rw [iteratedDeriv_two_eq_of_hasDerivAt
    (f := fun x => 2 * b1A2LocalRiesz μ x 0)
    (f' := fun x => 2 * b1A2LocalRieszDx μ x 0)
    (f'' := (2 * b1A2LocalRieszDxx μ 0 0 : ℂ))
    (fun x => (hasDerivAt_b1A2LocalRieszReal_x hμ x 0).ofReal_comp.const_mul 2)
    ((hasDerivAt_b1A2LocalRieszRealDxx hμ 0 0).ofReal_comp.const_mul 2)]
  rw [b1A2LocalRieszDxx_zero hμ]
  push_cast
  ring

lemma partialXX_apply_eq_iteratedDeriv_two {m : ℝ → ℝ → ℂ}
    (hm : ContDiff ℝ ∞ (Function.uncurry m)) (x y : ℝ) :
    partialX (partialX m) x y = iteratedDeriv 2 (fun t => m t y) x := by
  have hmx : Differentiable ℝ (Function.uncurry (partialX m)) :=
    (contDiff_partialX hm).differentiable (by simp)
  rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero]
  rw [partialX_eq_deriv hmx]
  have hfirst := partialX_eq_deriv (hm.differentiable (by simp)) (y := y)
  exact congrFun (congrArg deriv (funext hfirst)) x

/-- The exact second partial used by `PeriodicMixedSecondOrder` is already
unbounded uniformly in mass for the literal cutoff model. -/
lemma partialXX_b1A2LowModelZero_zero {μ : ℝ} (hμ : 0 < μ) :
    partialX (partialX (b1A2LowModelZero μ)) 0 0 =
      (4 * (2 * Real.pi) ^ 2 / μ : ℝ) := by
  rw [partialXX_apply_eq_iteratedDeriv_two (smoothPeriodicLow_b1A2LowModelZero hμ).smooth]
  exact iteratedDeriv_two_b1A2LowModelZero_section_zero hμ

/-- In particular, the unweighted second-derivative input used by
`SecondOrderL1` cannot be mass-independent for the local Riesz singularity.
This rules out only that regular-kernel argument; it is not a counterexample to
CZ boundedness itself. -/
theorem no_mass_independent_b1A2LocalRieszDxx_sup_bound :
    ¬ ∃ C : ℝ, ∀ μ > 0, ∀ x y, ‖b1A2LocalRieszDxx μ x y‖ ≤ C := by
  rintro ⟨C, hC⟩
  let μ : ℝ := (2 * Real.pi) ^ 2 / (|C| + 1)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have h := hC μ hμ 0 0
  rw [b1A2LocalRieszDxx_zero hμ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by dsimp [μ]; positivity)] at h
  have heq : 2 * (2 * Real.pi) ^ 2 / μ = 2 * (|C| + 1) := by
    dsimp [μ]
    have hp : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    have hC1 : |C| + 1 ≠ 0 := by positivity
    field_simp [hp, hC1]
  rw [heq] at h
  nlinarith [le_abs_self C, abs_nonneg C]


/-- Consequently the actual zero low model does not satisfy the unweighted
second-order sup hypothesis with any constant independent of mass. -/
theorem no_mass_independent_b1A2LowModelZero_second_derivative_sup_bound :
    ¬ ∃ C : ℝ, ∀ μ > 0, ∀ x y,
      ‖partialX (partialX (b1A2LowModelZero μ)) x y‖ ≤ C := by
  rintro ⟨C, hC⟩
  let μ : ℝ := 4 * (2 * Real.pi) ^ 2 / (|C| + 1)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have h := hC μ hμ 0 0
  rw [partialXX_b1A2LowModelZero_zero hμ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by dsimp [μ]; positivity)] at h
  have heq : 4 * (2 * Real.pi) ^ 2 / μ = |C| + 1 := by
    dsimp [μ]
    have hp : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    have hC1 : |C| + 1 ≠ 0 := by positivity
    field_simp [hp, hC1]
  rw [heq] at h
  nlinarith [le_abs_self C, abs_nonneg C]

end
end SquareIce.MassiveMultiplier
