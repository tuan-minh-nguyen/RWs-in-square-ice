import SquareIce.Analysis.MassiveResponse.MassiveScales

/-! # Comparing the cell scale with the transverse energy at the side length -/

set_option autoImplicit false
set_option maxHeartbeats 700000

open Filter Set
open scoped Topology
open SquareIce.ComponentBandBridge

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem rate_error_le {r R u w W K H ε : ℝ} (x : ℕ)
    (hK : 0 < K) (hH : 0 < H) (hu : 1 ≤ u) (hR : 0 < R / r)
    (hhi : R / r ≤ K * u ^ x)
    (hinc : |W - w| ≤ H * (1 + Real.log (R / r)))
    (hid : |u ^ 2 - W| ≤ K * u ^ (7 / 4 : ℝ))
    (hε : (K + H * (1 + K + x)) * u ^ (-(1 / 4) : ℝ) ≤ ε)
    (hsmall : ε ≤ 1 / 2) :
    0 < w ∧ |Real.sqrt w - u| ≤ ε * u := by
  have hup := zero_lt_one.trans_le hu
  have hl := Real.log_le_log hR hhi
  rw [Real.log_mul hK.ne' (by positivity), Real.log_pow] at hl
  have hl' : 1 + Real.log (R / r) ≤ (1 + K + x) * u ^ (7 / 4 : ℝ) := by
    have hv : u ≤ u ^ (7 / 4 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hu (by norm_num : (1 : ℝ) ≤ 7 / 4)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1 + K + x))
    linarith only [hl, hu, Real.log_le_sub_one_of_pos hK, mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos hup) (Nat.cast_nonneg x), le_mul_of_one_le_right hK.le hu,
      (Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
  have hdiff : |u ^ 2 - w| ≤ ε * u ^ 2 := by
    calc
      _ ≤ |u ^ 2 - W| + |W - w| := abs_sub_le _ _ _
      _ ≤ K * u ^ (7 / 4 : ℝ) + H * ((1 + K + x) * u ^ (7 / 4 : ℝ)) :=
        add_le_add hid (hinc.trans (mul_le_mul_of_nonneg_left hl' hH.le))
      _ = (K + H * (1 + K + x)) * u ^ (-(1 / 4) : ℝ) * u ^ 2 := by
        rw [mul_assoc, ← Real.rpow_two u, ← Real.rpow_add hup,
          show (-(1 / 4) + 2 : ℝ) = 7 / 4 by norm_num]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hε (sq_nonneg _)
  have hw : 0 < w := by
    linarith only [(abs_le.mp hdiff).2, mul_le_mul_of_nonneg_right hsmall (sq_nonneg u),
      pow_pos hup 2]
  refine ⟨hw, le_of_mul_le_mul_right ?_ hup⟩
  calc
    _ ≤ |Real.sqrt w - u| * (Real.sqrt w + u) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)
    _ = |u ^ 2 - w| := by
      rw [← abs_of_pos (by positivity : 0 < Real.sqrt w + u), ← abs_mul, mul_comm, ← sq_sub_sq,
        Real.sq_sqrt hw.le, abs_sub_comm]
    _ ≤ ε * u ^ 2 := hdiff
    _ = _ := by ring

private theorem rate_rpow_le {r K u : ℝ} (hr : 1 < r) (hK : 0 < K)
    (hu : K⁻¹ * Real.sqrt (Real.log r) ≤ u) :
    u ^ (-(1 / 4) : ℝ) ≤ (K⁻¹) ^ (-(1 / 4) : ℝ) * Real.log r ^ (-(1 / 8) : ℝ) := by
  have hl := Real.log_pos hr
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hu (by norm_num : (-(1/4) : ℝ) ≤ 0)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hl.le]
  norm_num

private theorem log_rate_le {ν s u : ℝ} (hν : 1 ≤ ν) (hs : 1 ≤ s) (hu : u ≤ 2 * s) (hu' : 1 ≤ u) :
    Real.log s / (ν * s) ≤ 4 * u ^ (-(1 / 4) : ℝ) := by
  have hs₀ := zero_lt_one.trans_le hs
  have hu₀ := zero_lt_one.trans_le hu'
  have hlog : Real.log s ≤ 2 * Real.sqrt s := by
    rw [Real.sqrt_eq_rpow]
    linarith only [Real.log_le_rpow_div hs₀.le (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    _ ≤ 2 * Real.sqrt s / s := div_le_div₀ (by positivity) hlog hs₀
      (le_mul_of_one_le_left hs₀.le hν)
    _ = 2 / Real.sqrt s := by
      have : 0 < Real.sqrt s := by positivity
      field_simp
      rw [Real.sq_sqrt hs₀.le]
    _ ≤ 4 / Real.sqrt u := by
      have h : Real.sqrt u ≤ 2 * Real.sqrt s := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt hs₀.le]
        linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [h]
    _ = 4 * u ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg hu₀.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hu' (by norm_num)) (by norm_num)

private theorem eventually_rate_small {K B T : ℝ} (hK : 0 < K) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, let r : ℕ := 3 ^ k
      1 < (r : ℝ) ∧ 2 * max T (Real.exp 1) ≤ K⁻¹ * Real.sqrt (Real.log r) ∧
      B * Real.log r ^ (-(1 / 8) : ℝ) ≤ 1 / 20 := by
  have ht : Tendsto (fun k : ℕ => (((3 : ℕ) ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)
  have hl := Real.tendsto_log_atTop.comp ht
  have hε := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hl).const_mul B
  rw [mul_zero] at hε
  apply eventually_atTop.1
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    hl.eventually (eventually_ge_atTop ((2 * max T (Real.exp 1) * K) ^ 2)),
    hε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))] with k hr h hsmall
  refine ⟨hr, ?_, hsmall⟩
  rw [inv_mul_eq_div, le_div_iff₀ hK]
  exact Real.le_sqrt_of_sq_le h

private theorem rate_cutoff_bounds {u s v K y : ℝ} {x : ℕ} (hx : 1 ≤ x) (hK : 0 < K)
    (hu : 0 < u) (hl : u ≤ 2 * s) (hh : s ≤ 2 * u)
    (hv : K⁻¹ * v ≤ u) (hlo : K⁻¹ * u ^ x ≤ y) (hhi : y ≤ K * u ^ x) :
    let J := (1 + K) * 2 ^ x
    J⁻¹ * v ≤ s ∧ J⁻¹ * s ^ x ≤ y ∧ y ≤ J * s ^ x := by
  intro J
  have hs : 0 < s := by linarith
  have hpow : (2 : ℝ) ≤ 2 ^ x := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hx
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hy : 0 < y := lt_of_lt_of_le (by positivity) hlo
  rw [inv_mul_eq_div, div_le_iff₀ hK] at hv hlo
  rw [inv_mul_eq_div, div_le_iff₀ hJ, inv_mul_eq_div, div_le_iff₀ hJ]
  have hJ' : 2 * K ≤ J := by
    dsimp only [J]
    nlinarith only [hpow, hK]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hv, mul_le_mul_of_nonneg_right hl hK.le, mul_le_mul_of_nonneg_left hJ' hs.le]
  · calc
      _ ≤ (2 * u) ^ x := pow_le_pow_left₀ hs.le hh _
      _ = 2 ^ x * u ^ x := mul_pow _ _ _
      _ ≤ 2 ^ x * (y * K) := mul_le_mul_of_nonneg_left hlo (by positivity)
      _ ≤ y * J := by dsimp only [J]; linarith only [show 0 ≤ y * 2 ^ x by positivity]
  · calc
      _ ≤ K * u ^ x := hhi
      _ ≤ K * (2 * s) ^ x := by gcongr
      _ ≤ J * s ^ x := by
        rw [mul_pow]
        dsimp only [J]
        linarith only [show (0 : ℝ) ≤ 2 ^ x * s ^ x by positivity]

/-- The least dyadic integer above a positive threshold is within a factor
of two once the threshold is at least one. -/
theorem exists_least_rate_cutoff (v : ℝ) :
    ∃ m : ℕ, IsLeast {j : ℕ | v ≤ (2 : ℝ) ^ j} m ∧
      (1 ≤ v → (2 : ℝ) ^ m ≤ 2 * v) := by
  classical
  have h : ∃ j : ℕ, v ≤ (2 : ℝ) ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt v (by norm_num : (1 : ℝ) < 2)
    exact ⟨j, hj.le⟩
  refine ⟨Nat.find h, ⟨Nat.find_spec h, fun _ hj => Nat.find_min' h hj⟩, ?_⟩
  intro hv
  cases he : Nat.find h with
  | zero => rw [pow_zero]; linarith
  | succ m =>
    have hm := lt_of_not_ge (Nat.find_min h (show m < Nat.find h by omega))
    rw [pow_succ]
    linarith

private theorem rate_band_count {s R L J : ℝ} (hR : 1 ≤ R) (hRL : R ≤ L)
    (hL : L ≤ 2 * (J ^ 2 * R)) (hs : Real.exp 1 ≤ s) :
    (BandMoments.bandJ R L : ℝ) ≤ (3 + (2 * J ^ 2) / Real.log 2) * Real.log s := by
  have hRp := zero_lt_one.trans_le hR
  have hr := (one_le_div hRp).2 hRL
  have hpos := zero_lt_one.trans_le hr
  have hs' := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hs)).2 hs
  have hceil := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hr)
  have hrat : L / R ≤ 2 * J ^ 2 := (div_le_iff₀ hRp).2 (by linarith only [hL])
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hb : Real.logb 2 (L / R) ≤ (2 * J ^ 2) / Real.log 2 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right ((Real.log_le_sub_one_of_pos hpos).trans
      (by linarith only [hrat])) h₂.le
  apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ 3 + (2 * J ^ 2) / Real.log 2) hs')
  unfold BandMoments.bandJ
  push_cast
  linarith only [hb, hceil]

/-- We choose the exponent and cutoff constant independently of the rate.
The comparison uses the transverse energy at the side length, even when
the cutoff from the iteration depends on the rate. -/
theorem exists_planar_rate_scales {K H a : ℝ} (hK : 0 < K) (hH : 0 < H)
    (ha : 0 < a) (T : ℝ) (x : ℕ) (hx : a + 1 ≤ (x : ℝ)) :
    ∃ J C₀ C₁ : ℝ, 1 ≤ J ∧ 0 < C₀ ∧ 0 < C₁ ∧
    ∀ G : ℝ, 0 < G → ∃ B > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let r : ℕ := 3 ^ k
      let ε := B * Real.log r ^ (-(1 / 8) : ℝ)
      0 < ε ∧ ε ≤ 1 / 20 ∧
      ∀ {n : ℕ} {u d ν w W : ℝ},
        let R := (2 : ℝ) ^ n
        let s := Real.sqrt w
        1 ≤ ν → ν ≤ T →
        K⁻¹ * Real.sqrt (Real.log r) ≤ u →
        K⁻¹ * u ^ x ≤ R / r → R / r ≤ K * u ^ x →
        d ≤ K * u ^ (-(1 / 2) : ℝ) →
        |u ^ 2 - W| ≤ K * u ^ (7 / 4 : ℝ) →
        (1 ≤ (r : ℝ) → (r : ℝ) ≤ R → |W - w| ≤ H * (1 + Real.log (R / r))) →
        0 < w ∧ ν ≤ s ∧ Real.exp 1 ≤ s ∧ |s - u| ≤ ε * u ∧ d ≤ ε ∧
        G * (Real.log s / (ν * s)) ≤ ε ∧ 1 ≤ R ∧
        1 + Real.log (2 + R) ≤ C₀ * s ^ 2 ∧
        4 ≤ (r : ℝ) ∧ (r : ℝ) ≤ R / 16 ∧
        5 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ C₀ * s ^ 2 ∧
        (r : ℝ) / R ≤ 10 * s ^ (-a) ∧ R ≤ J * r * s ^ x ∧
        ∀ L : ℝ, J * r * s ^ x ≤ L → L ≤ 2 * (J * r * s ^ x) →
          (BandMoments.bandJ R L : ℝ) ≤ C₁ * Real.log s := by
  have hx₁ : 1 ≤ x := by exact_mod_cast (show (1 : ℝ) ≤ x by linarith)
  let J := (1 + K) * 2 ^ x
  have hJ : 1 ≤ J := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  have hJ₀ := zero_lt_one.trans_le hJ
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨C₀, hC₀, i, hi⟩ := exists_planar_massive_scale_bounds hJ₀ ha x hx
  refine ⟨J, C₀, 3 + (2 * J ^ 2) / Real.log 2, hJ, hC₀, by positivity, ?_⟩
  intro G hG
  let A := K + H * (1 + K + x)
  let B := (A + 4 * G) * (K⁻¹) ^ (-(1 / 4) : ℝ)
  have hA : K ≤ A := le_add_of_nonneg_right (by positivity)
  have hA₀ := hK.trans_le hA
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨j, hj⟩ := eventually_rate_small (T := max K T) (B := B) hK
  refine ⟨B, hB, max i j, ?_⟩
  intro k hk r ε
  obtain ⟨hr, hlow, hsmall⟩ := hj k ((le_max_right _ _).trans hk)
  change 1 < (r : ℝ) at hr
  change ε ≤ 1 / 20 at hsmall
  have hlog := Real.log_pos hr
  refine ⟨by dsimp only [ε]; positivity, hsmall, ?_⟩
  intro n u d ν w W R s hν hT hu hlo hhi hd hid hinc
  have hu₂ : 2 * max (max K T) (Real.exp 1) ≤ u := hlow.trans hu
  have hm := (le_max_left _ _).trans (show max (max K T) (Real.exp 1) ≤ u / 2 by linarith)
  have hKe : K ≤ u / 2 := (le_max_left _ _).trans hm
  have hTe : T ≤ u / 2 := (le_max_right _ _).trans hm
  have he : Real.exp 1 ≤ u / 2 := (le_max_right (max K T) _).trans (by linarith only [hu₂])
  have hu₁ : 1 ≤ u := by linarith only [hν, hT, hTe]
  have hup := zero_lt_one.trans_le hu₁
  have hrp := zero_lt_one.trans hr
  have hrR : (r : ℝ) ≤ R := by
    apply (one_le_div hrp).mp
    refine le_trans ?_ hlo
    rw [inv_mul_eq_div, one_le_div hK]
    exact (show K ≤ u by linarith).trans (le_self_pow₀ hu₁ (by omega))
  have hδ : (A + 4 * G) * u ^ (-(1 / 4) : ℝ) ≤ ε := by
    unfold ε B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (rate_rpow_le hr hK hu) (by positivity)
  have hδ₀ : A * u ^ (-(1 / 4) : ℝ) ≤ ε :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ 4 * G))
      (by positivity : 0 ≤ u ^ (-(1 / 4) : ℝ))).trans hδ
  obtain ⟨hw, hu'⟩ := rate_error_le x hK hH hu₁ (zero_lt_one.trans_le
    ((one_le_div hrp).mpr hrR)) hhi (hinc hr.le hrR) hid hδ₀ (by linarith only [hsmall])
  change |s - u| ≤ ε * u at hu'
  have hsmall' := mul_le_mul_of_nonneg_right hsmall hup.le
  have hl : u ≤ 2 * s := by linarith only [(abs_le.mp hu').1, hsmall', hup]
  have hh : s ≤ 2 * u := by linarith only [(abs_le.mp hu').2, hsmall', hup]
  have hνs : ν ≤ s := by linarith only [hT, hTe, hl]
  have hes : Real.exp 1 ≤ s := by linarith only [he, hl]
  obtain ⟨hs, hlo', hhi'⟩ := rate_cutoff_bounds hx₁ hK hup hl hh hu hlo hhi
  obtain ⟨_, _, hR, hLR, hb⟩ := hi k ((le_max_left _ _).trans hk) (n := n)
    (d := 0) hs hlo' hhi' (by positivity)
  obtain ⟨hr₄, hr₁₆, hrlog, hratio⟩ := hb r le_rfl (Nat.le_succ _)
  have htarget : R ≤ J * r * s ^ x := by
    rw [div_le_iff₀ hrp] at hhi'
    exact hhi'.trans_eq (by ring)
  refine ⟨hw, hνs, hes, hu', ?_, ?_, hR, hLR, hr₄, hr₁₆, hrlog, hratio, htarget, ?_⟩
  · exact hd.trans ((mul_le_mul hA (Real.rpow_le_rpow_of_exponent_le hu₁
      (by norm_num : (-(1 / 2) : ℝ) ≤ -(1 / 4))) (by positivity) hA₀.le).trans hδ₀)
  · refine (mul_le_mul_of_nonneg_left (log_rate_le hν (hν.trans hνs) hl hu₁) hG.le).trans ?_
    linarith only [hδ, mul_nonneg hA₀.le (show 0 ≤ u ^ (-(1 / 4) : ℝ) by positivity)]
  · intro L hL hL'
    refine rate_band_count (J := J) hR (htarget.trans hL) ?_ hes
    apply hL'.trans
    rw [inv_mul_eq_div, div_le_div_iff₀ hJ₀ hrp] at hlo'
    linarith only [mul_le_mul_of_nonneg_left hlo' hJ₀.le]

end
end SquareIce.FiniteCell.ShortInterval
