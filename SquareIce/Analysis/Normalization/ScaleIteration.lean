import SquareIce.Analysis.Normalization.ScaleIdentification

/-! # Iterating the planar comparisons at every triadic scale -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace SquareIce.FiniteCell.ScaleIteration

open Real

noncomputable section

/-- The two comparison constants controlling the leading growth are fixed
before the range constants. At an intermediate side we compare with the
last completed iteration whose logarithmic distance to that side is at
least `H * log v + log (5/2)`. Thus a single long comparison suffices
throughout the interpolation. -/
theorem exists_uniform_scale_iteration {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (P : ℕ → ℝ) {G : ℝ} (hG : 0 < G)
    (hP : ∀ {n m : ℕ}, 0 ≤ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) →
      |P m - P n| ≤ G * (1 + log ((2 : ℝ) ^ m / (2 : ℝ) ^ n))) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
    ∀ (x M : ℕ), 1 ≤ M →
    ∀ {K θ d₀ S E H S' I : ℝ}, 0 < K → 0 < θ → θ < 1 → 0 < d₀ → 0 < E → 0 < H → 0 < I →
    ∃ ν₀ ≥ (1 : ℝ), ∀ T : ℝ, ν₀ ≤ T →
      ∃ K' > (0 : ℝ), ∃ k₁ : ℕ, ∀ {ν : ℝ}, ν₀ ≤ ν → ν ≤ T →
      ∀ (u d : ℕ → ℕ → ℝ),
      InitialComparison u d I ν →
      ShortComparison u d x M (c / 2) (4 * (C + 1)) K θ d₀ S →
      LongComparison u d P x c C a b E H S' ν →
      ∀ k ≥ k₁, ∃ n : ℕ,
        let v := u k n
        K'⁻¹ * sqrt (log ((3 : ℝ) ^ k)) ≤ v ∧
        v ≤ K' * sqrt (log ((3 : ℝ) ^ k)) ∧
        K'⁻¹ * v ^ x ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k ∧
        (2 : ℝ) ^ n / (3 : ℝ) ^ k ≤ K' * v ^ x ∧
        0 ≤ d k n ∧ d k n ≤ K' * v ^ (-(1 / 2) : ℝ) ∧
        |v ^ 2 - P n| ≤ K' * v ^ (7 / 4 : ℝ) := by
  let A := 1 / (12 * (b + 1))
  let B := 16 / a
  let c := min (1 / 8) (A / 2)
  let C := max 1 B
  have hA : 0 < A := by dsimp only [A]; positivity
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨c, C, hc, hC, ?_⟩
  intro x M hM K θ d₀ S E H S' I hK hθ hθ' hd₀ hE hH hI
  let D := max (4 * I) (max (2 * b + 1) (54 * E))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨F, Z, hF, hZ, hreset⟩ := exists_short_reset x M hM hc
    (by linarith : 1 ≤ C + 1) hK hθ hθ' hd₀ hD (S := S)
  let Y := max 4 (max Z (max (x : ℝ) (max (8 * H) (max (54 * E) (max (4 * b)
    (max (108 * E / a) (max (8 * (F + 1) / a) (F + 5 * H + log (5 / 2) + log 4))))))))
  have hY : 4 ≤ Y := le_max_left _ _
  refine ⟨max 2 (max S' (Y ^ 4)), (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _), ?_⟩
  intro T _
  let offset := fun v => H * log v + log (5 / 2)
  have hoff (v : ℝ) (hv : 1 ≤ v) : 0 ≤ offset v :=
    add_nonneg (mul_nonneg hH.le (log_nonneg hv)) (log_nonneg (by norm_num))
  let W := (5 / 4 * T) ^ 2
  let R := (2 * b + 1) ^ 2 + 58 * E
  let N := |P 0| + (G + 1) * W + (R + (4 * F + G * (1 + F))) / (a / 8)
  have hW : 0 ≤ W := sq_nonneg _
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hN₀ : |P 0| + (G + 1) * W ≤ N :=
    le_add_of_nonneg_right (by positivity)
  have hN₁ : R + (4 * F + G * (1 + F)) ≤ N * (a / 8) :=
    (div_le_iff₀ (by positivity : 0 < a / 8)).mp (le_add_of_nonneg_left (by positivity))
  obtain ⟨K', hKK, hK', k₁, hiter⟩ :=
    exists_cell_bounds_with_invariant offset hoff x W (offset (5 / 4 * T))
      (A := A) (B := B) (c := c) (C := C) (D := 54 * E)
      hW (by positivity : 0 ≤ 4 * (N + R)) hA (by positivity)
      (min_le_left _ _) (min_le_right _ _) le_rfl
  refine ⟨K', hK', k₁, ?_⟩
  intro ν hν₀ hνT u d hinit hs hl
  simp only [max_le_iff] at hν₀
  have hν : 1 ≤ ν := (by norm_num : (1 : ℝ) ≤ 2).trans hν₀.1
  have hν' := zero_lt_one.trans_le hν
  have hd (k n) : 0 ≤ d k n := (hinit k n).2.2.1
  have hroot {v : ℝ} (hv : ν ≤ v) : ∃ z, Y ≤ z ∧ v = z ^ 4 := by
    obtain ⟨z, hz, he⟩ := fourth_root v (hν'.trans_le hv)
    exact ⟨z, le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hz.le
      (hν₀.2.2.trans (hv.trans_eq he)), he⟩
  have hbase : ∃ k n, ScaleBounds x k n (u k n) (d k n) ∧
      (u k n) ^ (3 / 2 : ℝ) / 2 ≤ 1 + log ((2 : ℝ) ^ n) ∧
      1 + log ((2 : ℝ) ^ n) ≤ (u k n) ^ 2 ∧ u k n ≤ 5 / 4 * T := by
    obtain ⟨z, hz, he⟩ := hroot (le_refl ν)
    simp only [Y, max_le_iff] at hz
    have hz₁ : 1 ≤ z := by linarith only [hz.1]
    have hz₀ := zero_lt_one.trans_le hz₁
    have hz₂ : z ≤ z ^ 2 := by nlinarith only [hz₁]
    have hx : (x : ℝ) ≤ sqrt ν := by
      rw [he, show z ^ 4 = (z ^ 2) ^ 2 by ring, sqrt_sq (sq_nonneg z)]
      exact hz.2.2.1.trans hz₂
    obtain ⟨k, n, hr, hr', hL, hL'⟩ := exists_initial_triadic_dyadic x hν hx
    obtain ⟨hu, hu', _, hd'⟩ := hinit k n
    rw [he] at hu hu' hd' hr hr'
    rw [he, (fourth_powers hz₀).2.1] at hL hL'
    obtain ⟨hclose, hd₁, hlow, hupp⟩ := initial_numeric hz.1 hI
      (show 4 * I ≤ D from le_max_left _ _) hL hL' hu hu' hd'
    have hcl : c * z ^ 6 ≤ 1 + log ((2 : ℝ) ^ n) :=
      (mul_le_of_le_one_left (by positivity) ((min_le_left _ _).trans (by norm_num))).trans hlow
    have hcu : 1 + log ((2 : ℝ) ^ n) ≤ (C + 1) * z ^ 8 := hupp.trans
      (mul_le_mul (by linarith only [hC]) (pow_le_pow_right₀ hz₁ (by decide : 6 ≤ 8))
        (by positivity) (by linarith only [hC]))
    obtain ⟨j, m, _, _, hm, hm', _, hvl, hvh, hb'⟩ :=
      hreset hs hd hz.2.1 hcl hcu hclose hd₁ hr hr'
    rw [log_div (by positivity) (by positivity)] at hm hm'
    have hzF : F ≤ z := by
      have h := hz.2.2.2.2.2.2.2.2
      linarith only [h, hH, log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2),
        log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    obtain ⟨hrp, hsq, _⟩ := coeff_rpow_control hz₀ hvl hvh
    have hz₈ : 16 * z ^ 6 ≤ z ^ 8 := by
      linarith only [mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hz.1 2) (pow_nonneg hz₀.le 6)]
    exact ⟨j, m, hb', by linarith only [hlow, hm, hrp],
      by linarith only [hupp, hm', hsq, hz₈, mul_le_mul_of_nonneg_right hzF (sq_nonneg z),
        pow_le_pow_right₀ hz₁ (by decide : 3 ≤ 6), pow_nonneg hz₀.le 6],
      hvh.trans (mul_le_mul_of_nonneg_left (he.symm.le.trans hνT) (by norm_num))⟩
  obtain ⟨k₀, n₀, hb₀, hl₀, hu₀, hT⟩ := hbase
  have hv₀ := hν.trans (hinit k₀ n₀).1
  have hv₀' := zero_lt_one.trans_le hv₀
  have hw : (u k₀ n₀) ^ 2 ≤ W := pow_le_pow_left₀ hv₀'.le hT _
  have ho : offset (u k₀ n₀) ≤ offset (5 / 4 * T) :=
    add_le_add_left (mul_le_mul_of_nonneg_left (log_le_log hv₀' hT) hH.le) _
  let Q (L : ℝ) (k n : ℕ) := |(u k n) ^ 2 - P n| ≤ L * (u k n) ^ (7 / 4 : ℝ)
  have hQ : Q N k₀ n₀ := by
    have hp : |P n₀ - P 0| ≤ G * (1 + log ((2 : ℝ) ^ n₀)) := by
      simpa only [pow_zero, div_one] using hP (n := 0) (m := n₀)
        (by rw [pow_zero, div_one]; exact log_nonneg (one_le_pow₀ (by norm_num)))
    exact initial_identification hv₀ hw hu₀ hG hp hN₀
  have hQ' (k n) (hh : Q N k n) : Q K' k n :=
    hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hKK, hN, hR])
      (rpow_nonneg (hν'.le.trans (hinit k n).1) _))
  refine hiter u d (Q N) (Q K') k₀ n₀ (S := ν)
    hν₀.1 (hinit k₀ n₀).1 hw ho hb₀ hl₀ hu₀ hQ hQ' ?_ ?_
  · intro k n hprev v hv hbound hlo hhi
    obtain ⟨z, hz, he⟩ := hroot hv
    simp only [Y, max_le_iff] at hz
    obtain ⟨hz₄, hzZ, _, hzH, hzE, hzb, hza, hzF, hzs⟩ := hz
    have hz₂ := hZ.trans hzZ
    have hz₀ : 0 < z := by linarith
    have hzero : 0 ≤ z ^ 7 := by positivity
    obtain ⟨j, m, hkj, hj, hm, hm', hml, hr, hr'⟩ :=
      choose_long_step (x := x) hz₂ hH hzH
        (by rw [← he]; exact hbound.radius_lower) (by rw [← he]; exact hbound.radius_upper)
    have hpos := (div_nonneg hzero (by norm_num : (0 : ℝ) ≤ 2)).trans hm
    have he' : u k n = z ^ 4 := he
    have hcmp := long_step hl ha hb hE hν he hz₂ hzE hzb hza (hν₀.2.1.trans hv)
      hbound hlo hhi j m (by rw [he']; exact hr) (by rw [he']; exact hr')
      hpos (by rw [he']; exact hml) (by rw [he', (fourth_powers hz₀).2.2]; linarith only [hm', hzero])
    obtain ⟨hg, hg'⟩ := hcmp.2.2.2.2 hm
    have hnear : |u j m - z ^ 4| ≤ D * z ^ 3 := by
      rw [abs_of_nonneg ((by positivity : 0 ≤ a / 4 * z ^ 3).trans hg)]
      exact hg'.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
        (le_max_right _ _)) (by positivity))
    have hdef : d j m ≤ D * (z ^ 2)⁻¹ := hcmp.2.2.1.trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
    have hlo' : c * z ^ 6 ≤ 1 + log ((2 : ℝ) ^ m) := by
      rw [he, (fourth_powers hz₀).2.1] at hlo
      rw [log_div (by positivity) (by positivity)] at hpos
      linarith only [hlo, hpos]
    have hhi' : 1 + log ((2 : ℝ) ^ m) ≤ (C + 1) * z ^ 8 := by
      rw [he] at hhi
      rw [log_div (by positivity) (by positivity)] at hm'
      linarith only [hhi, hm', pow_le_pow_right₀ (by linarith : 1 ≤ z) (by decide : 7 ≤ 8)]
    obtain ⟨j', m', hj', hside, hrad, hrad', hdif, _, hvh, hnew⟩ :=
      hreset hs hd hzZ hlo' hhi' hnear hdef hr hr'
    have hshortP := hP hrad
    have hshortH := hrad'
    rw [log_div (by positivity) (by positivity)] at hm hm' hj hside hrad hrad'
    have h₁ : z ^ 7 / 2 ≤ log ((2 : ℝ) ^ m' / (2 : ℝ) ^ n) := by
      rw [log_div (by positivity) (by positivity)]
      linarith only [hm, hrad]
    have h₂ : log ((2 : ℝ) ^ m' / (2 : ℝ) ^ n) ≤ z ^ 7 + F * z ^ 2 := by
      rw [log_div (by positivity) (by positivity)]
      linarith only [hm', hrad']
    have h₃ : log ((3 : ℝ) ^ j' / (3 : ℝ) ^ k) ≤ z ^ 7 + F * z ^ 2 := by
      rw [log_div (by positivity) (by positivity)]
      linarith only [hj, hside]
    obtain ⟨hinc, hle, hsq, hL, hU, hoff'⟩ :=
      cycle_numeric ha hb hF hH hz₂ hzF hzs hg hg' hdif hvh h₁ h₂ h₃
    refine ⟨j', m', hkj.trans_le hj', ?_⟩
    rw [he, (fourth_powers hz₀).2.2]
    refine ⟨hle, hsq, hL, hU, hoff', hnew, ?_⟩
    dsimp only [Q] at hprev
    rw [he'] at hprev
    exact cycle_identification (by linarith only [hz₂] : 1 ≤ z) hG hF hN hN₁ hcmp.1 hcmp.2.1
      hle hvh hdif hinc hshortH hshortP hcmp.2.2.2.1 hprev
  · intro k n j m hprev v hv hbound hlo hhi _ hpos hgap hu hr hr'
    obtain ⟨z, hz, he⟩ := hroot hv
    simp only [Y, max_le_iff] at hz
    obtain ⟨_, hzZ, _, _, hzE, hzb, hza, _, _⟩ := hz
    have hm : H * log v ≤ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) := by
      dsimp only [offset] at hgap
      linarith only [hgap]
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := long_step hl ha hb hE hν he (hZ.trans hzZ) hzE hzb hza
      (hν₀.2.1.trans hv) hbound hlo hhi j m hr hr' hpos.le hm hu
    have hz₀ : 0 < z := by linarith only [hZ, hzZ]
    rw [he, (fourth_powers hz₀).1]
    dsimp only [Q] at hprev
    rw [show u k n = z ^ 4 from he] at hprev
    exact ⟨h₁, h₂, hd _ _, h₃, intermediate_identification
      (by linarith only [hZ, hzZ] : 1 ≤ z) hN hR hKK h₁ h₄ hprev⟩

end
end SquareIce.FiniteCell.ScaleIteration
