import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scale selection for the finite-cell iteration

The side lengths are triadic and the radius cutoffs are dyadic. The
deterministic comparison steps below apply to the coefficient and
defect of the mean cell matrix.
-/

namespace SquareIce.FiniteCell.ScaleIteration

open Real

private theorem exists_pow_ge_lt_mul {b x : ℝ} (hb : 1 < b) (hx : 1 ≤ x) :
    ∃ n : ℕ, x ≤ b ^ n ∧ b ^ n < b * x := by
  have h : ∃ n : ℕ, x ≤ b ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x hb
    exact ⟨n, hn.le⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases hn : Nat.find h with
  | zero =>
    rw [pow_zero]
    exact hb.trans_le (le_mul_of_one_le_right (by positivity) hx)
  | succ n =>
    have hpred : b ^ n < x := lt_of_not_ge (Nat.find_min h (by omega))
    rw [pow_succ']
    exact mul_lt_mul_of_pos_left hpred (by positivity)

/-- Choose the two intermediate triadic squares from the side ratio in the
short comparison. The number of fine cells counts both spatial directions. -/
theorem exists_short_comparison_tiling (k k' B : ℕ) {u : ℝ} (hu : 9 ≤ u)
    (hlo : u ^ (B + 23) ≤ (3 : ℝ) ^ k' / (3 : ℝ) ^ k)
    (hhi : (3 : ℝ) ^ k' / (3 : ℝ) ^ k < 3 * u ^ (B + 23)) :
    ∃ a m n : ℕ, k' = k + a + m + n ∧
      u ^ B ≤ (3 : ℝ) ^ a ∧ (3 : ℝ) ^ a < 3 * u ^ B ∧
      u ^ 3 ≤ (3 : ℝ) ^ m ∧ (3 : ℝ) ^ m < 3 * u ^ 3 ∧
      u ^ 20 / 9 ≤ (3 : ℝ) ^ n ∧ ((3 : ℝ) ^ n * (3 : ℝ) ^ m) ^ 2 ≤ 9 * u ^ 46 := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have h3 : (1 : ℝ) < 3 := by norm_num
  obtain ⟨a, ha, ha'⟩ := exists_pow_ge_lt_mul h3 (one_le_pow₀ hu₁ (n := B))
  obtain ⟨m, hm, hm'⟩ := exists_pow_ge_lt_mul h3 (one_le_pow₀ hu₁ (n := 3))
  have hupper : (3 : ℝ) ^ a * (3 : ℝ) ^ m ≤ 9 * (u ^ B * u ^ 3) := by
    have h := mul_le_mul ha'.le hm'.le (by positivity) (by positivity)
    exact h.trans_eq (by ring)
  have hu20 : 9 ≤ u ^ (20 : ℕ) := hu.trans (le_self_pow₀ hu₁ (by decide))
  have hj : k + a + m ≤ k' := by
    apply (pow_le_pow_iff_right₀ h3).1
    have h := (le_div_iff₀ (show (0 : ℝ) < 3 ^ k by positivity)).1 hlo
    rw [pow_add, pow_add]
    calc
      _ = ((3 : ℝ) ^ a * (3 : ℝ) ^ m) * (3 : ℝ) ^ k := by ring
      _ ≤ (9 * (u ^ B * u ^ 3)) * (3 : ℝ) ^ k := by gcongr
      _ ≤ (u ^ 20 * (u ^ B * u ^ 3)) * (3 : ℝ) ^ k := by gcongr
      _ = u ^ (B + 23) * (3 : ℝ) ^ k := by rw [← pow_add, ← pow_add, show 20 + (B + 3) = B + 23 by omega]
      _ ≤ _ := h
  let n := k' - (k + a + m)
  have hn : k' = k + a + m + n := by dsimp only [n]; omega
  have hratio : (3 : ℝ) ^ k' / (3 : ℝ) ^ k = (3 : ℝ) ^ a * (3 : ℝ) ^ m * (3 : ℝ) ^ n := by
    rw [hn, pow_add, pow_add, pow_add]
    field_simp
  rw [hratio] at hlo hhi
  refine ⟨a, m, n, hn, ha, ha', hm, hm', ?_, ?_⟩
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 9)).2
    have h := hlo.trans (mul_le_mul_of_nonneg_right hupper (by positivity : 0 ≤ (3 : ℝ) ^ n))
    apply (mul_le_mul_iff_right₀ (show 0 < u ^ B * u ^ 3 by positivity)).1
    calc
      _ = u ^ (B + 23) := by rw [← pow_add, ← pow_add, show B + 3 + 20 = B + 23 by omega]
      _ ≤ _ := h.trans_eq (by ring)
  · have hnmm : (3 : ℝ) ^ n * (3 : ℝ) ^ m ≤ 3 * u ^ 23 := by
      apply (mul_le_mul_iff_right₀ (show 0 < u ^ B by positivity)).1
      calc
        _ ≤ (3 : ℝ) ^ a * (3 : ℝ) ^ m * (3 : ℝ) ^ n := by
          rw [show (3 : ℝ) ^ a * (3 : ℝ) ^ m * (3 : ℝ) ^ n = ((3 : ℝ) ^ n * (3 : ℝ) ^ m) * (3 : ℝ) ^ a by ring]
          simpa only [mul_comm (u ^ B)] using mul_le_mul_of_nonneg_left ha
            (show 0 ≤ (3 : ℝ) ^ n * (3 : ℝ) ^ m by positivity)
        _ ≤ 3 * u ^ (B + 23) := hhi.le
        _ = _ := by rw [pow_add]; ring
    exact (pow_le_pow_left₀ (by positivity) hnmm 2).trans_eq
      (by rw [mul_pow, ← pow_mul]; norm_num)

/-- Choose the dyadic radius at a prescribed triadic side. -/
theorem exists_dyadic_cutoff (k s : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    ∃ n : ℕ, u ^ s ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k ∧
      (2 : ℝ) ^ n / (3 : ℝ) ^ k < 2 * u ^ s := by
  have hr : 1 ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h : 1 ≤ (3 : ℝ) ^ k * u ^ s := one_le_mul_of_one_le_of_one_le hr
    (one_le_pow₀ hu)
  obtain ⟨n, hlo, hhi⟩ := exists_pow_ge_lt_mul (b := 2) (by norm_num) h
  refine ⟨n, (le_div_iff₀ (by positivity)).2 ?_, (div_lt_iff₀ (by positivity)).2 ?_⟩
  · simpa only [mul_comm] using hlo
  · linarith only [hhi]

/-- A dyadic old cutoff and a triadic tiling side between the old cell and
the old radius. Writing the radius ratio as `u^4`, we choose the new cutoff
at scale `r*u^2` and the tiling side at scale `r*u^3`. -/
theorem exists_long_comparison_intermediate_tiling (k k' : ℕ) {u : ℝ}
    (hu : 2 ≤ u) (hsize : 3 * ((3 : ℝ) ^ k * u ^ 3) ≤ (3 : ℝ) ^ k') :
    ∃ n j : ℕ, k + j ≤ k' ∧
      let r : ℝ := 3 ^ k
      let R : ℝ := r * u ^ 4
      let R₀ : ℝ := 2 ^ n
      let L : ℝ := 3 ^ (k + j)
      r ≤ R₀ ∧ R₀ ≤ R ∧ r * u ^ 2 ≤ R₀ ∧ R₀ < 2 * (r * u ^ 2) ∧
      r * u ^ 3 ≤ L ∧ L < 3 * (r * u ^ 3) ∧
      r / R₀ ≤ (u ^ 2)⁻¹ ∧ R₀ / L ≤ 2 / u ∧ L / R ≤ 3 / u := by
  let r : ℝ := 3 ^ k
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr₁ : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  obtain ⟨n, hR₀, hR₁⟩ := exists_pow_ge_lt_mul (b := 2) (by norm_num)
    (one_le_mul_of_one_le_of_one_le hr₁ (one_le_pow₀ hu₁ (n := 2)))
  obtain ⟨j, hj₀, hj₁⟩ := exists_pow_ge_lt_mul (b := 3) (by norm_num)
    (one_le_pow₀ hu₁ (n := 3))
  have hL : r * u ^ 3 ≤ (3 : ℝ) ^ (k + j) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hj₀ hr.le
  have hL' : (3 : ℝ) ^ (k + j) < 3 * (r * u ^ 3) := by
    rw [pow_add]
    calc
      _ < r * (3 * u ^ 3) := mul_lt_mul_of_pos_left hj₁ hr
      _ = _ := by ring
  have hk : k + j ≤ k' := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1
    (hL'.le.trans hsize)
  have hR : (2 : ℝ) ^ n ≤ r * u ^ 4 := by
    refine hR₁.le.trans ?_
    calc
      _ = r * (2 * u ^ 2) := by ring
      _ ≤ r * (u ^ 2 * u ^ 2) := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hu 2
        apply mul_le_mul_of_nonneg_left _ hr.le
        exact mul_le_mul_of_nonneg_right (show 2 ≤ u ^ 2 by linarith) (sq_nonneg _)
      _ = _ := by ring
  refine ⟨n, j, hk,
    (le_mul_of_one_le_right hr.le (one_le_pow₀ hu₁)).trans hR₀,
    hR, hR₀, hR₁, hL, hL', ?_, ?_, ?_⟩
  · rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hR₀
  · apply (div_le_div_iff₀ (by positivity) hu₀).2
    calc
      _ ≤ 2 * (r * u ^ 2) * u := mul_le_mul_of_nonneg_right hR₁.le hu₀.le
      _ = 2 * (r * u ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by norm_num)
  · apply (div_le_div_iff₀ (by positivity) hu₀).2
    exact (mul_le_mul_of_nonneg_right hL'.le hu₀.le).trans_eq (by ring)

/-- The mass at the cutoff-trial scale times the square of the core
radius is bounded by the stated inverse power of the symmetric coefficient. -/
theorem long_comparison_mass_mul_radius_sq_le
    {s L ρ : ℝ} (hs : 1 ≤ s) (hL : 0 < L) (hρ : 0 ≤ ρ)
    (B D q : ℕ) (hq : 4 * B + q ≤ 2 * D) (hcore : ρ ≤ L / s ^ D) :
    (L⁻¹ ^ 2 * s ^ (4 * B)) * ρ ^ 2 ≤ (s ^ q)⁻¹ := by
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hsq := pow_le_pow_left₀ hρ hcore 2
  calc
    _ ≤ (L⁻¹ ^ 2 * s ^ (4 * B)) * (L / s ^ D) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = s ^ (4 * B) / s ^ (2 * D) := by
      rw [show 2 * D = D * 2 by omega, pow_mul s D 2, div_pow, inv_pow]
      field_simp
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < s ^ (2 * D))).2
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < s ^ q), ← pow_add]
      exact pow_le_pow_right₀ hs hq

/-- An integer cutoff width at the long-comparison scale. The plateau
margin and the inverse-mass contribution satisfy simultaneous bounds. -/
theorem exists_long_comparison_cutoff_width {s L : ℝ} (hs : 1 ≤ s) (B : ℕ)
    (hL : 12 * s ^ B ≤ L) :
    ∃ a : ℕ, 0 < a ∧ ((3 * a + 3 : ℕ) : ℝ) ≤ L / s ^ B ∧
      ((a : ℝ)⁻¹) ^ 2 * (L⁻¹ ^ 2 * s ^ (4 * B))⁻¹ ≤ 144 / s ^ (2 * B) := by
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hL₀ : 0 < L := lt_of_lt_of_le (by positivity) hL
  let x := L / (6 * s ^ B)
  have hx : 2 ≤ x := (le_div_iff₀ (by positivity)).2 (by linarith only [hL])
  let a := ⌊x⌋₊
  have ha : 0 < a := (Nat.one_le_floor_iff x).2 (by linarith)
  have ha₀ : 0 < (a : ℝ) := by exact_mod_cast ha
  have has : (a : ℝ) ≤ x := Nat.floor_le (by linarith)
  have half : x / 2 ≤ (a : ℝ) := by
    linarith only [Nat.lt_floor_add_one x, hx]
  refine ⟨a, ha, ?_, ?_⟩
  · push_cast
    rw [show L / s ^ B = 6 * x by dsimp only [x]; field_simp]
    linarith only [has, hx]
  · have hax : L / (12 * s ^ B) ≤ (a : ℝ) := by
      convert half using 1
      dsimp only [x]
      ring
    have hb : (a : ℝ)⁻¹ ≤ 12 * s ^ B / L := by
      rw [← one_div, div_le_div_iff₀ ha₀ hL₀]
      simpa only [one_mul, mul_comm (12 * s ^ B)] using
        (div_le_iff₀ (by positivity : 0 < 12 * s ^ B)).1 hax
    calc
      _ ≤ (12 * s ^ B / L) ^ 2 * (L⁻¹ ^ 2 * s ^ (4 * B))⁻¹ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2) (by positivity)
      _ = _ := by
        rw [show 4 * B = B * 4 by omega, show 2 * B = B * 2 by omega, pow_mul, pow_mul]
        field_simp
        ring

/-- The cutoff and stream replacement errors on a square, at the
scales needed for the pure scalar tests. -/
theorem long_scalar_replacement_error_le
    {s L C C₀ w M I u v r : ℝ}
    (hs : 1 ≤ s) (hL : s ^ 4 ≤ L) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (_hw : 0 ≤ w) (hwL : w / L ≤ (s ^ 4)⁻¹)
    (_hM : 0 ≤ M) (hm : M ≤ (s ^ 4)⁻¹)
    (hI : 0 ≤ I) (hi : I ≤ 144)
    (hu : 0 ≤ u) (hu' : u ≤ C * s) (hv : 0 ≤ v) (hv' : v ≤ C * s)
    (hr : r ≤ C / s) :
    sqrt (4 * v ^ 2 / L) + 2 * r +
      sqrt (C₀ * w * (2 * L + 1) / L ^ 2 * (1 + I) * u ^ 2 + 5184 * M * u ^ 2) ≤
      (4 + sqrt (435 * C₀ + 5184)) * C / s := by
  have hs₀ : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hL₁ : 1 ≤ L := (one_le_pow₀ hs).trans hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hs₄ : 0 < s ^ 4 := by positivity
  have huv := pow_le_pow_left₀ hu hu' 2
  have hvv := pow_le_pow_left₀ hv hv' 2
  have hmass : (s ^ 4)⁻¹ * (C * s) ^ 2 = (C / s) ^ 2 := by
    field_simp
  have hstream : sqrt (4 * v ^ 2 / L) ≤ 2 * C / s := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ 4 * (C * s) ^ 2 / L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvv (by norm_num)) hL₀.le
      _ ≤ 4 * (C * s) ^ 2 / s ^ 4 := div_le_div_of_nonneg_left (by positivity) hs₄ hL
      _ = _ := by
        rw [div_eq_mul_inv]
        calc
          _ = 4 * ((s ^ 4)⁻¹ * (C * s) ^ 2) := by ring
          _ = _ := by rw [hmass]; ring
  have hwidth : w * (2 * L + 1) / L ^ 2 ≤ 3 * (s ^ 4)⁻¹ := by
    calc
      _ = (w / L) * (2 + L⁻¹) := by field_simp
      _ ≤ (s ^ 4)⁻¹ * 3 := by
        apply mul_le_mul hwL _ (by positivity) (by positivity)
        have hi := inv_le_one_of_one_le₀ hL₁
        linarith only [hi]
      _ = _ := by ring
  have hcut : sqrt (C₀ * w * (2 * L + 1) / L ^ 2 * (1 + I) * u ^ 2 + 5184 * M * u ^ 2)
      ≤ sqrt (435 * C₀ + 5184) * C / s := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    have h₁ : C₀ * (w * (2 * L + 1) / L ^ 2) * (1 + I) * u ^ 2 ≤
        C₀ * (3 * (s ^ 4)⁻¹) * 145 * (C * s) ^ 2 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hwidth hC₀)
        (by linarith only [hi]) (by linarith) (by positivity)) huv (sq_nonneg _) (by positivity)
    have h₂ : 5184 * M * u ^ 2 ≤ 5184 * (s ^ 4)⁻¹ * (C * s) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) huv (sq_nonneg _) (by positivity)
    calc
      _ = C₀ * (w * (2 * L + 1) / L ^ 2) * (1 + I) * u ^ 2 + 5184 * M * u ^ 2 := by ring
      _ ≤ (435 * C₀ + 5184) * ((s ^ 4)⁻¹ * (C * s) ^ 2) :=
        (add_le_add h₁ h₂).trans_eq (by ring)
      _ = _ := by
        rw [hmass]
        simp only [div_pow, mul_pow, sq_sqrt (by positivity : 0 ≤ 435 * C₀ + 5184)]
        ring
  have hr' := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ 2 by norm_num)
  exact (add_le_add (add_le_add hstream hr') hcut).trans_eq (by ring)

/-- The scalar trial error after the logarithmic and inverse-scale
bounds. In the second inequality, `A` is the sum of the norms paired with
the gradient error. -/
theorem long_scalar_trial_error_le
    {C s V H e A Q h : ℝ} (hC : 1 ≤ C) (hs : 1 ≤ s) (hlog : 1 ≤ log s)
    (hV : V ≤ 2 * C * s ^ 2) (hH : H ≤ C * log s)
    (he : 0 ≤ e) (he' : e ≤ C / s) (hA : A ≤ 8 * C * s)
    (hQ : Q ≤ C * h ^ 2) :
    (H + 2 * e * sqrt (V + H) + e ^ 2) / s ^ 2 ≤
      (20 * C ^ 2 + C) * (log s / s ^ 2 + h ^ 2 / s ^ 4) ∧
    (e ^ 2 + 2 * e * A) / s ^ 2 + Q / s ^ 4 ≤
      (20 * C ^ 2 + C) * (log s / s ^ 2 + h ^ 2 / s ^ 4) := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have hlogs : log s ≤ s ^ 2 := by
    have hl := log_le_sub_one_of_pos hs'
    nlinarith only [hl, mul_nonneg hs'.le (sub_nonneg.mpr hs)]
  have hroot : sqrt (V + H) ≤ 2 * C * s := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    have hH' := mul_le_mul_of_nonneg_left hlogs hC'
    have hcoef : 3 * C ≤ (2 * C) ^ 2 := by
      nlinarith only [hC', mul_nonneg hC' (sub_nonneg.mpr hC)]
    have hsq := mul_le_mul_of_nonneg_right hcoef (sq_nonneg s)
    nlinarith only [hV, hH, hH', hsq]
  have hes : e * s ≤ C := (le_div_iff₀ hs').1 he'
  have heC : e ≤ C := by
    exact he'.trans (div_le_self hC' hs)
  have he₂ : e ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ he heC 2
  have hp₁ : 2 * e * sqrt (V + H) ≤ 4 * C ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hroot he
    have h' := mul_le_mul_of_nonneg_left hes hC'
    nlinarith only [h, h']
  have hp₂ : 2 * e * A ≤ 16 * C ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hA he
    have h' := mul_le_mul_of_nonneg_left hes hC'
    nlinarith only [h, h']
  have hlogs₂ := mul_le_mul_of_nonneg_left hlog (sq_nonneg C)
  have h₁ : H + 2 * e * sqrt (V + H) + e ^ 2 ≤ (20 * C ^ 2 + C) * log s := by
    nlinarith only [hH, hp₁, he₂, hlogs₂, sq_nonneg C]
  have h₂ : e ^ 2 + 2 * e * A ≤ (20 * C ^ 2 + C) * log s := by
    have hz := mul_nonneg hC' (zero_le_one.trans hlog)
    nlinarith only [he₂, hp₂, hlogs₂, hz, sq_nonneg C]
  have hq : Q ≤ (20 * C ^ 2 + C) * h ^ 2 := by
    refine hQ.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg h))
    linarith only [sq_nonneg C]
  have ht : 0 ≤ (20 * C ^ 2 + C) * (h ^ 2 / s ^ 4) := by positivity
  constructor
  · apply (div_le_div_of_nonneg_right h₁ (sq_nonneg s)).trans
    rw [mul_add, ← mul_div_assoc]
    exact le_add_of_nonneg_right ht
  · have h₃ := add_le_add (div_le_div_of_nonneg_right h₂ (sq_nonneg s))
      (div_le_div_of_nonneg_right hq (by positivity : 0 ≤ s ^ 4))
    exact h₃.trans_eq (by ring)

/-- The intermediate dyadic cutoff in the long comparison retains at least
half of the logarithmic radius interval. -/
theorem exists_long_comparison_core_cutoff (k k' n n' x D : ℕ) {u c₁ : ℝ}
    (hc₁ : 0 < c₁) (hu : 2 ≤ u) (hk : k ≤ k')
    (hlarge : (((x : ℝ) + (D : ℝ) + 1 + log 10) / c₁) ^ 2 ≤ u) :
    let r : ℝ := 3 ^ k
    let L : ℝ := 3 ^ k'
    let R : ℝ := 2 ^ n
    let R' : ℝ := 2 ^ n'
    let h := log (R' / R)
    c₁ * u ^ (3 / 2 : ℝ) ≤ 1 + log R →
    R / r ≤ 10 * u ^ x →
    u ^ x ≤ R' / L → R' / L < 2 * u ^ x →
    2 * ((x : ℝ) + D + 2) * log u ≤ h →
    ∃ m : ℕ, n ≤ m ∧ m ≤ n' ∧
      L / u ^ D / 2 ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ L / u ^ D ∧
      h / 2 ≤ log ((2 : ℝ) ^ m / R) ∧ log ((2 : ℝ) ^ m / R) ≤ h ∧
      0 ≤ log (R' / (2 : ℝ) ^ m) ∧ log (R' / (2 : ℝ) ^ m) ≤ ((x : ℝ) + D + 2) * log u := by
  intro r L R R' h hlog hratio hLlo hLhi hlen
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have hr : 0 < r := by positivity
  have hL : 0 < L := by positivity
  have hR : 0 < R := by positivity
  have hR' : 0 < R' := by positivity
  have hlogu : 0 ≤ log u := log_nonneg hu₁
  have hlarge' := sqrt_le_sqrt hlarge
  rw [sqrt_sq (by positivity)] at hlarge'
  have hsqrt : (x : ℝ) + D + 1 + log 10 ≤ c₁ * sqrt u := by
    simpa only [mul_comm c₁] using (div_le_iff₀ hc₁).1 hlarge'
  have hpow : u ^ (3 / 2 : ℝ) = sqrt u * u := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add hu₀, rpow_one, sqrt_eq_rpow]
  rw [hpow] at hlog
  have hRr := log_le_log (div_pos hR hr) hratio
  rw [log_div hR.ne' hr.ne', log_mul (by norm_num) (by positivity), log_pow u] at hRr
  have hrL : r ≤ L := pow_le_pow_right₀ (by norm_num) hk
  have hlogrL := log_le_log hr hrL
  have htmp : (D : ℝ) * log u ≤ log L := by
    have he := mul_le_mul_of_nonneg_right hsqrt hu₀.le
    have hxu := mul_le_mul_of_nonneg_left
      ((log_le_sub_one_of_pos hu₀).trans (sub_le_self _ zero_le_one))
      (show 0 ≤ (x : ℝ) + D by positivity)
    have huconst := mul_le_mul_of_nonneg_left hu₁ (show 0 ≤ 1 + log 10 by positivity)
    nlinarith only [hlog, hRr, hlogrL, he, hxu, huconst]
  have hsize : 1 ≤ L / u ^ D := by
    apply (log_nonneg_iff (by positivity)).mp
    rw [log_div hL.ne' (by positivity), log_pow u]
    linarith
  obtain ⟨j, hjlo, hjhi⟩ := exists_pow_ge_lt_mul (b := 2) (by norm_num) hsize
  obtain ⟨m, hmlo, hmhi⟩ : ∃ m : ℕ, L / u ^ D / 2 ≤ (2 : ℝ) ^ m ∧
      (2 : ℝ) ^ m ≤ L / u ^ D := by
    cases j with
    | zero =>
      simp only [pow_zero] at hjlo
      exact ⟨0, by rw [pow_zero]; linarith, by simpa using hsize⟩
    | succ j =>
      rw [pow_succ] at hjlo hjhi
      exact ⟨j, by linarith, by linarith⟩
  have hρ : 0 < (2 : ℝ) ^ m := by positivity
  have hρL : (2 : ℝ) ^ m ≤ L := hmhi.trans (div_le_self hL.le (one_le_pow₀ hu₁))
  have hLR' : L ≤ R' := by
    simpa only [one_mul] using (le_div_iff₀ hL).1 ((one_le_pow₀ hu₁).trans hLlo)
  have hρR' := hρL.trans hLR'
  have htail_nonneg := log_nonneg ((le_div_iff₀ hρ).2 (by simpa using hρR'))
  have ht₁ := log_le_log (div_pos hR' hL) hLhi.le
  rw [log_div hR'.ne' hL.ne', log_mul (by norm_num) (by positivity), log_pow u] at ht₁
  have ht₂ := log_le_log (show 0 < L / u ^ D / 2 by positivity) hmlo
  rw [log_div (by positivity) (by norm_num), log_div hL.ne' (by positivity), log_pow u] at ht₂
  have htail : log (R' / (2 : ℝ) ^ m) ≤ ((x : ℝ) + D + 2) * log u := by
    rw [log_div hR'.ne' hρ.ne']
    have hlog₂ := log_le_log (by norm_num : (0 : ℝ) < 2) hu
    linarith only [ht₁, ht₂, hlog₂]
  have hsplit : log ((2 : ℝ) ^ m / R) + log (R' / (2 : ℝ) ^ m) = h := by
    dsimp only [h]
    rw [log_div hρ.ne' hR.ne', log_div hR'.ne' hρ.ne', log_div hR'.ne' hR.ne']
    ring
  have hnon : 0 ≤ h :=
    (by positivity : 0 ≤ 2 * ((x : ℝ) + D + 2) * log u).trans hlen
  have hcorelo : h / 2 ≤ log ((2 : ℝ) ^ m / R) := by linarith only [hsplit, hlen, htail]
  have hRρ : R ≤ (2 : ℝ) ^ m := by
    have h₀ : 0 ≤ log ((2 : ℝ) ^ m / R) := by linarith only [hcorelo, hnon]
    have hw := (log_nonneg_iff (div_pos hρ hR)).mp h₀
    simpa only [one_mul] using (le_div_iff₀ hR).mp hw
  refine ⟨m, ?_, ?_, hmlo, hmhi, hcorelo, by linarith only [hsplit, htail_nonneg],
    htail_nonneg, htail⟩
  · exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hRρ
  · exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hρR'

private theorem log_cutoff_bounds {s k n : ℕ} {u : ℝ} (hu : 0 < u)
    (hlo : u ^ s / 2 ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k)
    (hhi : (2 : ℝ) ^ n / (3 : ℝ) ^ k < (5 / 2) * u ^ s) :
    (s : ℝ) * log u - log 2 ≤ log ((2 : ℝ) ^ n) - log ((3 : ℝ) ^ k) ∧
      log ((2 : ℝ) ^ n) - log ((3 : ℝ) ^ k) <
        (s : ℝ) * log u + log (5 / 2) := by
  have l := log_le_log (show 0 < u ^ s / 2 by positivity) hlo
  have h := log_lt_log (show 0 < (2 : ℝ) ^ n / (3 : ℝ) ^ k by positivity) hhi
  rw [log_div (by positivity) (by norm_num), log_pow,
    log_div (by positivity) (by positivity)] at l
  rw [log_div (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity)] at h
  simp only [log_pow] at l h ⊢
  exact ⟨l, by linarith⟩

/-- Choose both endpoints of a comparison with a prescribed logarithmic
increase in the side. The choices include the short and long comparisons. -/
theorem exists_triadic_dyadic_step (k n s : ℕ) {u h : ℝ} (hu : 1 ≤ u) (hh : 0 ≤ h)
    (hlo : u ^ s / 2 ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k)
    (hhi : (2 : ℝ) ^ n / (3 : ℝ) ^ k < (5 / 2) * u ^ s) :
    ∃ k' n' : ℕ, k ≤ k' ∧
      h ≤ log ((3 : ℝ) ^ k' / (3 : ℝ) ^ k) ∧
      log ((3 : ℝ) ^ k' / (3 : ℝ) ^ k) < h + log 3 ∧
      u ^ s ≤ (2 : ℝ) ^ n' / (3 : ℝ) ^ k' ∧
      (2 : ℝ) ^ n' / (3 : ℝ) ^ k' < 2 * u ^ s ∧
      h - log (5 / 2) ≤ log ((2 : ℝ) ^ n' / (2 : ℝ) ^ n) ∧
      log ((2 : ℝ) ^ n' / (2 : ℝ) ^ n) < h + log 12 := by
  have hr : 1 ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨k', hrl, hrh⟩ := exists_pow_ge_lt_mul (b := 3) (by norm_num)
    (one_le_mul_of_one_le_of_one_le hr (one_le_exp hh))
  obtain ⟨n', hRl, hRh⟩ := exists_dyadic_cutoff k' s hu
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hside : k ≤ k' := by
    by_contra! hk
    exact (not_lt_of_ge (hrl.trans' (le_mul_of_one_le_right (by positivity)
      (one_le_exp hh)))) (pow_lt_pow_right₀ (by norm_num) hk)
  have h1 := log_le_log (show 0 < (3 : ℝ) ^ k * exp h by positivity) hrl
  have h2 := log_lt_log (show 0 < (3 : ℝ) ^ k' by positivity) hrh
  rw [log_mul (by positivity) (by positivity), log_exp] at h1
  rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
    log_exp] at h2
  have h3 := log_cutoff_bounds hu0 hlo hhi
  have h4 := log_le_log (show 0 < u ^ s by positivity) hRl
  have h5 := log_lt_log (show 0 < (2 : ℝ) ^ n' / (3 : ℝ) ^ k' by positivity) hRh
  rw [log_pow, log_div (by positivity) (by positivity)] at h4
  rw [log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow] at h5
  have h12 : log (12 : ℝ) = log 3 + log 2 + log 2 := by
    rw [show (12 : ℝ) = 3 * 2 * 2 by norm_num,
      log_mul (by norm_num : (3 : ℝ) * 2 ≠ 0) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
  simp only [log_pow] at h1 h2 h3 h4 h5
  have hrlog := log_div
    (pow_ne_zero k' (by norm_num : (3 : ℝ) ≠ 0))
    (pow_ne_zero k (by norm_num : (3 : ℝ) ≠ 0))
  have hRlog := log_div
    (pow_ne_zero n' (by norm_num : (2 : ℝ) ≠ 0))
    (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0))
  refine ⟨k', n', hside, ?_, ?_, hRl, hRh, ?_, ?_⟩
  · rw [hrlog]
    simp only [log_pow]
    linarith
  · rw [hrlog]
    simp only [log_pow]
    linarith
  · rw [hRlog]
    simp only [log_pow]
    linarith [h3.2]
  · rw [hRlog]
    simp only [log_pow]
    linarith [h3.1]

/-- From the diagonal blocks in the long comparison, recover the new
coefficient and its defect in the new normalization. -/
theorem coefficient_defect_of_compared_blocks
    {a b t ε : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (hε : ε ≤ 1 / 6)
    (ha : |a - (1 + t)| ≤ ε) (hb : |b - (1 + t)⁻¹| ≤ ε) :
    1 / 2 ≤ b ∧ |b⁻¹ - (1 + t)| ≤ 3 * ε ∧ 2 * (a * b - 1) ≤ 6 * ε := by
  have ht0 : 0 < 1 + t := by linarith
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hb
  have hmin : 2 / 3 ≤ (1 + t)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ ht0]
    linarith
  have hmax : (1 + t)⁻¹ ≤ 1 := by
    rw [inv_eq_one_div, div_le_iff₀ ht0]
    linarith
  have hbmin : 1 / 2 ≤ b := by linarith [(abs_le.mp hb).1]
  have hbmax : b ≤ 7 / 6 := by linarith [(abs_le.mp hb).2]
  have hb0 : 0 < b := by linarith
  refine ⟨hbmin, ?_, ?_⟩
  · rw [show b⁻¹ - (1 + t) = -((1 + t) * (b - (1 + t)⁻¹)) / b by
          field_simp [hb0.ne', ht0.ne']
          ring
        , abs_div, abs_neg, abs_mul, abs_of_pos ht0, abs_of_pos hb0,
        div_le_iff₀ hb0]
    have h1 := mul_le_mul_of_nonneg_left hb ht0.le
    have h2 := mul_le_mul_of_nonneg_right (show 1 + t ≤ 3 / 2 by linarith) hε0
    have h3 := mul_le_mul_of_nonneg_left hbmin (show 0 ≤ 3 * ε by positivity)
    linarith
  · have h1 := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hb0.le
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 ht0.le
    have h3 := mul_le_mul_of_nonneg_right
      (show b + (1 + t) ≤ 3 by linarith) hε0
    have heq : (1 + t) * (1 + t)⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
    nlinarith only [h1, h2, h3, heq]


/-- The bounds retained at completed iterations, in the normalization of the
mean cell matrix. -/
structure ScaleBounds (s k n : ℕ) (u d : ℝ) : Prop where
  defect_nonneg : 0 ≤ d
  defect_le : d ≤ u ^ (-(1 / 2) : ℝ)
  radius_lower : u ^ s / 2 ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k
  radius_upper : (2 : ℝ) ^ n / (3 : ℝ) ^ k < (5 / 2) * u ^ s

private lemma rpow_le_sq {u p : ℝ} (hu : 1 ≤ u) (hp : p ≤ 2) :
    u ^ p ≤ u ^ 2 := by
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hu hp

private theorem log_window {u u₀ L L₀ A B c C : ℝ}
    (hu₀ : 1 ≤ u₀) (hu : u₀ ≤ u) (hA : 0 < A)
    (hc : c ≤ 1 / 8) (hcA : c ≤ A / 2) (hC : max 1 B ≤ C)
    (h₀l : u₀ ^ (3 / 2 : ℝ) / 2 ≤ 1 + L₀) (h₀u : 1 + L₀ ≤ u₀ ^ 2)
    (hL : A * (u ^ 2 - u₀ ^ 2) ≤ L - L₀)
    (hU : L - L₀ ≤ B * (u ^ 2 - u₀ ^ 2)) :
    c * u ^ (3 / 2 : ℝ) ≤ 1 + L ∧ 1 + L ≤ C * u ^ 2 := by
  have hpos : 0 ≤ u₀ := by linarith
  have husq : u₀ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hpos hu _
  have hp : 0 ≤ u ^ (3 / 2 : ℝ) := rpow_nonneg (by linarith) _
  have hpu : u ^ (3 / 2 : ℝ) ≤ u ^ 2 := rpow_le_sq (hu₀.trans hu) (by norm_num)
  constructor
  · by_cases hsmall : u ≤ 2 * u₀
    · have h := rpow_le_rpow (hpos.trans hu) hsmall (by norm_num : 0 ≤ (3 / 2 : ℝ))
      rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hpos] at h
      have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
        calc
          _ ≤ (2 : ℝ) ^ (2 : ℕ) := rpow_le_sq (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      have hbound := h.trans (mul_le_mul_of_nonneg_right h2 (rpow_nonneg hpos _))
      calc
        c * u ^ (3 / 2 : ℝ) ≤ (1 / 8) * u ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hc hp
        _ ≤ u₀ ^ (3 / 2 : ℝ) / 2 := by linarith
        _ ≤ 1 + L := by nlinarith
    · have hs : u₀ ^ 2 ≤ u ^ 2 / 4 := by
        have hh := pow_le_pow_left₀ (show 0 ≤ 2 * u₀ by positivity)
          (le_of_lt (lt_of_not_ge hsmall)) 2
        linarith
      have hu2 := mul_le_mul_of_nonneg_left hpu (show 0 ≤ A / 2 by positivity)
      have hhalf := mul_le_mul_of_nonneg_left hs hA.le
      have hbase : 0 ≤ 1 + L₀ :=
        (div_nonneg (rpow_nonneg hpos _) (by norm_num)).trans h₀l
      have hc' := mul_le_mul_of_nonneg_right hcA hp
      nlinarith only [hL, hu2, hhalf, hbase, hc', sq_nonneg u, hA]
  · have hC₁ : 1 ≤ C := (le_max_left _ _).trans hC
    have hCB : B ≤ C := (le_max_right _ _).trans hC
    have h1 := mul_le_mul_of_nonneg_right hC₁ (sq_nonneg u₀)
    have h2 := mul_le_mul_of_nonneg_right hCB (sub_nonneg.mpr husq)
    linarith

private lemma log_at_intermediate_scale {s k n j m : ℕ} {u : ℝ} (hu : 0 < u)
    (hk : k < j)
    (hlo : u ^ s / 2 ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k)
    (hhi : (2 : ℝ) ^ n / (3 : ℝ) ^ k < (5 / 2) * u ^ s)
    (hl : u ^ s ≤ (2 : ℝ) ^ m / (3 : ℝ) ^ j)
    (hh : (2 : ℝ) ^ m / (3 : ℝ) ^ j < 2 * u ^ s) :
    0 < log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ∧
      log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) <
        log ((3 : ℝ) ^ j / (3 : ℝ) ^ k) + log 4 ∧
      log ((3 : ℝ) ^ j / (3 : ℝ) ^ k) - log (5 / 2) ≤ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) := by
  have h0 := log_cutoff_bounds hu hlo hhi
  have h1 := log_le_log (show 0 < u ^ s by positivity) hl
  have h2 := log_lt_log (show 0 < (2 : ℝ) ^ m / (3 : ℝ) ^ j by positivity) hh
  rw [log_pow, log_div (by positivity) (by positivity)] at h1
  rw [log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow] at h2
  have h3 : log ((3 : ℝ) ^ k) + log 3 ≤ log ((3 : ℝ) ^ j) := by
    have hkj : (k : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hk)
    simp only [log_pow]
    have h := mul_le_mul_of_nonneg_right hkj (log_pos (by norm_num : (1 : ℝ) < 3)).le
    linarith
  have h₄ : log (4 : ℝ) = log 2 + log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
  have h₅ : log (5 / 2 : ℝ) < log 3 := log_lt_log (by norm_num) (by norm_num)
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity)]
  simp only [log_pow] at h0 h1 h2 h3 ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith [h0.1, h0.2]

/-- Carry an extra estimate through the completed comparisons and through
the final interpolation. Uniform bounds on the initial squared coefficient
and the initial offset suffice for a common threshold in the side length. -/
theorem exists_cell_bounds_with_invariant
    (offset : ℝ → ℝ) (hoff : ∀ u, 1 ≤ u → 0 ≤ offset u)
    (s : ℕ) (W O : ℝ) {A B c C D K₀ : ℝ}
    (hW : 0 ≤ W) (hK₀ : 0 ≤ K₀) (hA : 0 < A) (hD : 0 ≤ D)
    (hc : c ≤ 1 / 8) (hcA : c ≤ A / 2) (hC : max 1 B ≤ C) :
    ∃ K ≥ K₀, 0 < K ∧ ∃ k₁ : ℕ,
    ∀ (coefficient defect : ℕ → ℕ → ℝ) (Q Q' : ℕ → ℕ → Prop) (k₀ n₀ : ℕ) {S : ℝ},
    2 ≤ S → S ≤ coefficient k₀ n₀ →
    (coefficient k₀ n₀) ^ 2 ≤ W → offset (coefficient k₀ n₀) ≤ O →
    ScaleBounds s k₀ n₀ (coefficient k₀ n₀) (defect k₀ n₀) →
    (coefficient k₀ n₀) ^ (3 / 2 : ℝ) / 2 ≤ 1 + log ((2 : ℝ) ^ n₀) →
    1 + log ((2 : ℝ) ^ n₀) ≤ (coefficient k₀ n₀) ^ 2 →
    Q k₀ n₀ → (∀ k n, Q k n → Q' k n) →
    (∀ k n, Q k n →
      let u := coefficient k n
      S ≤ u → ScaleBounds s k n u (defect k n) →
      c * u ^ (3 / 2 : ℝ) ≤ 1 + log ((2 : ℝ) ^ n) →
      1 + log ((2 : ℝ) ^ n) ≤ C * u ^ 2 →
      ∃ k' n', let u' := coefficient k' n'
        k < k' ∧ u ≤ u' ∧ 1 ≤ u' ^ 2 - u ^ 2 ∧
        A * (u' ^ 2 - u ^ 2) ≤ log ((2 : ℝ) ^ n' / (2 : ℝ) ^ n) ∧
        log ((2 : ℝ) ^ n' / (2 : ℝ) ^ n) ≤ B * (u' ^ 2 - u ^ 2) ∧
        log ((3 : ℝ) ^ k' / (3 : ℝ) ^ k) + offset u' + log 4 ≤ 2 * u ^ (7 / 4 : ℝ) ∧
        ScaleBounds s k' n' u' (defect k' n') ∧ Q k' n') →
    (∀ k n j m, Q k n →
      let u := coefficient k n
      S ≤ u → ScaleBounds s k n u (defect k n) →
      c * u ^ (3 / 2 : ℝ) ≤ 1 + log ((2 : ℝ) ^ n) →
      1 + log ((2 : ℝ) ^ n) ≤ C * u ^ 2 →
      k < j → 0 < log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) →
      offset u - log (5 / 2) ≤ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) →
      log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ≤ 2 * u ^ (7 / 4 : ℝ) →
      u ^ s ≤ (2 : ℝ) ^ m / (3 : ℝ) ^ j →
      (2 : ℝ) ^ m / (3 : ℝ) ^ j < 2 * u ^ s →
      u / 2 ≤ coefficient j m ∧ coefficient j m ≤ 2 * u ∧
        0 ≤ defect j m ∧ defect j m ≤ D * u ^ (-(1 / 2) : ℝ) ∧ Q' j m) →
    ∀ k ≥ k₁, ∃ n : ℕ,
      let u := coefficient k n
      K⁻¹ * sqrt (log ((3 : ℝ) ^ k)) ≤ u ∧
      u ≤ K * sqrt (log ((3 : ℝ) ^ k)) ∧
      K⁻¹ * u ^ s ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k ∧
      (2 : ℝ) ^ n / (3 : ℝ) ^ k ≤ K * u ^ s ∧
      0 ≤ defect k n ∧ defect k n ≤ K * u ^ (-(1 / 2) : ℝ) ∧ Q' k n := by
  classical
  let J := 2 + (2 / A) * (A * W + (s : ℝ) + log (5 / 2) + 1)
  let L := A / 2
  let U := C + log 2 + 2
  have hL : 0 < L := div_pos hA (by norm_num)
  have hU : 0 < U := by
    dsimp [U]
    linarith [le_max_left 1 B, log_pos (by norm_num : (1 : ℝ) < 2)]
  let K := K₀ + 1 + 2 * sqrt U + 2 / sqrt L + 5 * (2 : ℝ) ^ s + 2 * (D + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hKK : K₀ ≤ K := by
    dsimp only [K]
    linarith only [sqrt_nonneg U, div_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (sqrt_nonneg L),
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s, hD]
  obtain ⟨l₀, hl₀⟩ := exists_nat_gt (max (W + log 2 + O) (U * J ^ 2) / log 3)
  refine ⟨K, hKK, hK, l₀, ?_⟩
  intro coefficient defect Q Q' k₀ n₀ S hS hstart hsq hoff₀ hbase hinitL hinitU hQ hQQ hstep hbetween
  let u₀ := coefficient k₀ n₀
  let L₀ := log ((2 : ℝ) ^ n₀)
  have hu₀ : 1 ≤ u₀ := by dsimp [u₀]; linarith
  let Good (p : ℕ × ℕ) : Prop :=
    let u := coefficient p.1 p.2
    u₀ ≤ u ∧ ScaleBounds s p.1 p.2 u (defect p.1 p.2) ∧
      A * (u ^ 2 - u₀ ^ 2) ≤ log ((2 : ℝ) ^ p.2) - L₀ ∧
      log ((2 : ℝ) ^ p.2) - L₀ ≤ B * (u ^ 2 - u₀ ^ 2) ∧ Q p.1 p.2
  let Step (p q : ℕ × ℕ) : Prop :=
    let u := coefficient p.1 p.2
    let u' := coefficient q.1 q.2
    p.1 < q.1 ∧ 1 ≤ u' ^ 2 - u ^ 2 ∧
      log ((3 : ℝ) ^ q.1 / (3 : ℝ) ^ p.1) + offset u' + log 4 ≤ 2 * u ^ (7 / 4 : ℝ)
  have hgood₀ : Good (k₀, n₀) := by
    simp [Good, u₀, L₀, hbase, hQ]
  have hwindow {p} (hp : Good p) := log_window hu₀ hp.1 hA hc hcA hC
    hinitL hinitU hp.2.2.1 hp.2.2.2.1
  have hnext (p : ℕ × ℕ) (hp : Good p) : ∃ q, Good q ∧ Step p q := by
    obtain ⟨k', n', hk, hu, hinc, hl, hh, hgap, hnew, hQnew⟩ :=
      hstep p.1 p.2 hp.2.2.2.2 (hstart.trans hp.1) hp.2.1 (hwindow hp).1 (hwindow hp).2
    rw [log_div (by positivity) (by positivity)] at hl hh
    refine ⟨(k', n'), ⟨hp.1.trans hu, hnew, ?_, ?_, hQnew⟩, hk, hinc, hgap⟩
    · dsimp only
      have h := hp.2.2.1
      linarith
    · dsimp only
      have h := hp.2.2.2.1
      linarith
  let iteration : ℕ → {p : ℕ × ℕ // Good p} :=
    Nat.rec ⟨(k₀, n₀), hgood₀⟩ fun _ p =>
      ⟨(hnext p.1 p.2).choose, (hnext p.1 p.2).choose_spec.1⟩
  let k (j : ℕ) := (iteration j).1.1
  let n (j : ℕ) := (iteration j).1.2
  let u (j : ℕ) := coefficient (k j) (n j)
  have hgood (j : ℕ) : Good (k j, n j) := (iteration j).2
  have hsteps (j : ℕ) : Step (k j, n j) (k (j + 1), n (j + 1)) := by
    simpa only [k, n, Prod.eta] using (hnext (iteration j).1 (iteration j).2).choose_spec.2
  have hkmono : StrictMono k := strictMono_nat_of_lt_succ fun j => (hsteps j).1
  have hku (j : ℕ) : j ≤ k j := hkmono.id_le j
  have hside {j l : ℕ} (hj : U * J ^ 2 ≤ log ((3 : ℝ) ^ l)) (hl : k j ≤ l) (hl' : log ((3 : ℝ) ^ l) ≤
      log ((3 : ℝ) ^ k (j + 1)) + offset (u (j + 1))) :
      L * (u j) ^ 2 ≤ log ((3 : ℝ) ^ l) ∧ log ((3 : ℝ) ^ l) ≤ U * (u j) ^ 2 := by
    have hu : 1 ≤ u j := hu₀.trans (hgood j).1
    have hu' : 0 < u j := by linarith
    have hlog := log_cutoff_bounds hu' (hgood j).2.1.radius_lower
      (hgood j).2.1.radius_upper
    have hL₀ : 0 ≤ L₀ := log_nonneg (one_le_pow₀ (by norm_num))
    have hlogu : log (u j) ≤ u j := by linarith [log_le_sub_one_of_pos hu']
    have hscaled := mul_le_mul_of_nonneg_left hlogu (Nat.cast_nonneg s)
    have hupp : log ((3 : ℝ) ^ l) ≤ U * (u j) ^ 2 := by
      refine hl'.trans ?_
      have hup := (hwindow (hgood j)).2
      have hgap := (hsteps j).2.2
      rw [log_div (by positivity) (by positivity)] at hgap
      have h7 := rpow_le_sq (u := u j) hu (by norm_num : (7 / 4 : ℝ) ≤ 2)
      have hslog : 0 ≤ (s : ℝ) * log (u j) := mul_nonneg (by positivity) (log_nonneg hu)
      have hlog2 := log_pos (by norm_num : (1 : ℝ) < 2)
      have hu2 : 1 ≤ (u j) ^ 2 := one_le_pow₀ hu
      have h2 := mul_le_mul_of_nonneg_left hu2 hlog2.le
      dsimp only [U]
      linarith [hlog.1, log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have huJ : J ≤ u j := le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
      hu'.le (le_of_mul_le_mul_left (hj.trans hupp) hU)
    have hnon : 0 ≤ A * W + log (5 / 2) + 1 := by positivity
    have hterm := mul_le_mul_of_nonneg_right hu hnon
    have hJ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huJ (by positivity : 0 ≤ A / 2)) hu'.le
    have hid : (A / 2) * J = A + (A * W + (s : ℝ) + log (5 / 2) + 1) := by
      dsimp only [J]
      field_simp [hA.ne']
    rw [hid] at hJ
    have hextra := mul_nonneg hA.le hu'.le
    have hcomparison := (hgood j).2.2.1
    have hlower : L * (u j) ^ 2 ≤ log ((3 : ℝ) ^ k j) := by
      dsimp only [L]
      nlinarith only [hlog.2, hcomparison, hJ, hterm, hextra, hscaled, hL₀, hu,
        mul_le_mul_of_nonneg_left hsq hA.le]
    have h₁ := log_le_log (show 0 < (3 : ℝ) ^ k j by positivity)
      (pow_le_pow_right₀ (by norm_num) hl)
    exact ⟨hlower.trans h₁, hupp⟩
  let side (j : ℕ) := log ((3 : ℝ) ^ k j) + offset (u j)
  have hside_ge (j : ℕ) : log ((3 : ℝ) ^ j) ≤ side j :=
    (log_le_log (by positivity) (pow_le_pow_right₀ (by norm_num) (hku j))).trans
      (le_add_of_nonneg_right (hoff _ (hu₀.trans (hgood j).1)))
  intro l hl
  have hlarge : max (W + log 2 + O) (U * J ^ 2) ≤ log ((3 : ℝ) ^ l) := by
    rw [log_pow]
    exact (div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 3))).mp
      (hl₀.le.trans (by exact_mod_cast hl))
  have hcover : ∃ j, side j ≤ log ((3 : ℝ) ^ l) ∧ log ((3 : ℝ) ^ l) < side (j + 1) := by
    have hl' : side 0 ≤ log ((3 : ℝ) ^ l) := by
      change log ((3 : ℝ) ^ k₀) + offset u₀ ≤ _
      have hcut := log_cutoff_bounds (zero_lt_one.trans_le hu₀)
        hbase.radius_lower hbase.radius_upper
      have hbase' : 1 + log ((2 : ℝ) ^ n₀) ≤ W := hinitU.trans hsq
      linarith only [hcut.1, mul_nonneg (Nat.cast_nonneg s) (log_nonneg hu₀),
        hbase', hoff₀, (le_max_left _ _).trans hlarge]
    have h : ∃ j, log ((3 : ℝ) ^ l) < side j := by
      refine ⟨l + 1, lt_of_lt_of_le ?_ (hside_ge (l + 1))⟩
      exact log_lt_log (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
    have hmin := Nat.find_spec h
    have hn : Nat.find h ≠ 0 := by
      intro he
      rw [he] at hmin
      exact (not_lt.mpr hl') hmin
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hn
    refine ⟨i, le_of_not_gt (Nat.find_min h (show i < Nat.find h by omega)), ?_⟩
    simpa only [hi, Nat.succ_eq_add_one, Nat.add_assoc] using hmin
  obtain ⟨j, hgap, hlj'⟩ := hcover
  have hu : 1 ≤ u j := hu₀.trans (hgood j).1
  have hlj : k j ≤ l := by
    by_contra! hk
    have hlt := log_lt_log (by positivity : 0 < (3 : ℝ) ^ l)
      (pow_lt_pow_right₀ (by norm_num) hk)
    exact (not_lt.mpr hgap) (hlt.trans_le (le_add_of_nonneg_right (hoff _ hu)))
  have hs0 := hside ((le_max_right _ _).trans hlarge) hlj hlj'.le
  have hdata : ∃ m, let v := coefficient l m
      u j / 2 ≤ v ∧ v ≤ 2 * u j ∧
      (u j) ^ s / 2 ≤ (2 : ℝ) ^ m / (3 : ℝ) ^ l ∧
      (2 : ℝ) ^ m / (3 : ℝ) ^ l ≤ (5 / 2) * (u j) ^ s ∧
      0 ≤ defect l m ∧ defect l m ≤ (D + 1) * (u j) ^ (-(1 / 2) : ℝ) ∧ Q' l m := by
    rcases hlj.eq_or_lt with hEq | hlt
    · subst l
      have hg := (hgood j).2.1
      refine ⟨n j, by dsimp [u]; linarith, by dsimp [u]; linarith,
        hg.radius_lower, hg.radius_upper.le, hg.defect_nonneg, hg.defect_le.trans ?_,
        hQQ _ _ (hgood j).2.2.2.2⟩
      exact le_mul_of_one_le_left (rpow_nonneg (by linarith) _) (by linarith)
    · obtain ⟨m, hrl, hrh⟩ := exists_dyadic_cutoff l s hu
      have hmc := log_at_intermediate_scale (show 0 < u j by linarith) hlt
        (hgood j).2.1.radius_lower (hgood j).2.1.radius_upper hrl hrh
      have hupp := (hsteps j).2.2
      have hside' : log ((3 : ℝ) ^ l / (3 : ℝ) ^ k j) + log 4 ≤ 2 * u j ^ (7 / 4 : ℝ) := by
        rw [log_div (by positivity) (by positivity)] at hupp ⊢
        dsimp only [side] at hlj'
        linarith only [hupp, hlj']
      have hlow : offset (u j) ≤ log ((3 : ℝ) ^ l / (3 : ℝ) ^ k j) := by
        rw [log_div (by positivity) (by positivity)]
        dsimp only [side] at hgap
        linarith only [hgap]
      have hwin := hwindow (hgood j)
      have h := hbetween (k j) (n j) l m (hgood j).2.2.2.2 (hstart.trans (hgood j).1) (hgood j).2.1
        hwin.1 hwin.2 hlt hmc.1 (by linarith only [hlow, hmc.2.2])
        (hmc.2.1.le.trans hside') hrl hrh
      refine ⟨m, h.1, h.2.1, ?_, ?_, h.2.2.1, h.2.2.2.1.trans ?_, h.2.2.2.2⟩
      · linarith [pow_nonneg (show 0 ≤ u j by linarith) s]
      · linarith [pow_nonneg (show 0 ≤ u j by linarith) s]
      · exact mul_le_mul_of_nonneg_right (by linarith) (rpow_nonneg (by linarith) _)
  obtain ⟨m, hv, hv', hr, hr', hd, hd', hQ'⟩ := hdata
  refine ⟨m, ?_⟩
  let v := coefficient l m
  change u j / 2 ≤ v at hv
  change v ≤ 2 * u j at hv'
  have hv0 : 0 < v := by linarith
  have hu0 : 0 ≤ u j := by linarith
  have hLsqrt := sqrt_pos.2 hL
  have hrootU := sqrt_le_sqrt hs0.2
  have hrootL := sqrt_le_sqrt hs0.1
  rw [sqrt_mul hU.le, sqrt_sq hu0] at hrootU
  rw [sqrt_mul hL.le, sqrt_sq hu0] at hrootL
  have hK1 : 2 * sqrt U ≤ K := by
    dsimp [K]
    linarith [div_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hLsqrt.le,
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s]
  have hK2 : 2 / sqrt L ≤ K := by
    dsimp [K]
    linarith [sqrt_nonneg U, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s]
  have hK3 : 5 * (2 : ℝ) ^ s ≤ K := by
    dsimp [K]
    linarith [sqrt_nonneg U, div_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hLsqrt.le]
  have hK4 : 2 * (D + 1) ≤ K := by
    dsimp [K]
    linarith [sqrt_nonneg U, div_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hLsqrt.le,
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s]
  have hscomp : v ^ s ≤ (2 : ℝ) ^ s * (u j) ^ s := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hv0.le hv' _
  have hscomp' : (u j) ^ s ≤ (2 : ℝ) ^ s * v ^ s := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hu0 (by linarith) _
  have hpow : (u j) ^ (-(1 / 2) : ℝ) ≤ 2 * v ^ (-(1 / 2) : ℝ) := by
    have h := rpow_le_rpow_of_nonpos hv0 hv' (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
    rw [mul_rpow (by norm_num) hu0] at h
    have hc : 1 / 2 ≤ (2 : ℝ) ^ (-(1 / 2) : ℝ) := by
      rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_eq_one_div,
        le_div_iff₀ (rpow_pos_of_pos (by norm_num) _)]
      have htwo := (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show (1 / 2 : ℝ) ≤ 1 by norm_num)).trans_eq (rpow_one _)
      linarith
    have hh := mul_le_mul_of_nonneg_right hc (rpow_nonneg hu0 (-(1 / 2) : ℝ))
    linarith
  refine ⟨?_, ?_, ?_, ?_, hd, ?_, hQ'⟩
  · rw [inv_mul_eq_div, div_le_iff₀ hK]
    have h := mul_le_mul_of_nonneg_right hK1 hv0.le
    have h' := mul_le_mul_of_nonneg_left hv (sqrt_nonneg U)
    nlinarith only [hrootU, h, h']
  · have h := (div_le_iff₀ hLsqrt).mp hK2
    have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ u j by linarith)
    have h'' := mul_le_mul_of_nonneg_left hrootL hK.le
    nlinarith only [hv', h', h'']
  · rw [inv_mul_eq_div, div_le_iff₀ hK]
    have h := mul_le_mul_of_nonneg_right (show 2 * (2 : ℝ) ^ s ≤ K by linarith)
      (show 0 ≤ (2 : ℝ) ^ m / (3 : ℝ) ^ l by positivity)
    have h' := mul_le_mul_of_nonneg_left hr (show 0 ≤ (2 : ℝ) ^ s by positivity)
    nlinarith only [hscomp, h, h']
  · have h := mul_le_mul_of_nonneg_left hscomp' (show 0 ≤ (5 / 2 : ℝ) by norm_num)
    have h' := mul_le_mul_of_nonneg_right (show (5 / 2 : ℝ) * 2 ^ s ≤ K by linarith)
      (pow_nonneg hv0.le s)
    nlinarith only [hr', h, h']
  · exact hd'.trans ((mul_le_mul_of_nonneg_left hpow (by linarith)).trans (by
      rw [← mul_assoc, mul_comm (D + 1)]
      exact mul_le_mul_of_nonneg_right hK4 (rpow_nonneg hv0.le _)))


/-- Iterate the completed comparisons and choose a cutoff at every sufficiently
large triadic side. The two comparison estimates are local in the indices.
The hypothesis on the intermediate side is the consequence of comparing a
single new mean matrix with the old normalization. -/
theorem exists_eventually_cell_bounds_of_offset
    (offset : ℝ → ℝ) (hoff : ∀ u, 1 ≤ u → 0 ≤ offset u)
    (coefficient defect : ℕ → ℕ → ℝ) (s k₀ n₀ : ℕ) {S A B c C D : ℝ}
    (hS : 2 ≤ S) (hA : 0 < A) (hD : 0 ≤ D)
    (hc : c ≤ 1 / 8) (hcA : c ≤ A / 2) (hC : max 1 B ≤ C)
    (hstart : S ≤ coefficient k₀ n₀)
    (hbase : ScaleBounds s k₀ n₀ (coefficient k₀ n₀) (defect k₀ n₀))
    (hinitL : (coefficient k₀ n₀) ^ (3 / 2 : ℝ) / 2 ≤ 1 + log ((2 : ℝ) ^ n₀))
    (hinitU : 1 + log ((2 : ℝ) ^ n₀) ≤ (coefficient k₀ n₀) ^ 2)
    (hstep : ∀ k n,
      let u := coefficient k n
      S ≤ u → ScaleBounds s k n u (defect k n) →
      c * u ^ (3 / 2 : ℝ) ≤ 1 + log ((2 : ℝ) ^ n) →
      1 + log ((2 : ℝ) ^ n) ≤ C * u ^ 2 →
      ∃ k' n', let u' := coefficient k' n'
        k < k' ∧ u ≤ u' ∧ 1 ≤ u' ^ 2 - u ^ 2 ∧
        A * (u' ^ 2 - u ^ 2) ≤ log ((2 : ℝ) ^ n' / (2 : ℝ) ^ n) ∧
        log ((2 : ℝ) ^ n' / (2 : ℝ) ^ n) ≤ B * (u' ^ 2 - u ^ 2) ∧
        log ((3 : ℝ) ^ k' / (3 : ℝ) ^ k) + offset u' + log 4 ≤ 2 * u ^ (7 / 4 : ℝ) ∧
        ScaleBounds s k' n' u' (defect k' n'))
    (hbetween : ∀ k n j m,
      let u := coefficient k n
      S ≤ u → ScaleBounds s k n u (defect k n) →
      c * u ^ (3 / 2 : ℝ) ≤ 1 + log ((2 : ℝ) ^ n) →
      1 + log ((2 : ℝ) ^ n) ≤ C * u ^ 2 →
      k < j → 0 < log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) →
      offset u - log (5 / 2) ≤ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) →
      log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ≤ 2 * u ^ (7 / 4 : ℝ) →
      u ^ s ≤ (2 : ℝ) ^ m / (3 : ℝ) ^ j →
      (2 : ℝ) ^ m / (3 : ℝ) ^ j < 2 * u ^ s →
      u / 2 ≤ coefficient j m ∧ coefficient j m ≤ 2 * u ∧
        0 ≤ defect j m ∧ defect j m ≤ D * u ^ (-(1 / 2) : ℝ)) :
    ∃ K > (0 : ℝ), ∃ k₁ : ℕ, ∀ k ≥ k₁, ∃ n : ℕ,
      let u := coefficient k n
      K⁻¹ * sqrt (log ((3 : ℝ) ^ k)) ≤ u ∧
      u ≤ K * sqrt (log ((3 : ℝ) ^ k)) ∧
      K⁻¹ * u ^ s ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k ∧
      (2 : ℝ) ^ n / (3 : ℝ) ^ k ≤ K * u ^ s ∧
      0 ≤ defect k n ∧ defect k n ≤ K * u ^ (-(1 / 2) : ℝ) := by
  obtain ⟨K, _, hK, l₀, hr⟩ := exists_cell_bounds_with_invariant offset hoff s
    ((coefficient k₀ n₀) ^ 2) (offset (coefficient k₀ n₀)) (by positivity) (le_refl (0 : ℝ))
    hA hD hc hcA hC
  have h := hr coefficient defect (fun _ _ => True) (fun _ _ => True) k₀ n₀ hS hstart
    le_rfl le_rfl hbase hinitL hinitU trivial (fun _ _ h => h)
  simp only [true_implies, and_true] at h
  exact ⟨K, hK, l₀, h hstep hbetween⟩

/-- Iterate the completed comparisons and choose a cutoff at every sufficiently
large triadic side. The two comparison estimates are local in the indices.
The hypothesis on the intermediate side is the consequence of comparing a
single new mean matrix with the old normalization. -/
theorem exists_eventually_cell_bounds
    (coefficient defect : ℕ → ℕ → ℝ) (s k₀ n₀ : ℕ) {S A B c C D : ℝ}
    (hS : 2 ≤ S) (hA : 0 < A) (hD : 0 ≤ D)
    (hc : c ≤ 1 / 8) (hcA : c ≤ A / 2) (hC : max 1 B ≤ C)
    (hstart : S ≤ coefficient k₀ n₀)
    (hbase : ScaleBounds s k₀ n₀ (coefficient k₀ n₀) (defect k₀ n₀))
    (hinitL : (coefficient k₀ n₀) ^ (3 / 2 : ℝ) / 2 ≤ 1 + log ((2 : ℝ) ^ n₀))
    (hinitU : 1 + log ((2 : ℝ) ^ n₀) ≤ (coefficient k₀ n₀) ^ 2)
    (hstep : ∀ k n,
      let u := coefficient k n
      S ≤ u → ScaleBounds s k n u (defect k n) →
      c * u ^ (3 / 2 : ℝ) ≤ 1 + log ((2 : ℝ) ^ n) →
      1 + log ((2 : ℝ) ^ n) ≤ C * u ^ 2 →
      ∃ k' n', let u' := coefficient k' n'
        k < k' ∧ u ≤ u' ∧ 1 ≤ u' ^ 2 - u ^ 2 ∧
        A * (u' ^ 2 - u ^ 2) ≤ log ((2 : ℝ) ^ n' / (2 : ℝ) ^ n) ∧
        log ((2 : ℝ) ^ n' / (2 : ℝ) ^ n) ≤ B * (u' ^ 2 - u ^ 2) ∧
        log ((3 : ℝ) ^ k' / (3 : ℝ) ^ k) + log 4 ≤ 2 * u ^ (7 / 4 : ℝ) ∧
        ScaleBounds s k' n' u' (defect k' n'))
    (hbetween : ∀ k n j m,
      let u := coefficient k n
      S ≤ u → ScaleBounds s k n u (defect k n) →
      c * u ^ (3 / 2 : ℝ) ≤ 1 + log ((2 : ℝ) ^ n) →
      1 + log ((2 : ℝ) ^ n) ≤ C * u ^ 2 →
      k < j → 0 < log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) →
      log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ≤ 2 * u ^ (7 / 4 : ℝ) →
      u ^ s ≤ (2 : ℝ) ^ m / (3 : ℝ) ^ j →
      (2 : ℝ) ^ m / (3 : ℝ) ^ j < 2 * u ^ s →
      u / 2 ≤ coefficient j m ∧ coefficient j m ≤ 2 * u ∧
        0 ≤ defect j m ∧ defect j m ≤ D * u ^ (-(1 / 2) : ℝ)) :
    ∃ K > (0 : ℝ), ∃ k₁ : ℕ, ∀ k ≥ k₁, ∃ n : ℕ,
      let u := coefficient k n
      K⁻¹ * sqrt (log ((3 : ℝ) ^ k)) ≤ u ∧
      u ≤ K * sqrt (log ((3 : ℝ) ^ k)) ∧
      K⁻¹ * u ^ s ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k ∧
      (2 : ℝ) ^ n / (3 : ℝ) ^ k ≤ K * u ^ s ∧
      0 ≤ defect k n ∧ defect k n ≤ K * u ^ (-(1 / 2) : ℝ) := by
  apply exists_eventually_cell_bounds_of_offset (fun _ => 0) (fun _ _ => le_rfl)
    coefficient defect s k₀ n₀ hS hA hD hc hcA hC hstart hbase hinitL hinitU
  · simpa only [add_zero] using hstep
  · intro k n j m u hu hb hl hh hj hlog _ hlog' hr hr'
    exact hbetween k n j m hu hb hl hh hj hlog hlog' hr hr'

/-- Choose the initial side and cutoff at symmetric rate ν. -/
theorem exists_initial_triadic_dyadic (s : ℕ) {ν : ℝ}
    (hν : 1 ≤ ν) (hs : (s : ℝ) ≤ sqrt ν) :
    ∃ k n : ℕ, ν ^ s ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k ∧
      (2 : ℝ) ^ n / (3 : ℝ) ^ k < 2 * ν ^ s ∧
      ν ^ (3 / 2 : ℝ) ≤ log ((2 : ℝ) ^ n) ∧
      log ((2 : ℝ) ^ n) < ν ^ (3 / 2 : ℝ) + log 6 := by
  have hν0 : 0 < ν := by linarith
  have hmul : ν ^ (3 / 2 : ℝ) = ν * sqrt ν := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      rpow_add hν0, rpow_one, sqrt_eq_rpow]
  have hslog : (s : ℝ) * log ν ≤ ν ^ (3 / 2 : ℝ) := by
    rw [hmul]
    have hs₀ : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
    have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hν0) hs₀
    have h₂ := mul_le_mul_of_nonneg_right hs hν0.le
    nlinarith only [h₁, h₂, hs₀]
  obtain ⟨k, hk, hk'⟩ := exists_pow_ge_lt_mul (b := 3) (by norm_num)
    (one_le_exp (sub_nonneg.mpr hslog))
  obtain ⟨n, hn, hn'⟩ := exists_dyadic_cutoff k s hν
  have hlow := log_le_log (exp_pos _) hk
  have hhigh := log_lt_log (show 0 < (3 : ℝ) ^ k by positivity) hk'
  rw [log_exp] at hlow
  rw [log_mul (by norm_num) (exp_ne_zero _), log_exp] at hhigh
  have hl := log_le_log (show 0 < ν ^ s by positivity) hn
  have hh := log_lt_log (show 0 < (2 : ℝ) ^ n / (3 : ℝ) ^ k by positivity) hn'
  rw [log_div (by positivity) (by positivity)] at hl hh
  rw [log_mul (by norm_num) (by positivity)] at hh
  have h6 : log (6 : ℝ) = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
  simp only [log_pow] at hlow hhigh hl hh ⊢
  exact ⟨k, n, hn, hn', by linarith, by linarith⟩

/-- A fixed number of short comparisons reduces the defect after a long
comparison. Each short interval may have its own (smaller) error. -/
theorem exists_short_comparison_count {θ C : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hC : 0 ≤ C) :
    ∃ T : ℕ, ∀ {ε : ℝ}, 0 ≤ ε → ∀ d : ℕ → ℝ,
      d 0 ≤ C * ε →
      (∀ j < T, d (j + 1) ≤ θ * d j + (1 - θ) * ε / 8) →
      d T ≤ ε / 4 := by
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one
    (show 0 < 1 / (8 * (C + 1)) by positivity) hθ'
  have hCT : θ ^ T * C ≤ 1 / 8 := by
    have hMul := (lt_div_iff₀ (show 0 < 8 * (C + 1) by positivity)).mp hT
    have hPow : 0 ≤ θ ^ T := pow_nonneg hθ T
    nlinarith only [hMul, hPow]
  refine ⟨T, ?_⟩
  intro ε hε d hd hd'
  have hRec : ∀ j ≤ T, d j ≤ θ ^ j * C * ε + ε / 8 := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [pow_zero, one_mul]
      linarith
    | succ j hj =>
      intro h
      have hstep := hd' j (by omega)
      have hbound := mul_le_mul_of_nonneg_left (hj (by omega)) hθ
      rw [pow_succ]
      nlinarith only [hstep, hbound]
  have hLast := mul_le_mul_of_nonneg_right hCT hε
  linarith [hRec T le_rfl]

end SquareIce.FiniteCell.ScaleIteration
