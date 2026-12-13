import Mathlib.Analysis.Complex.ExponentialBounds
import SquareIce.Analysis.Occupation.OccupationScalesBase

/-! # The scales in Proposition 6.13 and Lemma 6.14 -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Filter Set
open scoped Topology
open SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem occupation_side_sq_le {s w T r A : ℝ}
    (hA : 0 < A) (hT : 0 < T) (hs : 1 ≤ s) (hw : s ≤ w) (hr : 0 ≤ r)
    (hr' : r ≤ 3 * (Real.sqrt T * w ^ (-A))) :
    r ^ 2 / T ≤ 9 * s ^ (-2 * A) := by
  apply (div_le_iff₀ hT).2
  have ht := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hs) hw (neg_nonpos.mpr hA.le)
  have hl := hr'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ht (Real.sqrt_nonneg _)) (by norm_num : (0 : ℝ) ≤ 3))
  refine (pow_le_pow_left₀ hr hl 2).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hT.le, show -2 * A = -A * ((2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_mul_natCast (zero_le_one.trans hs)]
  ring

private theorem occupation_cutoff_sq_le {s T r R A J : ℝ} (x : ℕ)
    (hT : 0 < T) (hs : 1 ≤ s) (hR : 0 ≤ R)
    (hr : r ^ 2 / T ≤ 9 * s ^ (-2 * A))
    (hup : R ≤ 2 * (J * r * s ^ x)) :
    R ^ 2 / T ≤ 36 * J ^ 2 * s ^ (2 * ((x : ℝ) - A)) := by
  have hs₀ := zero_lt_one.trans_le hs
  calc
    _ ≤ (2 * (J * r * s ^ x)) ^ 2 / T :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hR hup 2) hT.le
    _ = (4 * J ^ 2 * (s ^ x) ^ 2) * (r ^ 2 / T) := by ring
    _ ≤ (4 * J ^ 2 * (s ^ x) ^ 2) * (9 * s ^ (-2 * A)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by
      rw [show 2 * ((x : ℝ) - A) = (x : ℝ) * ((2 : ℕ) : ℝ) + -2 * A by push_cast; ring,
        Real.rpow_add hs₀, Real.rpow_mul_natCast hs₀.le, Real.rpow_natCast]
      ring

private theorem occupation_cutoff_log_le {s w t r R A J : ℝ} (x : ℕ)
    (hJ : 1 ≤ J) (hA : 0 < A) (hs : 1 ≤ s) (hw : s ≤ w) (hw' : w ≤ 2 * s)
    (hr : 1 ≤ r) (hrt : r ≤ t) (hmin : t * w ^ (-A) ≤ r)
    (hrR : r ≤ R) (hup : R ≤ 2 * (J * r * s ^ x)) :
    |Real.log (t / R)| ≤ (2 * J + x + 2 * A) * Real.log (2 + s) := by
  have hs₀ := zero_lt_one.trans_le hs
  have hw₀ := hs₀.trans_le hw
  have hr₀ := zero_lt_one.trans_le hr
  have ht := hr₀.trans_le hrt
  have hR := hr₀.trans_le hrR
  have hl : 1 ≤ Real.log (2 + s) :=
    (Real.le_log_iff_exp_le (by positivity)).2 (by linarith [Real.exp_one_lt_three])
  have hls := Real.log_le_log hs₀ (show s ≤ 2 + s by linarith)
  have htw := Real.log_le_log (by positivity) hmin
  rw [Real.log_mul ht.ne' (by positivity), Real.log_rpow hw₀] at htw
  have hlw : Real.log w ≤ 2 * Real.log (2 + s) := by
    have h := Real.log_le_log hw₀ hw'
    rw [Real.log_mul (by norm_num) hs₀.ne'] at h
    linarith only [h, hls, Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ 2 + s by linarith)]
  have hlR : Real.log R ≤ Real.log (2 * J) + Real.log r + x * Real.log s := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) hr₀.ne',
      ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log hR (hup.trans_eq (by ring))
  have hJlog := (Real.log_le_self (show 0 ≤ 2 * J by positivity)).trans
    (le_mul_of_one_le_right (by positivity) hl)
  rw [Real.log_div ht.ne' hR.ne', abs_le]
  constructor
  · linarith only [hlR, hJlog, Real.log_le_log hr₀ hrt,
      mul_le_mul_of_nonneg_left hls (Nat.cast_nonneg x), mul_nonneg hA.le (zero_le_one.trans hl)]
  · linarith only [htw, Real.log_le_log hr₀ hrR, mul_le_mul_of_nonneg_left hlw hA.le,
      mul_nonneg (show (0 : ℝ) ≤ 2 * J + x by positivity) (zero_le_one.trans hl)]

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)

include S hS P hmix

/-- We use the least triadic side at each dyadic time and the least dyadic
cutoff from Proposition 6.9. The bounds are uniform in the time index. -/
theorem exists_planar_occupation_scales {A : ℝ} (hA : 0 < A) (x : ℕ) {J : ℝ} (hJ : 1 ≤ J) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let T := (2 : ℝ) ^ n
      let r := occupationSide plane.model A n
      let s := occupationScale plane.model A n
      1 ≤ s ∧ c * n ≤ s ^ 2 ∧ s ^ 2 ≤ C * n ∧ (r : ℝ) ^ 2 / T ≤ C * s ^ (-2 * A) ∧
        ∀ R : ℝ, IsLeast {v : ℝ | (∃ m : ℕ, v = 2 ^ m) ∧ J * r * s ^ x ≤ v} R →
          R ^ 2 / T ≤ C * s ^ (2 * ((x : ℝ) - A)) ∧
          |Real.log (Real.sqrt T / R)| ≤ C * Real.log (2 + s) := by
  obtain ⟨B, hB, hb⟩ := exists_planar_real_energy_bounds plane S hS P hmix
  obtain ⟨H, _, hh⟩ := exists_occupation_energy_error plane S hS P hmix hA
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let C := 9 + B * Real.log 2 + 36 * J ^ 2 + (2 * J + x + 2 * A)
  have hC₁ : 9 ≤ C := by
    dsimp only [C]
    linarith [mul_nonneg hB.le h₂.le, sq_nonneg J, Nat.cast_nonneg (α := ℝ) x]
  have hC₂ : B * Real.log 2 ≤ C := by
    dsimp only [C]; linarith [sq_nonneg J, Nat.cast_nonneg (α := ℝ) x]
  have hC₃ : 36 * J ^ 2 ≤ C := by
    dsimp only [C]; linarith [mul_nonneg hB.le h₂.le, Nat.cast_nonneg (α := ℝ) x]
  have hC₄ : 2 * J + x + 2 * A ≤ C := by
    dsimp only [C]; linarith [mul_nonneg hB.le h₂.le, sq_nonneg J]
  refine ⟨Real.log 2 / (4 * B), C, by positivity, by linarith only [hC₁], ?_⟩
  filter_upwards [eventually_occupationSide_bounds plane S hS P hmix hA,
    (tendsto_occupationSide plane S hS P hmix hA).eventually hb, hh,
    (tendsto_occupationScale plane S hS P hmix hA).eventually (eventually_ge_atTop (H * (1 + A)))]
    with n hn hnr hen hnh
  intro T r s
  let t := Real.sqrt T
  let w := Real.sqrt (planarCumulativeEnergy plane.model t)
  have hr : 1 ≤ (r : ℝ) := by exact_mod_cast (show 0 < r from occupationSide_pos plane.model A n)
  have hT : 0 < T := by dsimp only [T]; positivity
  obtain ⟨hs, hsw, _, hw⟩ := hen
  change 1 ≤ s at hs
  have hs₀ := zero_lt_one.trans_le hs
  have hw₂ : w ≤ 2 * s := hw.trans (by change H * (1 + A) ≤ s at hnh; linarith only [hnh])
  obtain ⟨hlog, hrt, hrr⟩ := hn
  have ht : Real.log t = n * Real.log 2 / 2 := by
    dsimp only [t, T]
    rw [Real.log_sqrt (by positivity), Real.log_pow]
  have hs₂ : s ^ 2 = planarCumulativeEnergy plane.model r := Real.sq_sqrt (zero_le_one.trans hnr.1)
  have hr₂ := occupation_side_sq_le hA hT hs hsw (zero_le_one.trans hr) hrr
  refine ⟨hs, ?_, ?_, hr₂.trans (mul_le_mul_of_nonneg_right hC₁ (Real.rpow_nonneg hs₀.le _)), ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), hs₂]
    change Real.log t / 2 ≤ Real.log (r : ℝ) at hlog
    linarith only [hlog, ht, hnr.2.1]
  · have hlt : Real.log (r : ℝ) ≤ Real.log t := Real.log_le_log (zero_lt_one.trans_le hr) hrt
    have hu : Real.log (r : ℝ) ≤ Real.log 2 * n := by
      linarith only [hlt, ht, mul_nonneg h₂.le (Nat.cast_nonneg (α := ℝ) n)]
    rw [hs₂]
    exact hnr.2.2.trans ((mul_le_mul_of_nonneg_left hu hB.le).trans
      ((mul_assoc B _ _).symm.trans_le (mul_le_mul_of_nonneg_right hC₂ (by positivity))))
  intro R hR
  have hbase : (r : ℝ) ≤ J * r * s ^ x :=
    (le_mul_of_one_le_left (zero_le_one.trans hr) hJ).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hJ) (zero_le_one.trans hr)) (one_le_pow₀ hs))
  obtain ⟨m, hm, hm'⟩ := exists_least_rate_cutoff (J * r * s ^ x)
  have hup := (hR.2 (show (2 : ℝ) ^ m ∈ _ from ⟨⟨m, rfl⟩, hm.1⟩)).trans (hm' (hr.trans hbase))
  have hrR := hbase.trans hR.1.2
  refine ⟨(occupation_cutoff_sq_le x hT hs ((zero_le_one.trans hr).trans hrR) hr₂ hup).trans
    (mul_le_mul_of_nonneg_right hC₃ (Real.rpow_nonneg hs₀.le _)), ?_⟩
  exact (occupation_cutoff_log_le x hJ hA hs hsw hw₂ hr hrt
    (occupationSide_isLeast plane.model A n).1.1.2 hrR hup).trans
    (mul_le_mul_of_nonneg_right hC₄ (Real.log_nonneg (by linarith only [hs])))


/-- By the comparison with $\sqrt n$, every power with exponent below
$-2$ is summable. -/
theorem summable_occupationScale_rpow {A p : ℝ} (hA : 0 < A) (hp : p < -2) :
    Summable (fun n : ℕ => occupationScale plane.model A n ^ p) := by
  obtain ⟨c, _, hc, _, h⟩ := exists_planar_occupation_scales plane S hS P hmix hA 1 le_rfl
  have hseries : Summable (fun n : ℕ => (n : ℝ) ^ (p / 2)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  apply Summable.of_norm_bounded_eventually_nat (hseries.mul_left (c ^ (p / 2)))
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn₁
  let s := occupationScale plane.model A n
  have hs : 0 ≤ s := zero_le_one.trans hn.1
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn₁)
  change ‖s ^ p‖ ≤ c ^ (p / 2) * (n : ℝ) ^ (p / 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs _), ← Real.mul_rpow hc.le hpos.le]
  have he : (s ^ 2) ^ (p / 2) = s ^ p := by
    rw [← Real.rpow_natCast_mul hs]
    push_cast
    ring_nf
  exact he.symm.trans_le (Real.rpow_le_rpow_of_nonpos (by positivity) hn.2.1 (by linarith))

theorem summable_occupationScale_neg_twelve {A : ℝ} (hA : 0 < A) :
    Summable (fun n : ℕ => occupationScale plane.model A n ^ (-12 : ℝ)) :=
  summable_occupationScale_rpow plane S hS P hmix hA (by norm_num)

/-- We pass from the logarithmic rate in the density means to the deviation
threshold in Proposition 6.13. -/
theorem exists_occupation_log_decay {A a δ : ℝ} (hA : 0 < A) (ha : 0 < a) (hδ : δ < a) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Real.log (occupationSide plane.model A n) ^ (-a) ≤
        C * occupationScale plane.model A n ^ (-δ) := by
  obtain ⟨B, hB, hb⟩ := exists_planar_real_energy_bounds plane S hS P hmix
  refine ⟨B ^ a, Real.rpow_pos_of_pos hB _, ?_⟩
  filter_upwards [(tendsto_occupationSide plane S hS P hmix hA).eventually hb,
    (tendsto_occupationScale plane S hS P hmix hA).eventually (eventually_ge_atTop 1)]
    with n hn hs
  let s := occupationScale plane.model A n
  let r := (occupationSide plane.model A n : ℝ)
  have hl : s ^ 2 ≤ B * Real.log r := (Real.sq_sqrt (zero_le_one.trans hn.1)).trans_le hn.2.2
  have hls : s / B ≤ Real.log r := (div_le_iff₀ hB).2
    ((show s ≤ s ^ 2 by change 1 ≤ s at hs; nlinarith only [hs]).trans
      (hl.trans_eq (mul_comm _ _)))
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  calc
    _ ≤ (s / B) ^ (-a) := Real.rpow_le_rpow_of_nonpos (div_pos hs₀ hB) hls (neg_nonpos.mpr ha.le)
    _ = B ^ a * s ^ (-a) := by
      rw [Real.div_rpow hs₀.le hB.le, Real.rpow_neg hB.le, div_inv_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs (neg_le_neg hδ.le)) (Real.rpow_nonneg hB.le _)


end
end SquareIce.FiniteCell.ShortInterval
