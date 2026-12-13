import SquareIce.Analysis.Occupation.LocalScales

/-! # Triadic sides and the transverse energy for Proposition 6.13 -/

set_option autoImplicit false
set_option maxHeartbeats 400000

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

private theorem exists_triadic_above (u : ℝ) : ∃ k : ℕ, u ≤ (3 : ℝ) ^ k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt u (by norm_num : (1 : ℝ) < 3)
  exact ⟨k, hk.le⟩

private def triadicIndex (u : ℝ) := Nat.find (exists_triadic_above u)

private theorem triadicIndex_spec (u : ℝ) :
    IsLeast {k : ℕ | u ≤ (3 : ℝ) ^ k} (triadicIndex u) ∧
    (1 ≤ u → (3 : ℝ) ^ triadicIndex u ≤ 3 * u) := by
  let h := exists_triadic_above u
  refine ⟨⟨Nat.find_spec h, fun _ hj => Nat.find_min' h hj⟩, ?_⟩
  intro hu
  unfold triadicIndex
  cases he : Nat.find (exists_triadic_above u) with
  | zero => rw [pow_zero]; linarith
  | succ m =>
    have hm := lt_of_not_ge (Nat.find_min h (show m < Nat.find h by rw [he]; omega))
    rw [pow_succ]
    linarith

/-- We choose the least exponent of three at the threshold in Proposition 6.13. -/
def occupationIndex (D : StationaryModel) (A : ℝ) (n : ℕ) : ℕ :=
  triadicIndex (Real.sqrt ((2 : ℝ) ^ n) *
    Real.sqrt (planarCumulativeEnergy D (Real.sqrt ((2 : ℝ) ^ n))) ^ (-A))

abbrev occupationSide (D : StationaryModel) (A : ℝ) (n : ℕ) : ℕ :=
  3 ^ occupationIndex D A n

def occupationScale (D : StationaryModel) (A : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (planarCumulativeEnergy D (occupationSide D A n))

theorem occupationSide_isLeast (D : StationaryModel) (A : ℝ) (n : ℕ) :
    let t := Real.sqrt ((2 : ℝ) ^ n)
    let u := t * Real.sqrt (planarCumulativeEnergy D t) ^ (-A)
    IsLeast {v : ℝ | (∃ k : ℕ, v = 3 ^ k) ∧ u ≤ v} (occupationSide D A n : ℝ) ∧
      (1 ≤ u → (occupationSide D A n : ℝ) ≤ 3 * u) := by
  intro t u
  have he : (occupationSide D A n : ℝ) = (3 : ℝ) ^ triadicIndex u := by
    rw [occupationSide, Nat.cast_pow, Nat.cast_ofNat]; rfl
  rw [he]
  obtain ⟨h, h'⟩ := triadicIndex_spec u
  refine ⟨⟨⟨⟨_, rfl⟩, h.1⟩, ?_⟩, h'⟩
  rintro _ ⟨⟨k, rfl⟩, hk⟩
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (h.2 (show k ∈ _ from hk))

theorem occupationSide_pos (D : StationaryModel) (A : ℝ) (n : ℕ) :
    0 < occupationSide D A n := by unfold occupationSide; positivity

theorem occupationSide_odd (D : StationaryModel) (A : ℝ) (n : ℕ) :
    Odd (occupationSide D A n) := Odd.pow (by decide : Odd (3 : ℕ))

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)

include S hS P hmix

/-- We compare any real radius to a smaller triadic side and use monotonicity
of the transverse energy. For the upper bound we take the increment from one. -/
theorem exists_planar_real_energy_bounds :
    ∃ C > (0 : ℝ), ∀ᶠ t : ℝ in atTop,
      1 ≤ planarCumulativeEnergy plane.model t ∧
      Real.log t ≤ C * planarCumulativeEnergy plane.model t ∧
      planarCumulativeEnergy plane.model t ≤ C * Real.log t := by
  obtain ⟨B, hB, k₀, hk₀⟩ := exists_planar_side_energy_bound plane S hS P hmix
  obtain ⟨H, hH, hincr⟩ := exists_planar_energy_increment S hS
  let V := planarCumulativeEnergy plane.model
  let C := 2 * B + |V 1| + 2 * H
  have hc : 2 * B ≤ C := by dsimp only [C]; linarith [abs_nonneg (V 1)]
  refine ⟨C, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (3 * (3 : ℝ) ^ k₀),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * Real.log 3)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with t ht hk hl hl₁
  let k := triadicIndex (t / 3)
  let r := (3 : ℝ) ^ k
  obtain ⟨hr, hr'⟩ := triadicIndex_spec (t / 3)
  have hr₀ : t / 3 ≤ r := hr.1
  have hrt : r ≤ t := (hr' (by linarith)).trans_eq (by ring)
  have hki : k₀ ≤ k :=
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp (by linarith only [hk, hr₀])
  obtain ⟨hs, hb⟩ := hk₀ k hki
  rw [Nat.cast_pow, Nat.cast_ofNat] at hs hb
  have he : 0 < V r := Real.sqrt_pos.mp (zero_lt_one.trans_le hs)
  rw [Real.sq_sqrt he.le] at hb
  have h₁ : 1 ≤ V r := by
    rw [← Real.sq_sqrt he.le]
    exact one_le_pow₀ hs
  obtain ⟨heq, hn, _⟩ := planarCumulativeEnergy_sub S hS hrt
  have hm : V r ≤ V t := sub_nonneg.mp (heq.symm ▸ hn)
  have hlog := Real.log_le_log (show 0 < t / 3 by linarith) hr₀
  rw [Real.log_div (by linarith) (by norm_num)] at hlog
  refine ⟨h₁.trans hm, ?_, ?_⟩
  · exact (show Real.log t ≤ 2 * B * V r by linarith only [hb, hl, hlog]).trans
      (mul_le_mul hc hm he.le (by linarith))
  · have hu := (abs_le.mp (hincr (r := 1) le_rfl (show 1 ≤ t by linarith))).2
    rw [div_one] at hu
    change V t - V 1 ≤ _ at hu
    change V t ≤ _
    dsimp only [C]
    linarith only [hu, le_abs_self (V 1), le_mul_of_one_le_right (abs_nonneg (V 1)) hl₁,
      le_mul_of_one_le_right hH.le hl₁, mul_nonneg hB.le (zero_le_one.trans hl₁)]

theorem tendsto_planar_amplitude :
    Tendsto (fun t => Real.sqrt (planarCumulativeEnergy plane.model t)) atTop atTop := by
  obtain ⟨C, hC, h⟩ := exists_planar_real_energy_bounds plane S hS P hmix
  apply Real.tendsto_sqrt_atTop.comp
  apply tendsto_atTop.2
  intro y
  filter_upwards [h, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (C * y))]
    with t ht hy
  exact le_of_mul_le_mul_left (hy.trans ht.2.1) hC

omit S hS P hmix in
theorem tendsto_occupation_radius :
    Tendsto (fun n : ℕ => Real.sqrt ((2 : ℝ) ^ n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

/-- The least triadic side eventually lies between the square root of the
reference radius and the radius itself. We also retain the rounding factor. -/
theorem eventually_occupationSide_bounds {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop,
      let t := Real.sqrt ((2 : ℝ) ^ n)
      let s := Real.sqrt (planarCumulativeEnergy plane.model t)
      let r : ℝ := occupationSide plane.model A n
      Real.log t / 2 ≤ Real.log r ∧ r ≤ t ∧ r ≤ 3 * (t * s ^ (-A)) := by
  obtain ⟨C, hC, hc⟩ := exists_planar_real_energy_bounds plane S hS P hmix
  have hs := (tendsto_planar_amplitude plane S hS P hmix).comp tendsto_occupation_radius
  have hw := (tendsto_rpow_neg_atTop hA).comp hs
  filter_upwards [tendsto_occupation_radius.eventually hc,
    hs.eventually (eventually_ge_atTop (2 * A * C)),
    hw.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
    tendsto_occupation_radius.eventually (eventually_ge_atTop 1)]
    with n hn hsn hwn ht₁
  intro t s r
  change 2 * A * C ≤ s at hsn
  change s ^ (-A) ≤ (1 : ℝ) / 3 at hwn
  change 1 ≤ t at ht₁
  have ht := zero_lt_one.trans_le ht₁
  have hs₀ : 0 < s := lt_of_lt_of_le (by positivity) hsn
  have hsq : s ^ 2 ≤ C * Real.log t := (Real.sq_sqrt (zero_le_one.trans hn.1)).trans_le hn.2.2
  have hlog : Real.log t / 2 ≤ Real.log (t * s ^ (-A)) := by
    rw [Real.log_mul ht.ne' (by positivity), Real.log_rpow hs₀]
    have h₂ : 2 * A * s ≤ Real.log t := by
      apply le_of_mul_le_mul_left _ hC
      linarith only [hsq, mul_le_mul_of_nonneg_right hsn hs₀.le]
    linarith only [h₂, mul_le_mul_of_nonneg_left (Real.log_le_self hs₀.le) hA.le]
  have h₁ : 1 ≤ t * s ^ (-A) := by
    apply (Real.log_le_log_iff zero_lt_one (by positivity)).mp
    rw [Real.log_one]
    exact (div_nonneg (Real.log_nonneg ht₁) (by norm_num)).trans hlog
  obtain ⟨hmin, hmax⟩ := occupationSide_isLeast plane.model A n
  have hrr : r ≤ 3 * (t * s ^ (-A)) := hmax h₁
  refine ⟨hlog.trans (Real.log_le_log (by positivity) hmin.1.2), hrr.trans ?_, hrr⟩
  linarith only [mul_le_mul_of_nonneg_left hwn ht.le]

theorem tendsto_occupationSide {A : ℝ} (hA : 0 < A) :
    Tendsto (fun n => (occupationSide plane.model A n : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro y
  filter_upwards [eventually_occupationSide_bounds plane S hS P hmix hA,
    (Real.tendsto_log_atTop.comp tendsto_occupation_radius).eventually
      (eventually_ge_atTop (2 * Real.log (max y 1)))] with n hn hl
  have hpos : 0 < (occupationSide plane.model A n : ℝ) := by
    exact_mod_cast occupationSide_pos plane.model A n
  refine (le_max_left y 1).trans ((Real.log_le_log_iff
    (zero_lt_one.trans_le (le_max_right _ _)) hpos).mp ?_)
  simp only [Function.comp_apply] at hl
  exact (by linarith only [hl] : Real.log (max y 1) ≤ Real.log (Real.sqrt ((2 : ℝ) ^ n)) / 2).trans hn.1

theorem tendsto_occupationIndex {A : ℝ} (hA : 0 < A) :
    Tendsto (occupationIndex plane.model A) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [(tendsto_occupationSide plane S hS P hmix hA).eventually
    (eventually_ge_atTop ((3 : ℝ) ^ k))] with n hn
  apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp
  simpa only [occupationSide, Nat.cast_pow, Nat.cast_ofNat] using hn

theorem tendsto_occupationScale {A : ℝ} (hA : 0 < A) :
    Tendsto (occupationScale plane.model A) atTop atTop :=
  (tendsto_planar_amplitude plane S hS P hmix).comp
    (tendsto_occupationSide plane S hS P hmix hA)


/-- The energy at the rounded side differs from the energy at the reference
radius by at most a constant times one plus the logarithm of the amplitude. -/
theorem exists_occupation_energy_error {A : ℝ} (hA : 0 < A) :
    ∃ H > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let t := Real.sqrt ((2 : ℝ) ^ n)
      let w := Real.sqrt (planarCumulativeEnergy plane.model t)
      let s := occupationScale plane.model A n
      1 ≤ s ∧ s ≤ w ∧ w ^ 2 - s ^ 2 ≤ H * (1 + A * Real.log w) ∧
        w ≤ s + H * (1 + A) := by
  obtain ⟨H, hH, hinc⟩ := exists_planar_energy_increment S hS
  obtain ⟨_, _, he⟩ := exists_planar_real_energy_bounds plane S hS P hmix
  refine ⟨H, hH, ?_⟩
  filter_upwards [eventually_occupationSide_bounds plane S hS P hmix hA,
    tendsto_occupation_radius.eventually he, (tendsto_occupationSide plane S hS P hmix hA).eventually he,
    (tendsto_occupationScale plane S hS P hmix hA).eventually (eventually_ge_atTop 1)]
    with n hn ht hr hs
  intro t w s
  let r := (occupationSide plane.model A n : ℝ)
  have hr₁ : 1 ≤ r := by unfold r; exact_mod_cast occupationSide_pos plane.model A n
  have hrt : r ≤ t := hn.2.1
  have hw : s ≤ w := by
    obtain ⟨heq, hnon, _⟩ := planarCumulativeEnergy_sub S hS hrt
    exact Real.sqrt_le_sqrt (sub_nonneg.mp (heq.symm ▸ hnon))
  have hw₁ : 1 ≤ w := hs.trans hw
  have hw₀ := zero_lt_one.trans_le hw₁
  have hlog : Real.log (t / r) ≤ A * Real.log w := by
    have hlu := (occupationSide_isLeast plane.model A n).1.1.2
    have hh : t * w ^ (-A) ≤ r := hlu
    have hl := Real.log_le_log (show 0 < t * w ^ (-A) by
      exact mul_pos (zero_lt_one.trans_le (hr₁.trans hrt)) (Real.rpow_pos_of_pos hw₀ _)) hh
    have htp := zero_lt_one.trans_le (hr₁.trans hrt)
    rw [Real.log_mul htp.ne' (Real.rpow_pos_of_pos hw₀ _).ne', Real.log_rpow hw₀] at hl
    rw [Real.log_div htp.ne' (zero_lt_one.trans_le hr₁).ne']
    linarith only [hl]
  have hsub : w ^ 2 - s ^ 2 ≤ H * (1 + A * Real.log w) := by
    have hw₂ : w ^ 2 = planarCumulativeEnergy plane.model t := Real.sq_sqrt (zero_le_one.trans ht.1)
    have hs₂ : s ^ 2 = planarCumulativeEnergy plane.model r := Real.sq_sqrt (zero_le_one.trans hr.1)
    rw [hw₂, hs₂]
    exact (abs_le.mp (hinc hr₁ hrt)).2.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hlog _) hH.le)
  refine ⟨hs, hw, hsub, ?_⟩
  apply le_of_mul_le_mul_right _ hw₀
  change 1 ≤ s at hs
  have h₁ := mul_le_mul_of_nonneg_left
    (add_le_add hw₁ (mul_le_mul_of_nonneg_left (Real.log_le_self hw₀.le) hA.le)) hH.le
  linarith only [hsub, h₁, mul_le_mul_of_nonneg_left hw (zero_le_one.trans hs)]

theorem tendsto_occupationScale_ratio {A : ℝ} (hA : 0 < A) :
    Tendsto (fun n : ℕ => occupationScale plane.model A n /
      Real.sqrt (planarCumulativeEnergy plane.model (Real.sqrt ((2 : ℝ) ^ n)))) atTop (𝓝 1) := by
  obtain ⟨H, _, h⟩ := exists_occupation_energy_error plane S hS P hmix hA
  have hw := (tendsto_planar_amplitude plane S hS P hmix).comp tendsto_occupation_radius
  have hlow := (tendsto_const_nhds (x := (1 : ℝ))).sub (hw.const_div_atTop (H * (1 + A)))
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [h] with n hn
    obtain ⟨hs, hsw, _, hu⟩ := hn
    have hw₀ := zero_lt_one.trans_le (hs.trans hsw)
    simp only [Function.comp_apply]
    rw [sub_le_iff_le_add, ← add_div, one_le_div hw₀]
    exact hu
  · filter_upwards [h] with n hn
    exact (div_le_one (zero_lt_one.trans_le (hn.1.trans hn.2.1))).2 hn.2.1

theorem tendsto_occupationSpatialScale_ratio {A : ℝ} (hA : 0 < A) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ n * occupationScale plane.model A n /
      paperSpatialScale (transverseEnergyAmplitude (planarCumulativeEnergy plane.model))
        (Real.toNNReal ((2 : ℝ) ^ n)) ^ 2) atTop (𝓝 1) := by
  refine (tendsto_occupationScale_ratio plane S hS P hmix hA).congr' ?_
  filter_upwards with n
  rw [paperSpatialScale_transverseEnergyAmplitude_sq, Real.coe_toNNReal _ (by positivity),
    mul_div_mul_left _ _ (by positivity)]


end
end SquareIce.FiniteCell.ShortInterval
