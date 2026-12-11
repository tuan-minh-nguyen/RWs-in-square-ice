import SquareIce.Analysis.PlanarLongMeanReplacement
import SquareIce.Components.RealRadiusCutoffMean
import SquareIce.TorusLimit.BalancedPlaneE1

/-! # Bounds on the intermediate spatial and dyadic scales in Proposition 6.2 -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal
open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid SquareIce.TorusLimit
open SquareIce.ComponentBandBridge.RealRadiusCutoff

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- The hypotheses on the initial and final radii suffice for all logarithmic
bounds in the comparison starting at the intermediate radius. -/
theorem exists_planar_long_intermediate_scales (x : ℕ) (hx : 1 ≤ x)
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) :
    ∃ C s₀ : ℝ, 0 < C ∧ 160 ≤ s₀ ∧
      ∀ {N r : ℕ}, 0 < N → 0 < r →
        ∀ {R R₁ R' s : ℝ}, s₀ ≤ s → 1 ≤ R → R ≤ R₁ → R₁ ≤ R' →
        c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R → 1 + Real.log R ≤ C₁ * s ^ 2 →
        R / r ≤ 10 * s ^ x → s ^ x ≤ R₁ / (N * r : ℕ) →
        Real.log (R' / R) ≤ 2 * s ^ (7 / 4 : ℝ) →
        4 ≤ (r : ℝ) ∧ ((N * r + 2 : ℕ) : ℝ) ≤ R₁ / 16 ∧
        1 + Real.log (2 + R') ≤ C * s ^ 2 ∧
        (BandMoments.bandJ R₁ R' : ℝ) ≤ C * s ^ 2 ∧
        9 + Real.logb 2 (2 + ((N * r + 2 : ℕ) : ℝ) ^ 2) ≤ C * s ^ 2 ∧
        ((N * r + 2 : ℕ) : ℝ) / R₁ ≤ 10 * s ^ (-(x : ℝ)) ∧
        1 + Real.log R₁ ≤ C * s ^ 2 ∧
        c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R₁ ∧
        Real.log (R' / R₁) ≤ Real.log (R' / R) ∧
        ∀ l : ℕ, R' = 2 ^ l → (l : ℝ) + 1 ≤ C * s ^ 2 := by
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h₃ := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  let CL := C₁ + 2 + Real.log 3
  let CJ := 3 + 2 / Real.log 2
  let CW := 11 + 2 * CL / Real.log 2
  let CK := 1 + CL / Real.log 2
  let C := max (max CL CJ) (max CW CK)
  have hCL : CL ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCJ : CJ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCW : CW ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCK : CK ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  let F := 1 + Real.log 10 + Real.log 4 + (x : ℝ)
  let s₀ := max 160 ((F / c₁) ^ 2)
  refine ⟨C, s₀, lt_of_lt_of_le (by positivity) hCL, le_max_left _ _, ?_⟩
  intro N r hN hr R R₁ R' s hs₀ hR hRR hRL hlo hhi hRhi hR₁ hlen
  have hs160 : 160 ≤ s := (le_max_left _ _).trans hs₀
  have hs₁ : 1 ≤ s := by linarith only [hs160]
  have hs := zero_lt_one.trans_le hs₁
  have hlogs : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs]
  have hrp : 0 < (r : ℝ) := by positivity
  have hRp := zero_lt_one.trans_le hR
  have hR₁p := hRp.trans_le hRR
  have hR'p := hR₁p.trans_le hRL
  have hsx : s ≤ s ^ x := le_self_pow₀ hs₁ (by omega)
  have hfour : 4 ≤ (r : ℝ) := by
    apply (Real.log_le_log_iff (by norm_num) hrp).1
    have hlogR := Real.log_le_log hRp ((div_le_iff₀ hrp).1 hRhi)
    rw [Real.log_mul (by positivity) hrp.ne', Real.log_mul (by norm_num) (pow_ne_zero _ hs.ne'), Real.log_pow s] at hlogR
    have hsF : (F / c₁) ^ 2 ≤ s :=
      (le_max_right _ _).trans hs₀
    have hF2 : F ≤ c₁ * Real.sqrt s := by
      rw [mul_comm]
      exact (div_le_iff₀ hc₁).1 (Real.le_sqrt_of_sq_le hsF)
    have hs32 : s ^ (3 / 2 : ℝ) = Real.sqrt s * s := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hs, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hh : F * s ≤ c₁ * s ^ (3 / 2 : ℝ) := by
      rw [hs32, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hF2 hs.le
    have hv : 1 + Real.log 10 + Real.log 4 + (x : ℝ) * Real.log s ≤ F * s := by
      dsimp only [F]
      nlinarith only [mul_le_mul_of_nonneg_left hlogs (Nat.cast_nonneg (α := ℝ) x),
        mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ 1 + Real.log 10 + Real.log 4 by positivity)]
    linarith only [hh, hv, hlo, hlogR]
  let w := ((N * r + 2 : ℕ) : ℝ)
  have hNr : 1 ≤ ((N * r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_of_lt (Nat.mul_pos hN hr)
  have hw : 1 ≤ w := by dsimp only [w]; rw [Nat.cast_add]; exact hNr.trans (le_add_of_nonneg_right (by positivity))
  have hwp := zero_lt_one.trans_le hw
  have hwle : w * s ^ x ≤ 10 * R₁ := by
    have h := (le_div_iff₀ (by positivity : 0 < ((N * r : ℕ) : ℝ))).1 hR₁
    calc
      _ ≤ (10 * ((N * r : ℕ) : ℝ)) * s ^ x := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp only [w]
        rw [Nat.cast_add, Nat.cast_ofNat]
        linarith only [hNr]
      _ = 10 * (s ^ x * ((N * r : ℕ) : ℝ)) := by ring
      _ ≤ _ := by gcongr
  have hwdiv : w / R₁ ≤ 10 * s ^ (-(x : ℝ)) := by
    rw [Real.rpow_neg hs.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hs _),
      div_mul_eq_mul_div]
    exact (div_le_iff₀ hR₁p).2 hwle
  have hwR : w ≤ R₁ / 16 := by
    have h := mul_le_mul_of_nonneg_left (hs160.trans hsx) hwp.le
    linarith only [h, hwle]
  have hs₂ : 1 ≤ s ^ (2 : ℕ) := one_le_pow₀ hs₁
  have hh : Real.log (R' / R) ≤ 2 * s ^ 2 := by
    refine hlen.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hs₁ (by norm_num)
  have hupper : Real.log (R' / R₁) ≤ Real.log (R' / R) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hR'p.le hRp hRR)
  have hlog : 1 + Real.log (2 + R') ≤ CL * s ^ 2 := by
    have h := Real.log_le_log (by positivity : 0 < 2 + R')
      (show 2 + R' ≤ 3 * R' by linarith only [hR, hRR, hRL])
    rw [Real.log_mul (by norm_num) hR'p.ne'] at h
    rw [Real.log_div hR'p.ne' hRp.ne'] at hh
    dsimp only [CL]
    nlinarith only [h, hhi, hh, mul_le_mul_of_nonneg_left hs₂ h₃.le]
  have hlogR' : Real.log R' ≤ CL * s ^ 2 := by
    have h := Real.log_le_log hR'p (show R' ≤ 2 + R' by linarith)
    linarith only [h, hlog]
  have hlogC := hlog.trans (mul_le_mul_of_nonneg_right hCL (sq_nonneg _))
  have hlogR₁ : 1 + Real.log R₁ ≤ C * s ^ 2 :=
    (add_le_add_right (Real.log_le_log hR₁p (hRL.trans (by linarith : R' ≤ 2 + R'))) _).trans hlogC
  have hband : (BandMoments.bandJ R₁ R' : ℝ) ≤ CJ * s ^ 2 := by
    have hlogb := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (show 1 ≤ R' / R₁ from (le_div_iff₀ hR₁p).2 (by simpa using hRL))
    have hceil := (Nat.ceil_lt_add_one hlogb).le
    have hdiv := div_le_div_of_nonneg_right (hupper.trans hh) h₂.le
    unfold BandMoments.bandJ
    push_cast
    simp only [CJ, Real.logb]
    rw [Real.logb] at hceil
    calc
      _ ≤ 3 * s ^ 2 + 2 * s ^ 2 / Real.log 2 := by linarith only [hdiv, hceil, hs₂]
      _ = _ := by ring
  have hgrid : 9 + Real.logb 2 (2 + w ^ 2) ≤ CW * s ^ 2 := by
    have hh : Real.logb 2 (2 + w ^ 2) ≤ 2 + 2 * Real.log w / Real.log 2 := by
      rw [Real.logb]
      apply (div_le_iff₀ h₂).2
      calc
        _ ≤ Real.log ((2 : ℝ) ^ 2 * w ^ 2) := Real.log_le_log (by positivity)
          (by nlinarith only [one_le_pow₀ (n := 2) hw])
        _ = _ := by
          rw [Real.log_mul (by norm_num) (pow_ne_zero _ hwp.ne'), Real.log_pow, Real.log_pow]
          field_simp
          ring
    have hle := Real.log_le_log hwp (show w ≤ R' by linarith only [hwR, hR₁p, hRL])
    have hmul := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hle.trans hlogR') (by norm_num : (0 : ℝ) ≤ 2)) h₂.le
    dsimp only [CW]
    calc
      _ ≤ 11 * s ^ 2 + 2 * (CL * s ^ 2) / Real.log 2 := by linarith only [hh, hmul, hs₂]
      _ = _ := by ring
  refine ⟨hfour, hwR, hlogC, hband.trans (mul_le_mul_of_nonneg_right hCJ (sq_nonneg _)),
    hgrid.trans (mul_le_mul_of_nonneg_right hCW (sq_nonneg _)), hwdiv, hlogR₁,
    hlo.trans (add_le_add_right (Real.log_le_log hRp hRR) _), hupper, ?_⟩
  intro l hl
  rw [hl, Real.log_pow] at hlogR'
  have hl' := (le_div_iff₀ h₂).2 hlogR'
  calc
    _ ≤ CL * s ^ 2 / Real.log 2 + s ^ 2 := add_le_add hl' hs₂
    _ = CK * s ^ 2 := by dsimp only [CK]; ring
    _ ≤ C * s ^ 2 := mul_le_mul_of_nonneg_right hCK (sq_nonneg _)

/-- Identification of the old mean on the phase-augmented planar law. -/
theorem planar_long_old_mean (plane : E1.BalancedPlaneLimit) {r : ℕ} (hr : 0 < r)
    (R : ℝ) {ν : ℝ} (hν : 0 < ν) :
    let Q := smallSquare r hr
    let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) Q 0
    let A : Mat := fun i j => ∫ ω, rawCellMatrix4 Q (g.toFun ω) ν hν i j ∂law plane.model
    let s := (A 2 2)⁻¹
    let d := 2 * (A 0 0 * A 2 2 - 1)
    ν ≤ s ∧ 0 ≤ d ∧ A = Matrix.diagonal ![s * (1 + d / 2), s * (1 + d / 2), s⁻¹, s⁻¹] := by
  intro Q g A s d
  obtain ⟨a₀, b₀, hb₀, hab₀, hνb, hA⟩ :=
    cellData_raw_mean_scalar plane.measurePreserving_reflect plane.measurePreserving_transpose
      plane.measurePreserving_reverse (R - 2) ⌈R⌉₊ (by linarith [Nat.le_ceil R]) hr hν
  change A = _ at hA
  have he₀ : A 0 0 = a₀ := by rw [hA]; rfl
  have he₂ : A 2 2 = b₀ := by rw [hA]; rfl
  have hse : s = b₀⁻¹ := by dsimp only [s]; rw [he₂]
  have hde : d = 2 * (a₀ * b₀ - 1) := by dsimp only [d]; rw [he₀, he₂]
  have hνs : ν ≤ s := by
    rw [hse]
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hν) hb₀).mpr hνb
  have hdnon : 0 ≤ d := by rw [hde]; linarith only [hab₀]
  have he : s * (1 + d / 2) = a₀ := by
    rw [hse, hde]
    field_simp [hb₀.ne']
    ring
  refine ⟨hνs, hdnon, ?_⟩
  rw [he, hse, inv_inv]
  exact hA

/-- Any fixed lower bound on the dyadic index holds for sufficiently
large values of the renormalized parameter. -/
theorem exists_planar_long_dyadic_threshold {c₁ : ℝ} (hc₁ : 0 < c₁) (n₀ : ℕ) :
    ∃ s₀ > (0 : ℝ), ∀ {n : ℕ} {s : ℝ}, s₀ ≤ s →
      c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log ((2 : ℝ) ^ n) → n₀ ≤ n := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max 1 ((1 + n₀ * Real.log 2) / c₁), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro n s hs hlog
  have hs₁ : 1 ≤ s := (le_max_left _ _).trans hs
  have hs' : s ≤ s ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hs₁ (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have h := (div_le_iff₀ hc₁).mp (((le_max_right _ _).trans hs).trans hs')
  rw [Real.log_pow] at hlog
  have hnn : (n₀ : ℝ) ≤ n := (mul_le_mul_iff_left₀ h₂).mp (by linarith only [h, hlog])
  exact_mod_cast hnn

/-- The upper intervals are disjoint and contained in the range of radii
above the intermediate cutoff. -/
theorem planar_long_upper_intervals (n l : ℕ) :
    let I (i : ↥(Finset.Ico n l)) := Ioc ((2 : ℝ) ^ i.val) (2 ^ (i.val + 1))
    (Pairwise fun i j => Disjoint (I i) (I j)) ∧ ∀ i, I i ⊆ Ioi ((2 : ℝ) ^ n) := by
  intro I
  have h₂ : (1 : ℝ) ≤ 2 := by norm_num
  constructor
  · intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Ioc_disjoint_Ioc_of_le (pow_le_pow_right₀ h₂ (Nat.succ_le_of_lt h))
    · exact (Ioc_disjoint_Ioc_of_le (pow_le_pow_right₀ h₂ (Nat.succ_le_of_lt h))).symm
  · intro i x hx
    exact (pow_le_pow_right₀ h₂ (Finset.mem_Ico.mp i.property).1).trans_lt (mem_Ioc.mp hx).1

/-- Combination of the scalar comparison with the two insertion estimates. -/
theorem planar_long_final_bound {ν s d h h₁ C A E₀ E₂ : ℝ}
    (hν : 1 ≤ ν) (hνs : ν ≤ s) (hd : 0 ≤ d) (hh : 0 ≤ h₁) (hh' : h₁ ≤ h)
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (h₀ : E₀ ≤ A * (Real.log s / (ν * s))) (h₂ : E₂ ≤ A * (Real.log s / (ν * s))) :
    4 * ((4 + 4 * C) * (d + h₁ ^ 2 / s ^ 4 + Real.log s / s ^ 2) + max 0 (max E₀ E₂)) ≤
      (4 * (4 + 4 * C + A)) * (d + h ^ 2 / s ^ 4 + Real.log s / (ν * s)) := by
  have hν₀ := zero_lt_one.trans_le hν
  have hs := hν₀.trans_le hνs
  have hlog := Real.log_nonneg (hν.trans hνs)
  have hδ : Real.log s / s ^ 2 ≤ Real.log s / (ν * s) := by
    rw [sq]
    exact div_le_div_of_nonneg_left hlog (by positivity) (mul_le_mul_of_nonneg_right hνs hs.le)
  have hcomp : d + h₁ ^ 2 / s ^ 4 + Real.log s / s ^ 2 ≤
      d + h ^ 2 / s ^ 4 + Real.log s / (ν * s) :=
    add_le_add (add_le_add_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hh hh' 2) (by positivity)) _) hδ
  have herr : max 0 (max E₀ E₂) ≤ A * (Real.log s / (ν * s)) :=
    max_le (by positivity) (max_le h₀ h₂)
  rw [mul_assoc 4 (4 + 4 * C + A), add_mul (4 + 4 * C) A]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hcomp (by positivity))
    (herr.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hA))) (by norm_num)

end
end SquareIce.FiniteCell.ShortInterval
