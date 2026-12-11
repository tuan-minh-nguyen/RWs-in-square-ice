import SquareIce.Analysis.PlanarShortCellContraction
import SquareIce.Analysis.CellScaleIteration
import SquareIce.Components.RealRadiusCutoffMean
import SquareIce.TorusLimit.BalancedPlaneE1

/-! # Scale selection in the short planar comparison -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2000

open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal
open MeasureTheory Set
open Filter
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge SaturatedActualPhase
open SquareIce.TorusLimit SquareIce.Components SquareIce.RaySpinka

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem logb_two_add_sq_le {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 (2 + x ^ 2) ≤ 2 + 2 * Real.log x / Real.log 2 := by
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h0 := zero_lt_one.trans_le hx
  rw [Real.logb]
  apply (div_le_iff₀ h₂).2
  calc
    _ ≤ Real.log ((2 : ℝ) ^ 2 * x ^ 2) := Real.log_le_log (by positivity)
      (by nlinarith only [one_le_pow₀ (n := 2) hx])
    _ = (2 + 2 * Real.log x / Real.log 2) * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ h0.ne'), Real.log_pow, Real.log_pow]
      field_simp
      ring

/-- Proposition 6.1 with the manuscript's dyadic radii and triadic sides,
conditional on the old and new scalar mean-matrix identities and the
crossing, sign and mixing inputs. -/
theorem exists_planar_short_radius_comparison_above
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (hmix : ConditionalLocalMixing D) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (x₀ : ℕ) :
    ∃ x ≥ x₀, ∃ M ≥ (1 : ℕ), ∃ (C d₀ s₀ θ₁ : ℝ), 0 < C ∧ 0 < d₀ ∧ 1 ≤ s₀ ∧ 0 < θ₁ ∧ θ₁ < 1 ∧
      ∀ (k n k' n' : ℕ) {ν s d a b : ℝ} (hν : 1 ≤ ν), ν ≤ s → s₀ ≤ s → 0 ≤ d → d ≤ d₀ →
      let r : ℕ := 3 ^ k
      let R : ℝ := 2 ^ n
      let r' : ℕ := 3 ^ k'
      let L : ℝ := 2 ^ n'
      c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R → 1 + Real.log R ≤ C₁ * s ^ 2 →
      s ^ x / 10 ≤ R / r → R / r ≤ 10 * s ^ x →
      s ^ M ≤ (r' : ℝ) / r → (r' : ℝ) / r < 3 * s ^ M →
      s ^ x ≤ L / r' → L / r' < 2 * s ^ x →
      let Q := smallSquare r (by positivity)
      let U := smallSquare r' (by positivity)
      let hν₀ : 0 < ν := by linarith
      let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) Q 0
      let g' := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) U 0
      (fun i j => ∫ ω, rawCellMatrix4 Q (g.toFun ω) ν hν₀ i j ∂law D) =
        Matrix.diagonal ![s * (1 + d / 2), s * (1 + d / 2), s⁻¹, s⁻¹] →
      (fun i j => ∫ ω, rawCellMatrix4 U (g'.toFun ω) ν hν₀ i j ∂law D) =
        Matrix.diagonal ![a, a, b, b] →
      2 * (a * b - 1) ≤ θ₁ * d + C * (Real.log s / s) ∧
        |b⁻¹ - s| ≤ C * (s * d + (Real.log s) ^ 2) := by
  let η := planarCellAveragingExponent D hmix
  obtain ⟨x, hx⟩ := exists_nat_gt (max (x₀ : ℝ) (max 1 (3296 / S.beta)))
  have hx₀ : x₀ ≤ x := by exact_mod_cast (le_max_left _ _).trans hx.le
  replace hx := lt_of_le_of_lt (le_max_right _ _) hx
  have hx₁ : 1 ≤ x := by exact_mod_cast (le_max_left _ _).trans hx.le
  have hβ : 3296 ≤ (x : ℝ) * S.beta := (div_le_iff₀ S.beta_pos).1 ((le_max_right _ _).trans hx.le)
  let y := (x : ℝ) + 1
  obtain ⟨B, hB⟩ := exists_nat_gt (max (y + 1) (max (y + 808 / η) (808 / 4)))
  let J := B + 23
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h₆₀ : 0 < Real.log 60 := Real.log_pos (by norm_num)
  let Clog := C₁ + Real.log 60 + J
  let C₀ := C₁ + Real.log 3
  let CJ := 3 + (Real.log 60 + J) / Real.log 2
  let CG := 11 + 2 * (Real.log 3 + J) / Real.log 2
  let Cr := 19 + 2 * C₁ / Real.log 2
  let CL := 1 + Real.log 3 + Clog + (4 + 2 * Clog / Real.log 2)
  have hClog : 0 < Clog := by dsimp only [Clog]; positivity
  obtain ⟨b₀, C, d₀, S₀, θ, hb₀, hC, hd₀, hS₀, hθ, hθ₁, hcompare⟩ :=
    exists_planar_short_comparison_of_scales S E hcross hS hf hmix (C₀ := C₀) (C₁ := CJ)
      (C₂ := CG) (C₃ := Cr) (C₄ := CL) (K₀ := 9)
      (by dsimp only [C₀]; positivity) (by dsimp only [CJ]; positivity)
      (by dsimp only [CG]; positivity) (by dsimp only [Cr]; positivity)
      (by dsimp only [CL]; positivity) (by norm_num)
  have h₁₀ : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let F := 1 + Real.log 10 + Real.log 4 + x
  have hF : 0 < F := by dsimp only [F]; positivity
  let s₀ := max 160 (max S₀ (max C (max (9 * (3 : ℝ) ^ b₀) ((F / c₁) ^ 2))))
  refine ⟨x, hx₀, J, by dsimp only [J]; omega, C, d₀, s₀, θ, hC, hd₀, (by norm_num : (1 : ℝ) ≤ 160).trans (le_max_left _ _), hθ, hθ₁, ?_⟩
  intro k n k' n' ν s d a b hν hνs hs₀ hd hd' r R r' L hlo hhi hRlo hRhi hrlo hrhi hLlo hLhi
    Q U hν₀ g g' hold hnew
  have hs160 : 160 ≤ s := (le_max_left _ _).trans hs₀
  have hs₁ : 1 ≤ s := by linarith
  have hs : 0 < s := by linarith
  let t := (Real.sqrt s)⁻¹
  have hts : t ^ 2 = s⁻¹ := by dsimp only [t]; rw [inv_pow, Real.sq_sqrt hs.le]
  have hti : (t⁻¹) ^ 2 = s := by rw [inv_pow, hts, inv_inv]
  have holdn := normalizedCellMatrix4_mean_eq_of_raw (μ := law D) g (t := t) hν₀ hold
  rw [hts, hti, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, mul_inv_cancel₀ hs.ne'] at holdn
  have hnewn := normalizedCellMatrix4_mean_eq_of_raw (μ := law D) g' (t := t) hν₀ hnew
  rw [hts, hti] at hnewn
  have hS : S₀ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs₀
  have hlog : 1 ≤ Real.log s := (Real.le_log_iff_exp_le hs).2 (hS₀.trans hS)
  have hlogs : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs]
  have hr₁ : 1 ≤ (r : ℝ) := by dsimp only [r]; exact_mod_cast one_le_pow₀ (n := k) (by decide : 1 ≤ (3 : ℕ))
  have hr'₁ : 1 ≤ (r' : ℝ) := by dsimp only [r']; exact_mod_cast one_le_pow₀ (n := k') (by decide : 1 ≤ (3 : ℕ))
  have hrp := zero_lt_one.trans_le hr₁
  have hr'p := zero_lt_one.trans_le hr'₁
  have hR₁ : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRp := zero_lt_one.trans_le hR₁
  have hL₁ : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hLp := zero_lt_one.trans_le hL₁
  have hsx : s ≤ s ^ x := le_self_pow₀ hs₁ (by omega)
  have hsJ : s ≤ s ^ J := le_self_pow₀ hs₁ (by dsimp only [J]; omega)
  have hL1 : R ≤ L := by
    have hrn := (le_div_iff₀ hrp).1 hrlo
    have hRn := (div_le_iff₀ hrp).1 hRhi
    have hLn := (le_div_iff₀ hr'p).1 hLlo
    have h := (mul_le_mul_of_nonneg_left hrn (by positivity : 0 ≤ s ^ x)).trans hLn
    have hJ₁ : 10 ≤ s ^ J := (by linarith : 10 ≤ s).trans hsJ
    refine hRn.trans ?_
    calc
      _ = s ^ x * (10 * (r : ℝ)) := by ring
      _ ≤ s ^ x * (s ^ J * (r : ℝ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hJ₁ hrp.le) (by positivity)
      _ ≤ _ := h
  have hLR : L / R ≤ 60 * s ^ J := by
    have hL := (div_lt_iff₀ hr'p).1 hLhi
    have hrn := (div_lt_iff₀ hrp).1 hrhi
    have hRn := (le_div_iff₀ hrp).1 hRlo
    apply (div_le_iff₀ hRp).2
    calc
      _ ≤ (2 * s ^ x) * (3 * s ^ J * r) := hL.le.trans (mul_le_mul_of_nonneg_left hrn.le (by positivity))
      _ = 60 * s ^ J * ((s ^ x / 10) * r) := by ring
      _ ≤ _ := by gcongr
  have hJlog : Real.log (L / R) ≤ Real.log 60 + (J : ℝ) * Real.log s := by
    refine (Real.log_le_log (by positivity) hLR).trans_eq ?_
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hs.ne'), Real.log_pow]
  have hbJ : (BandMoments.bandJ R L : ℝ) ≤ CJ * Real.log s := by
    have hlogb := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (show 1 ≤ L / R from (le_div_iff₀ hRp).2 (by simpa using hL1))
    have hceil := (Nat.ceil_lt_add_one hlogb).le
    have hdiv := div_le_div_of_nonneg_right hJlog h₂.le
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3 + Real.log 60 / Real.log 2 by positivity)
    unfold BandMoments.bandJ
    push_cast
    simp only [CJ, Real.logb]
    rw [Real.logb] at hceil
    calc
      _ ≤ 3 + (Real.log 60 + (J : ℝ) * Real.log s) / Real.log 2 := by linarith only [hdiv, hceil]
      _ = (3 + Real.log 60 / Real.log 2) + ((J : ℝ) / Real.log 2) * Real.log s := by ring
      _ ≤ (3 + Real.log 60 / Real.log 2) * Real.log s + ((J : ℝ) / Real.log 2) * Real.log s := by
        simpa only [mul_one] using add_le_add_left hmul (((J : ℝ) / Real.log 2) * Real.log s)
      _ = _ := by ring
  have hsmall : (r : ℝ) ≤ R / 16 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    have h := (le_div_iff₀ hrp).1 hRlo
    calc
      _ = 16 * (r : ℝ) := by ring
      _ ≤ (s ^ x / 10) * r := by
        apply mul_le_mul_of_nonneg_right _ hrp.le
        exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).2 (by norm_num; linarith [hs160, hsx])
      _ ≤ _ := h
  have hsmall' : (r : ℝ) / R ≤ 10 * s ^ (-(x : ℝ)) := by
    have h := (le_div_iff₀ hrp).1 hRlo
    have h' : (r : ℝ) * s ^ x ≤ 10 * R := by linarith only [h]
    rw [Real.rpow_neg hs.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hs _)]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hRp).2 h'
  have hfour : 4 ≤ (r : ℝ) := by
    apply (Real.log_le_log_iff (by norm_num) hrp).1
    have hlogR := Real.log_le_log hRp ((div_le_iff₀ hrp).1 hRhi)
    rw [Real.log_mul (by positivity) hrp.ne', Real.log_mul (by norm_num) (pow_ne_zero _ hs.ne'), Real.log_pow s] at hlogR
    have hsF : (F / c₁) ^ 2 ≤ s :=
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hs₀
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
  have hlogR : 1 + Real.log (2 + R) ≤ C₀ * s ^ 2 := by
    have h := Real.log_le_log (by positivity : 0 < 2 + R) (show 2 + R ≤ 3 * R by linarith)
    rw [Real.log_mul (by norm_num) hRp.ne'] at h
    dsimp only [C₀]
    nlinarith only [h, hhi, mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hs₁) h₃.le]
  have hlogL : Real.log L ≤ Clog * s ^ 2 := by
    have hh := hJlog
    rw [Real.log_div hLp.ne' hRp.ne'] at hh
    dsimp only [Clog]
    nlinarith only [hh, hhi, mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hs₁) h₆₀.le,
      mul_le_mul_of_nonneg_left (hlogs.trans (le_self_pow₀ hs₁ (by decide : 2 ≠ 0))) (Nat.cast_nonneg (α := ℝ) J)]
  have hrlog : 17 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ Cr * s ^ 2 := by
    have h := logb_two_add_sq_le hr₁
    have hle := Real.log_le_log hrp (show (r : ℝ) ≤ R by linarith [hsmall])
    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show Real.log r ≤ C₁ * s ^ 2 by linarith) (by norm_num : (0 : ℝ) ≤ 2)) h₂.le
    dsimp only [Cr]
    have h19 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hs₁) (by norm_num : (0 : ℝ) ≤ 19)
    calc
      _ ≤ 19 * s ^ 2 + 2 * (C₁ * s ^ 2) / Real.log 2 := by linarith only [h, hmul, h19]
      _ = _ := by ring
  have hLlog : 1 + Real.log (2 + L) ≤ CL * s ^ 2 := by
    have h := Real.log_le_log (by positivity : 0 < 2 + L) (show 2 + L ≤ 3 * L by linarith)
    rw [Real.log_mul (by norm_num) hLp.ne'] at h
    have h1L := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hs₁) (show 0 ≤ 1 + Real.log 3 by positivity)
    have h2L : 0 ≤ (4 + 2 * Clog / Real.log 2) * s ^ 2 := by positivity
    dsimp only [CL]
    nlinarith only [h, hlogL, h1L, h2L]
  have hUlog : 2 + Real.logb 2 (2 + (r' : ℝ) ^ 2) ≤ CL * s ^ 2 := by
    have h := logb_two_add_sq_le hr'₁
    have hrL : (r' : ℝ) ≤ L := by
      calc
        _ = 1 * (r' : ℝ) := (one_mul _).symm
        _ ≤ s ^ x * r' := mul_le_mul_of_nonneg_right (one_le_pow₀ hs₁) hr'p.le
        _ ≤ L := (le_div_iff₀ hr'p).1 hLlo
    have hle := (Real.log_le_log hr'p hrL).trans hlogL
    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)) h₂.le
    have h4L := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hs₁) (by norm_num : (0 : ℝ) ≤ 4)
    have h2L : 0 ≤ (1 + Real.log 3 + Clog) * s ^ 2 := by positivity
    dsimp only [CL]
    calc
      _ ≤ (1 + Real.log 3 + Clog) * s ^ 2 + (4 * s ^ 2 + 2 * (Clog * s ^ 2) / Real.log 2) := by
        linarith only [h, hmul, h4L, h2L]
      _ = _ := by ring
  obtain ⟨i, j, l, hijl, hi, hi', hj, hj', hl, hcount⟩ := ScaleIteration.exists_short_comparison_tiling
    k k' B (u := s) (by linarith only [hs160]) (by simpa only [r, r', Nat.cast_pow, Nat.cast_ofNat, J] using hrlo)
    (by simpa only [r, r', Nat.cast_pow, Nat.cast_ofNat, J] using hrhi)
  let N : ℕ := 3 ^ l
  let P : ℕ := 3 ^ j
  let w : ℕ := 3 ^ i
  have hN : 0 < N := by positivity
  have hP : 0 < P := by positivity
  have hw : 0 < w := by positivity
  have hr : 0 < r := by positivity
  have hrEq : r' = N * (P * (w * r)) := by
    dsimp only [r', r, N, P, w]
    rw [hijl, pow_add, pow_add, pow_add]
    ring
  have hratio : (r' : ℝ) / r = ((N * P * w : ℕ) : ℝ) := by
    rw [hrEq]
    push_cast
    field_simp [hrp.ne']
  have hGrid : 9 + Real.logb 2 (2 + ((N*P*w : ℕ) : ℝ) ^ 2) ≤ CG * Real.log s := by
    have hprod := (show (r' : ℝ) / r < 3 * s ^ J from hrhi).le
    rw [hratio] at hprod
    have hh := Real.log_le_log (by positivity : 0 < ((N*P*w : ℕ) : ℝ)) hprod
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hs.ne'), Real.log_pow] at hh
    have hjp : (1 : ℝ) ≤ ((N*P*w : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_of_lt (Nat.mul_pos (Nat.mul_pos hN hP) hw)
    have hle := logb_two_add_sq_le hjp
    dsimp only [CG]
    have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 11 + 2 * Real.log 3 / Real.log 2 by positivity)
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)) h₂.le
    calc
      _ ≤ 11 + 2 * (Real.log 3 + (J : ℝ) * Real.log s) / Real.log 2 := by linarith only [hdiv, hle]
      _ = (11 + 2 * Real.log 3 / Real.log 2) + (2 * J / Real.log 2) * Real.log s := by ring
      _ ≤ (11 + 2 * Real.log 3 / Real.log 2) * Real.log s + (2 * J / Real.log 2) * Real.log s := by
        simpa only [mul_one] using add_le_add_left hm ((2 * J / Real.log 2) * Real.log s)
      _ = _ := by ring
  let K := ⌈R⌉₊
  let K' := ⌈L⌉₊
  have hK : R - 2 ≤ (K : ℝ) + 1 := by linarith [Nat.le_ceil R]
  have hK' : L - 2 ≤ (K' : ℝ) + 1 := by linarith [Nat.le_ceil L]
  have hD : ((r + K + 3 : ℕ) : ℝ) ≤ 6 * R := by
    push_cast
    linarith [Nat.ceil_lt_add_one hRp.le, hsmall]
  have hobs : ((r + K + 3 : ℕ) : ℝ) / r ≤ 10 * s ^ y := by
    calc
      _ ≤ 6 * (R / r) := by rw [← mul_div_assoc]; gcongr
      _ ≤ 6 * (10 * s ^ x) := by gcongr
      _ ≤ 10 * s ^ y := by
        dsimp only [y]
        rw [Real.rpow_add hs, Real.rpow_one, Real.rpow_natCast]
        nlinarith only [mul_le_mul_of_nonneg_left (show 6 ≤ s by linarith) (pow_nonneg hs.le x)]
  have hwB : s ^ B ≤ (w : ℝ) := by simpa only [w, Nat.cast_pow, Nat.cast_ofNat] using hi
  have hObsPow : s ^ (max (y + 808 / η) (808 / 4)) ≤ (w : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hs₁ ((le_max_right _ _).trans hB.le)).trans (by simpa only [Real.rpow_natCast] using hwB)
  have hsize : 4 * (r + K + 3) ≤ w * r := by
    have h40 : 40 * s ^ y ≤ (w : ℝ) := by
      calc
        _ = s ^ y * 40 := mul_comm _ _
        _ ≤ s ^ y * s := mul_le_mul_of_nonneg_left (by linarith only [hs160]) (Real.rpow_nonneg hs.le y)
        _ = s ^ (y + 1) := by rw [Real.rpow_add hs y 1, Real.rpow_one]
        _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hs₁ ((le_max_left _ _).trans hB.le)).trans
          (by simpa only [Real.rpow_natCast] using hwB)
    exact_mod_cast (show (4 : ℝ) * ((r + K + 3 : ℕ) : ℝ) ≤ (w : ℝ) * r by
      have hh := (div_le_iff₀ hrp).1 hobs
      have hk := mul_le_mul_of_nonneg_right h40 hrp.le
      nlinarith only [hh, hk])
  have hNpow : s ^ 20 / 9 ≤ (N : ℝ) := by simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hl
  have hN₀ : 3 ^ b₀ ≤ N := by
    have hsc : 9 * (3 : ℝ) ^ b₀ ≤ s :=
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hs₀
    have h : (3 : ℝ) ^ b₀ ≤ s ^ 20 / 9 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 9)).2
      (by simpa only [mul_comm (9 : ℝ)] using hsc.trans (le_self_pow₀ hs₁ (by decide : 20 ≠ 0)))
    exact_mod_cast h.trans hNpow
  have hP₀ : C * s / ν ≤ (P : ℝ) := by
    have hsc : C ≤ s := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hs₀
    have hp : s ^ (3 : ℕ) ≤ (P : ℝ) := by simpa only [P, Nat.cast_pow, Nat.cast_ofNat] using hj
    exact ((div_le_self (by positivity) hν).trans ((mul_le_mul_of_nonneg_right hsc hs.le).trans
      (by rw [← pow_two]; exact pow_le_pow_right₀ hs₁ (by decide : 2 ≤ 3)))).trans hp
  have hOdd : Odd (3 : ℕ) := by decide
  have hu : U = smallSquare (N * (P * (w*r))) (by positivity) := by
    dsimp only [U, smallSquare]
    congr 1
  have hnew' : (fun i j => ∫ ω, normalizedCellMatrix4 (smallSquare (N * (P * (w*r))) (by positivity))
    ((cellData (Iic (L - 2)) K' (Iic_subset_Iic.mpr hK') (smallSquare (N * (P * (w*r))) (by positivity)) 0).toFun ω)
      ν hν₀ t i j ∂law D) = Matrix.diagonal ![s⁻¹ * a, s⁻¹ * a, s * b, s * b] := by
    rw [← hu]
    exact hnewn
  have hcard : ((N * P : ℕ) : ℝ) ^ 2 ≤ 9 * s ^ 46 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, N, P] using hcount
  have hUlog' : 2 + Real.logb 2 (2 + ((N * (P * (w*r)) : ℕ) : ℝ) ^ 2) ≤ CL * s ^ 2 := by rwa [← hrEq]
  have hc := hcompare N P w r hN hP hw hr (hOdd.pow) (hOdd.pow) (hOdd.pow) (hOdd.pow) hR₁ hL1 hK hK'
    hν hνs hS hd hd' hN₀ hP₀ hNpow hlogR hfour hsmall hbJ hGrid hrlog hLlog hUlog' hsmall' hβ
    hsize hobs hObsPow hcard holdn hnew'
  have hab : (s⁻¹ * a) * (s * b) = a * b := by
    rw [show (s⁻¹ * a) * (s * b) = (s⁻¹ * s) * (a * b) by ring, inv_mul_cancel₀ hs.ne', one_mul]
  have hbdiv : s / (s * b) = b⁻¹ := by
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  simpa only [hab, hbdiv] using hc

/-- Proposition 6.1 with the manuscript's dyadic radii and triadic sides,
conditional on the old and new scalar mean-matrix identities and the
crossing, sign and mixing inputs. -/
theorem exists_planar_short_radius_comparison
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (hmix : ConditionalLocalMixing D) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) :
    ∃ (x M : ℕ) (C d₀ s₀ θ₁ : ℝ), 0 < C ∧ 0 < d₀ ∧ 1 ≤ s₀ ∧ 0 < θ₁ ∧ θ₁ < 1 ∧
      ∀ (k n k' n' : ℕ) {ν s d a b : ℝ} (hν : 1 ≤ ν), ν ≤ s → s₀ ≤ s → 0 ≤ d → d ≤ d₀ →
      let r : ℕ := 3 ^ k
      let R : ℝ := 2 ^ n
      let r' : ℕ := 3 ^ k'
      let L : ℝ := 2 ^ n'
      c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R → 1 + Real.log R ≤ C₁ * s ^ 2 →
      s ^ x / 10 ≤ R / r → R / r ≤ 10 * s ^ x →
      s ^ M ≤ (r' : ℝ) / r → (r' : ℝ) / r < 3 * s ^ M →
      s ^ x ≤ L / r' → L / r' < 2 * s ^ x →
      let Q := smallSquare r (by positivity)
      let U := smallSquare r' (by positivity)
      let hν₀ : 0 < ν := by linarith
      let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) Q 0
      let g' := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) U 0
      (fun i j => ∫ ω, rawCellMatrix4 Q (g.toFun ω) ν hν₀ i j ∂law D) =
        Matrix.diagonal ![s * (1 + d / 2), s * (1 + d / 2), s⁻¹, s⁻¹] →
      (fun i j => ∫ ω, rawCellMatrix4 U (g'.toFun ω) ν hν₀ i j ∂law D) =
        Matrix.diagonal ![a, a, b, b] →
      2 * (a * b - 1) ≤ θ₁ * d + C * (Real.log s / s) ∧
        |b⁻¹ - s| ≤ C * (s * d + (Real.log s) ^ 2) := by
  obtain ⟨x, _, M, _, h⟩ := exists_planar_short_radius_comparison_above S E hcross hS hf hmix hc₁ hC₁ 0
  exact ⟨x, M, h⟩

/-- Proposition 6.1 on the phase-augmented planar square-ice law. The
scalar mean matrices and their positivity bounds follow from square symmetry
and finite-cell duality. -/
theorem exists_planar_short_radius_comparison_of_balanced_limit
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice plane.model.π)
    (hcross : O1AECount.AEInterface plane.model E) (hS : CoherentE3Input plane.model)
    (hmix : ConditionalLocalMixing plane.model)
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) :
    ∃ (x M : ℕ) (C d₀ s₀ θ₁ : ℝ), 0 < C ∧ 0 < d₀ ∧ 1 ≤ s₀ ∧ 0 < θ₁ ∧ θ₁ < 1 ∧
      ∀ (k n k' n' : ℕ) {ν : ℝ} (hν : 1 ≤ ν),
      let r : ℕ := 3 ^ k
      let R : ℝ := 2 ^ n
      let r' : ℕ := 3 ^ k'
      let L : ℝ := 2 ^ n'
      let Q := smallSquare r (by positivity)
      let U := smallSquare r' (by positivity)
      let hν₀ : 0 < ν := by linarith
      let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) Q 0
      let g' := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) U 0
      let A : Mat := fun i j => ∫ ω, rawCellMatrix4 Q (g.toFun ω) ν hν₀ i j ∂law plane.model
      let A' : Mat := fun i j => ∫ ω, rawCellMatrix4 U (g'.toFun ω) ν hν₀ i j ∂law plane.model
      let s := (A 2 2)⁻¹
      let d := 2 * (A 0 0 * A 2 2 - 1)
      s₀ ≤ s → d ≤ d₀ →
      c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R → 1 + Real.log R ≤ C₁ * s ^ 2 →
      s ^ x / 10 ≤ R / r → R / r ≤ 10 * s ^ x →
      s ^ M ≤ (r' : ℝ) / r → (r' : ℝ) / r < 3 * s ^ M →
      s ^ x ≤ L / r' → L / r' < 2 * s ^ x →
      2 * (A' 0 0 * A' 2 2 - 1) ≤ θ₁ * d + C * (Real.log s / s) ∧
        |(A' 2 2)⁻¹ - s| ≤ C * (s * d + (Real.log s) ^ 2) := by
  obtain ⟨x, M, C, d₀, s₀, θ₁, hC, hd₀, hs₀, hθ₀, hθ₁, hcmp⟩ :=
    exists_planar_short_radius_comparison S E hcross hS
      (RealPlanarRadiusCutoff.ae_finiteComponentAt_of_source S) hmix hc₁ hC₁
  refine ⟨x, M, C, d₀, s₀, θ₁, hC, hd₀, hs₀, hθ₀, hθ₁, ?_⟩
  intro k n k' n' ν hν r R r' L Q U hν₀ g g' A A' s d hs hd hlo hhi hRlo hRhi hrlo hrhi hLlo hLhi
  obtain ⟨a₀, b₀, hb₀, hab₀, hνb, hA⟩ :=
    cellData_raw_mean_scalar plane.measurePreserving_reflect plane.measurePreserving_transpose
      plane.measurePreserving_reverse (R - 2) ⌈R⌉₊
      (by linarith [Nat.le_ceil R]) (show 0 < r by positivity) hν₀
  obtain ⟨a', b', _, _, _, hA'⟩ :=
    cellData_raw_mean_scalar plane.measurePreserving_reflect plane.measurePreserving_transpose
      plane.measurePreserving_reverse (L - 2) ⌈L⌉₊
      (by linarith [Nat.le_ceil L]) (show 0 < r' by positivity) hν₀
  change A = _ at hA
  change A' = _ at hA'
  have he₀ : A 0 0 = a₀ := by rw [hA]; rfl
  have he₂ : A 2 2 = b₀ := by rw [hA]; rfl
  have he₀' : A' 0 0 = a' := by rw [hA']; rfl
  have he₂' : A' 2 2 = b' := by rw [hA']; rfl
  have hse : s = b₀⁻¹ := by dsimp only [s]; rw [he₂]
  have hde : d = 2 * (a₀ * b₀ - 1) := by dsimp only [d]; rw [he₀, he₂]
  have hνs : ν ≤ s := by
    rw [hse]
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hν₀) hb₀).mpr hνb
  have hdnon : 0 ≤ d := by rw [hde]; linarith only [hab₀]
  have he : s * (1 + d / 2) = a₀ := by
    rw [hse, hde]
    field_simp [hb₀.ne']
    ring
  have hold : A = Matrix.diagonal ![s * (1 + d / 2), s * (1 + d / 2), s⁻¹, s⁻¹] := by
    rw [he, hse, inv_inv]
    exact hA
  simpa only [he₀', he₂'] using
    hcmp k n k' n' hν hνs hs hdnon hd hlo hhi hRlo hRhi hrlo hrhi hLlo hLhi hold hA'

end
end SquareIce.FiniteCell.ShortInterval
