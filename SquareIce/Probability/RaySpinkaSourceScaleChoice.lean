import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option warningAsError true
namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

noncomputable section

/-- The dyadic upper rounding has a uniform factor two, including at 1. -/
theorem two_pow_clog_le_two_mul {a : ℕ} (ha : 1 ≤ a) :
    2 ^ Nat.clog 2 a ≤ 2 * a := by
  let q := Nat.clog 2 a
  change 2 ^ q ≤ 2 * a
  by_cases hq : q = 0
  · rw [hq, pow_zero]
    omega
  · have hprev : q - 1 < Nat.clog 2 a := by
      change q - 1 < q
      omega
    have hp : 2 ^ (q - 1) < a := Nat.pow_lt_of_lt_clog hprev
    calc
      2 ^ q = 2 ^ (q - 1 + 1) := by congr 1; omega
      _ = 2 ^ (q - 1) * 2 := pow_succ _ _
      _ ≤ 2 * a := by omega

/-- Actual initial and protected exponents for a colour observation of
radius r+1 supporting arrows based in radius r. -/
theorem sourceScaleParameters (C₀ r t : ℕ)
    (hC : 1 ≤ C₀) (hr : 1 ≤ r) (ht : 128 * (C₀ * r) ≤ t) :
    let q := Nat.clog 2 (C₀ * (r + 1))
    let L := Nat.log 2 (t / 16) - q
    C₀ * (r + 1) ≤ 2 ^ q ∧
      2 ^ (q + L) ≤ t / 16 ∧ t ≤ 128 * (C₀ * r) * 2 ^ L := by
  let a := C₀ * r
  let A := C₀ * (r + 1)
  let q := Nat.clog 2 A
  let s := Nat.log 2 (t / 16)
  have ha : 1 ≤ a := by
    dsimp [a]
    simpa using Nat.mul_le_mul hC hr
  have hA : 1 ≤ A := by
    dsimp [A]
    have hr' : 1 ≤ r + 1 := by omega
    simpa using Nat.mul_le_mul hC hr'
  have hC' : C₀ ≤ a := by
    simpa [a] using Nat.mul_le_mul_left C₀ hr
  have hAupper : A ≤ 2 * a := by
    dsimp [A]
    rw [Nat.mul_add, Nat.mul_one]
    change a + C₀ ≤ 2 * a
    omega
  have hqlo : A ≤ 2 ^ q := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) A
  have hqhi : 2 ^ q ≤ 2 * A := two_pow_clog_le_two_mul hA
  have hqhi' : 2 ^ q ≤ 4 * a := by omega
  change 128 * a ≤ t at ht
  have hqdiv : 2 ^ q ≤ t / 16 := by omega
  have hqle : q ≤ s := Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) hqdiv
  have hdiv : t / 16 ≠ 0 := by omega
  have hslo : 2 ^ s ≤ t / 16 := Nat.pow_log_le_self 2 hdiv
  have hshi : t / 16 < 2 ^ (s + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (t / 16)
  rw [pow_succ] at hshi
  have htupper : t ≤ 32 * 2 ^ s := by omega
  let L := s - q
  have hsum : q + L = s := by dsimp [L]; omega
  have hpows : 2 ^ s = 2 ^ q * 2 ^ L := by rw [← pow_add, hsum]
  refine ⟨hqlo, ?_, ?_⟩
  · change 2 ^ (q + L) ≤ t / 16
    rwa [hsum]
  · calc
      t ≤ 32 * 2 ^ s := htupper
      _ = (32 * 2 ^ q) * 2 ^ L := by rw [hpows, Nat.mul_assoc]
      _ ≤ (128 * a) * 2 ^ L := by
        apply Nat.mul_le_mul_right
        omega

/-- The same two exponents as existential witnesses. -/
theorem exists_sourceScaleParameters (C₀ r t : ℕ)
    (hC : 1 ≤ C₀) (hr : 1 ≤ r) (ht : 128 * (C₀ * r) ≤ t) :
    ∃ q L : ℕ, C₀ * (r + 1) ≤ 2 ^ q ∧
      2 ^ (q + L) ≤ t / 16 ∧ t ≤ 128 * (C₀ * r) * 2 ^ L :=
  ⟨Nat.clog 2 (C₀ * (r + 1)), Nat.log 2 (t / 16) - Nat.clog 2 (C₀ * (r + 1)),
    sourceScaleParameters C₀ r t hC hr ht⟩

/-- No auxiliary logarithmic scale-width assumption is needed once the
integer initial-scale comparison has been established. -/
theorem sourceScale_log_ratio {C₀ r t L : ℕ}
    (hC : 1 ≤ C₀) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hscale : t ≤ 128 * (C₀ * r) * 2 ^ L) :
    -Real.log ((r : ℝ) / t) / Real.log 2 ≤
      (L : ℝ) + Real.log (128 * (C₀ : ℝ)) / Real.log 2 := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hC' : 0 < (C₀ : ℝ) := by exact_mod_cast (show 0 < C₀ by omega)
  have hcast : (t : ℝ) ≤ 128 * ((C₀ : ℝ) * r) * (2 : ℝ) ^ L := by
    exact_mod_cast hscale
  have hratio : (t : ℝ) / r ≤ (128 * (C₀ : ℝ)) * (2 : ℝ) ^ L := by
    apply (div_le_iff₀ hr').2
    calc
      (t : ℝ) ≤ 128 * ((C₀ : ℝ) * r) * (2 : ℝ) ^ L := hcast
      _ = (128 * (C₀ : ℝ)) * (2 : ℝ) ^ L * r := by ring
  have hlog := Real.log_le_log (div_pos ht' hr') hratio
  rw [Real.log_div ht'.ne' hr'.ne',
    Real.log_mul (by positivity : (128 * (C₀ : ℝ)) ≠ 0)
      (by positivity : (2 : ℝ) ^ L ≠ 0),
    Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ hlog2).2
  rw [Real.log_div hr'.ne' ht'.ne', add_mul, div_mul_cancel₀ _ hlog2.ne']
  linarith

/-- For bounded aspect ratios a probability bound of one is sufficient. -/
theorem one_le_small_sourceScale_power {C₀ r t : ℕ} {α : ℝ}
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hα : 0 ≤ α)
    (hsmall : t ≤ 128 * (C₀ * r)) :
    1 ≤ (128 * (C₀ : ℝ)) ^ α * ((r : ℝ) / t) ^ α := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hr' : 0 ≤ (r : ℝ) := by positivity
  have hsmall' : (t : ℝ) ≤ 128 * ((C₀ : ℝ) * r) := by exact_mod_cast hsmall
  have hprod : 1 ≤ (128 * (C₀ : ℝ)) * ((r : ℝ) / t) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ ht').2
    simpa only [one_mul, mul_assoc] using hsmall'
  rw [← Real.mul_rpow (by positivity : 0 ≤ 128 * (C₀ : ℝ))
    (div_nonneg hr' ht'.le)]
  exact Real.one_le_rpow hprod hα

/-- A concrete positive horizon parameter with the required MGF budget. -/
theorem exists_source_horizon_parameter {theta M : ℝ}
    (hθ : 0 < theta) (hM : 1 ≤ M) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon * Real.log M ≤ theta / 2 := by
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM
  let e := theta / (2 * (1 + Real.log M))
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨e, he, ?_⟩
  calc
    e * Real.log M ≤ e * (1 + Real.log M) :=
      mul_le_mul_of_nonneg_left (by linarith) he.le
    _ = theta / 2 := by
      dsimp [e]
      have hden : 1 + Real.log M ≠ 0 := by linarith
      field_simp

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
