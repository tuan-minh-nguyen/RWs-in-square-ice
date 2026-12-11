import Mathlib.MeasureTheory.Integral.Bochner.Set
import SquareIce.Analysis.LocalRadiusScales

/-!
# Moments of the local regularization error

If the error vanishes on the event that a circuit protects the averaging
region, its moment is controlled by the failure probability and a moment
of twice the order.
-/

open MeasureTheory
open scoped BigOperators ENNReal

namespace SquareIce.Analysis

open LocalRadiusScales

/-- Hölder's inequality on the complement of the event of local constancy. -/
theorem integral_norm_pow_le_of_zero_on
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E}
    (p : ℕ) (hp : 0 < p) (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ)
    {G : Set Ω} (hG : MeasurableSet G) (hzero : ∀ᵐ ω ∂μ, ω ∈ G → f ω = 0) :
    (∫ ω, ‖f ω‖ ^ p ∂μ) ≤
      Real.sqrt (∫ ω, ‖f ω‖ ^ (2 * p) ∂μ) * Real.sqrt (μ.real Gᶜ) := by
  let F : Ω → ℝ := fun ω => ‖f ω‖ ^ p
  let I : Ω → ℝ := Gᶜ.indicator (fun _ => 1)
  have hp₀ : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  have hp_top : (p : ℝ≥0∞) ≠ ∞ := by simp
  have h₂ : MemLp F 2 μ := by
    have h := hf.norm_rpow_div (p : ℝ≥0∞)
    rw [Nat.cast_mul, ENNReal.mul_div_cancel_right hp₀ hp_top] at h
    simpa only [F, Nat.cast_ofNat, ENNReal.toReal_natCast, Real.rpow_natCast] using h
  have hI : MemLp I 2 μ := (memLp_const (1 : ℝ)).indicator hG.compl
  have hI0 : 0 ≤ᵐ[μ] I := ae_of_all μ fun ω => by
    by_cases hw : ω ∈ G <;> simp [I, hw]
  have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (f := F) (g := I) (ae_of_all μ fun _ => pow_nonneg (norm_nonneg _) _)
    hI0 (by simpa only [ENNReal.ofReal_ofNat] using h₂)
    (by simpa only [ENNReal.ofReal_ofNat] using hI)
  have hprod : (fun ω => F ω * I ω) =ᵐ[μ] F := by
    filter_upwards [hzero] with ω hω
    by_cases hw : ω ∈ G
    · simp [F, I, hw, hω hw, hp.ne']
    · simp [I, hw]
  have hpowI : (fun ω => I ω ^ (2 : ℝ)) = I := by
    funext ω
    by_cases hw : ω ∈ G <;> simp [I, hw]
  have hint : (∫ ω, I ω ∂μ) = μ.real Gᶜ := integral_indicator_one hG.compl
  rw [integral_congr_ae hprod, hpowI, hint, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  simpa only [F, Real.rpow_two, ← pow_mul, mul_comm p 2] using h

private theorem norm_Lp_two_eq_sqrt_integral
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} (f : Lp E 2 μ) :
    ‖f‖ = Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm
    two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Sum the local regularization errors of finitely many dyadic bands.
At each level a single event protects all the translated observables
in the support of the averaging weights. -/
theorem exists_norm_sum_averaged_sub_le
    {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsFiniteMeasure μ] (a : ℕ) (ha : 1 ≤ a)
    {β M : ℝ} (hβ : 0 < β) (hpower : 8 ≤ (a : ℝ) * β) (hM : 0 < M)
    (S : ℕ → Finset ι) (η : ℕ → ι → ℝ)
    (X : ℕ → Lp E 2 μ) (Y : ℕ → ι → Lp E 2 μ) (G : ℕ → Set Ω) (N₀ : ℕ)
    (hη : ∀ j ≥ N₀, ∀ z ∈ S j, 0 ≤ η j z)
    (hsum : ∀ j ≥ N₀, ∑ z ∈ S j, η j z = 1)
    (hG : ∀ j, MeasurableSet (G j))
    (hfail : ∀ j ≥ N₀, μ.real (G j)ᶜ ≤
      2 * (((2 : ℝ) ^ j / ((j : ℝ) + 1) ^ a) / ((2 : ℝ) ^ j / 8)) ^ β)
    (hfour : ∀ j ≥ N₀, ∀ z ∈ S j,
      MemLp (fun ω => (Y j z - X j) ω) 4 μ ∧
        (∫ ω, ‖(Y j z - X j) ω‖ ^ 4 ∂μ) ≤ M)
    (hzero : ∀ j ≥ N₀, ∀ z ∈ S j, ∀ᵐ ω ∂μ, ω ∈ G j → (Y j z - X j) ω = 0) :
    ∃ C > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ m ≥ n,
      ‖(∑ j ∈ Finset.Ico n m, ∑ z ∈ S j, η j z • Y j z) -
        ∑ j ∈ Finset.Ico n m, X j‖ ≤ C / (n : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := eventually_averaging_radii a ha hβ hpower
  let C := Real.sqrt (Real.sqrt M * Real.sqrt 2) * (8 : ℝ) ^ (β / 4)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, max N₀ (max N₁ 1), by omega, ?_⟩
  intro n hn m hnm
  have hband (j : ℕ) (hj : n ≤ j) :
      ‖(∑ z ∈ S j, η j z • Y j z) - X j‖ ≤ C / ((j : ℝ) + 1) ^ 2 := by
    have hj₀ : N₀ ≤ j := by omega
    obtain ⟨_, _, _, hrate⟩ := hN₁ j (by omega)
    let t := ((2 : ℝ) ^ j / ((j : ℝ) + 1) ^ a) / ((2 : ℝ) ^ j / 8)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have htranslate (z : ι) (hz : z ∈ S j) :
        ‖Y j z - X j‖ ≤ C / ((j : ℝ) + 1) ^ 2 := by
      obtain ⟨hf, hMbound⟩ := hfour j hj₀ z hz
      have hf' : MemLp (fun ω => (Y j z - X j) ω) ((2 * 2 : ℕ) : ℝ≥0∞) μ := by
        norm_num
        exact hf
      have h := integral_norm_pow_le_of_zero_on 2 (by decide) hf' (hG j) (hzero j hj₀ z hz)
      rw [norm_Lp_two_eq_sqrt_integral]
      calc
        _ ≤ Real.sqrt (Real.sqrt M * Real.sqrt (2 * t ^ β)) := by
          apply Real.sqrt_le_sqrt
          exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hMbound)
            (Real.sqrt_le_sqrt (hfail j hj₀)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = Real.sqrt (Real.sqrt M * Real.sqrt 2) * t ^ (β / 4) := by
          rw [Real.sqrt_mul (show 0 ≤ (2 : ℝ) by norm_num),
            ← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ Real.sqrt M * Real.sqrt 2)]
          congr 1
          rw [Real.sqrt_eq_rpow (t ^ β), ← Real.rpow_mul ht,
            Real.sqrt_eq_rpow (t ^ (β * (1 / 2))), ← Real.rpow_mul ht]
          congr 1
          ring
        _ ≤ _ := by
          unfold C
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hrate (Real.sqrt_nonneg _)
    have hbase : (∑ z ∈ S j, η j z • X j) = X j := by rw [← Finset.sum_smul, hsum j hj₀, one_smul]
    rw [← hbase, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]
    calc
      _ ≤ ∑ z ∈ S j, ‖η j z • (Y j z - X j)‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ S j, η j z * (C / ((j : ℝ) + 1) ^ 2) := by
        apply Finset.sum_le_sum
        intro z hz
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη j hj₀ z hz)]
        exact mul_le_mul_of_nonneg_left (htranslate z hz) (hη j hj₀ z hz)
      _ = _ := by rw [← Finset.sum_mul, hsum j hj₀, one_mul]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.Ico n m, C / ((j : ℝ) + 1) ^ 2 :=
      Finset.sum_le_sum fun j hj => hband j (Finset.mem_Ico.mp hj).1
    _ ≤ C / (n : ℝ) := by
      simp only [div_eq_mul_inv, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_Ico_inv_succ_sq_le (by omega) hnm) hC.le

/-- A bound on the change of the stream in L² transfers upper and lower
energy bounds through the two bounded linear maps defining the transverse
projection. -/
theorem transverseEnergy_bounds_of_approximation
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (P Q : E →L[𝕜] F) (u v : E) {ε : ℝ} (hclose : ‖u - v‖ ≤ ε) :
    (‖P u‖ ^ 2 + ‖Q u‖ ^ 2) / 2 - (‖P‖ ^ 2 + ‖Q‖ ^ 2) * ε ^ 2 ≤
      ‖P v‖ ^ 2 + ‖Q v‖ ^ 2 ∧
    ‖P v‖ ^ 2 + ‖Q v‖ ^ 2 ≤
      2 * (‖P u‖ ^ 2 + ‖Q u‖ ^ 2) + 2 * (‖P‖ ^ 2 + ‖Q‖ ^ 2) * ε ^ 2 := by
  have hnorm (T : E →L[𝕜] F) (x y : E) (hxy : ‖x - y‖ ≤ ε) :
      ‖T x‖ ^ 2 ≤ 2 * ‖T y‖ ^ 2 + 2 * ‖T‖ ^ 2 * ε ^ 2 := by
    have h₁ := (T.le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_left hxy (norm_nonneg T))
    rw [map_sub] at h₁
    have h₂ : ‖T x‖ ≤ ‖T y‖ + ‖T‖ * ε := by
      calc
        ‖T x‖ = ‖T y + (T x - T y)‖ := by rw [← add_sub_assoc, add_sub_cancel_left]
        _ ≤ ‖T y‖ + ‖T x - T y‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) h₁
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    nlinarith only [h₃, sq_nonneg (‖T y‖ - ‖T‖ * ε)]
  have hrev : ‖v - u‖ ≤ ε := by rwa [norm_sub_rev]
  constructor
  · nlinarith only [hnorm P u v hclose, hnorm Q u v hclose]
  · nlinarith only [hnorm P v u hrev, hnorm Q v u hrev]

end SquareIce.Analysis
