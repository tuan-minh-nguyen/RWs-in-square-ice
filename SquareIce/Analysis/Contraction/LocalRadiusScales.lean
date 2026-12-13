import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SquareIce.Analysis.SpectralEstimates.DyadicSummation

/-!
# Radii for the local regularization estimate

At level j the averaging radius is 2^j/(1+j)^a. A circuit before
radius 2^j/8 protects this region. The lower bound on the lattice radius
of a component selected at planar radius 2^j is 2^j - 2. The fourth root
of the failure probability is summable once a is large enough.
-/

open scoped BigOperators Topology
open Filter

namespace SquareIce.Analysis.LocalRadiusScales

open O2DyadicSummation

private lemma dyadicRate_inv (a j : ℕ) :
    (dyadicRate a j)⁻¹ = (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ a := by
  unfold dyadicRate
  rw [one_div, inv_pow]
  field_simp

/-- Every positive arm exponent admits a positive integer averaging exponent
with a summable bound on the local regularization error. -/
theorem exists_averaging_exponent {β : ℝ} (hβ : 0 < β) :
    ∃ a : ℕ, 1 ≤ a ∧ 8 ≤ (a : ℝ) * β := by
  obtain ⟨a, ha⟩ := exists_nat_ge (max 1 (8 / β))
  exact ⟨a, by exact_mod_cast (le_max_left (1 : ℝ) (8 / β)).trans ha,
    (div_le_iff₀ hβ).1 ((le_max_right (1 : ℝ) (8 / β)).trans ha)⟩

/-- The local circuit estimate applies at every sufficiently large dyadic
level. Its fourth-root probability factor is bounded by an inverse square. -/
theorem eventually_averaging_radii (a : ℕ) (ha : 1 ≤ a) {β : ℝ} (_hβ : 0 < β)
    (hpower : 8 ≤ (a : ℝ) * β) :
    ∃ N : ℕ, ∀ j ≥ N,
      let r := (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ a
      let R := (2 : ℝ) ^ j / 8
      4 ≤ r ∧ r ≤ R / 2 ∧ 1 + 4 * R ≤ (2 : ℝ) ^ j - 2 ∧
        (r / R) ^ (β / 4) ≤ (8 : ℝ) ^ (β / 4) / ((j : ℝ) + 1) ^ 2 := by
  have hsmall := (tendsto_order.1 (summable_dyadicRate a).tendsto_atTop_zero).2
    (1 / 4) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  refine ⟨max N 15, ?_⟩
  intro j hj
  dsimp only
  let b : ℝ := (j : ℝ) + 1
  have hb : 16 ≤ b := by
    have hj' : (15 : ℕ) ≤ j := (le_max_right N 15).trans hj
    have h : (15 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj'
    dsimp [b]
    linarith
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hpowj : 8 ≤ (2 : ℝ) ^ j := by
    have hj' : 3 ≤ j := (by decide : 3 ≤ 15).trans ((le_max_right N 15).trans hj)
    calc
      8 = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj'
  have hba : 16 ≤ b ^ a := hb.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hb1 ha)
  have hratio : ((2 : ℝ) ^ j / b ^ a) / ((2 : ℝ) ^ j / 8) = 8 / b ^ a := by
    field_simp
  refine ⟨?_, ?_, by linarith, ?_⟩
  · rw [← dyadicRate_inv a j]
    have hd : 0 < dyadicRate a j := by unfold dyadicRate; positivity
    rw [← one_div, le_div_iff₀ hd]
    linarith [hN j ((le_max_left N 15).trans hj)]
  · apply (div_le_div_iff_of_pos_right (show 0 < (2 : ℝ) ^ j / 8 by positivity)).1
    have hhalf : ((2 : ℝ) ^ j / 8 / 2) / ((2 : ℝ) ^ j / 8) = 1 / 2 := by field_simp
    rw [hratio, hhalf]
    apply (div_le_iff₀ (pow_pos hb0 a)).2
    linarith
  · rw [hratio, Real.div_rpow (by norm_num) (by positivity)]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [← Real.rpow_natCast b a, ← Real.rpow_mul hb0.le, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)

theorem sum_Ico_inv_succ_sq_le {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    (∑ j ∈ Finset.Ico n m, (((j : ℝ) + 1) ^ 2)⁻¹) ≤ (n : ℝ)⁻¹ := by
  have hI : (Finset.Ico n m).image Nat.succ = Finset.Ioc n m := by
    ext k
    simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_Ioc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hk
      exact ⟨k - 1, by omega, by omega⟩
  calc
    _ = ∑ i ∈ Finset.Ioc n m, ((i : ℝ) ^ 2)⁻¹ := by
      rw [← hI, Finset.sum_image (fun _ _ _ _ h => Nat.succ_injective h)]
      simp only [Nat.cast_succ]
    _ ≤ (n : ℝ)⁻¹ - (m : ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub hn.ne' hnm
    _ ≤ (n : ℝ)⁻¹ := sub_le_self _ (by positivity)

end SquareIce.Analysis.LocalRadiusScales
