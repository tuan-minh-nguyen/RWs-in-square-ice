import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real

/-! # Uniform occupation bounds for nonnegative observables -/

set_option autoImplicit false

open MeasureTheory Filter Set

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem grid_approximation {d u E x : ℝ} {J : ℕ} (hd : 0 < d)
    (hE : 0 ≤ E) (hmesh : 2 * d * E ≤ x) (hu : u ∈ Icc 0 (J * d))
    (I : ℝ → ℝ) (hmono : MonotoneOn I (Icc 0 (J * d)))
    (hgrid : ∀ j : ℕ, j ≤ J → |I (j * d) - j * d * E| ≤ x / 2) :
    |I u - u * E| ≤ x := by
  let y := u / d
  have hy : 0 ≤ y := div_nonneg hu.1 hd.le
  have hyJ : y ≤ J := (div_le_iff₀ hd).2 hu.2
  have h₁ : ⌊y⌋₊ ≤ J := by exact_mod_cast (Nat.floor_le hy).trans hyJ
  have h₂ : ⌈y⌉₊ ≤ J := Nat.ceil_le.2 hyJ
  have ht₁ : (⌊y⌋₊ : ℝ) * d ≤ u := (le_div_iff₀ hd).1 (Nat.floor_le hy)
  have ht₂ : u ≤ (⌈y⌉₊ : ℝ) * d := (div_le_iff₀ hd).1 (Nat.le_ceil y)
  have hlow := hmono (show (⌊y⌋₊ : ℝ) * d ∈ Icc 0 (J * d) from
    ⟨by positivity, ht₁.trans hu.2⟩) hu ht₁
  have hupp := hmono hu (show (⌈y⌉₊ : ℝ) * d ∈ Icc 0 (J * d) from
    ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) hd.le⟩) ht₂
  have hgap := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (⌈y⌉₊ : ℝ) ≤ (⌊y⌋₊ : ℝ) + 1 by exact_mod_cast Nat.ceil_le_floor_add_one y) hd.le) hE
  apply abs_le.mpr
  constructor
  · linarith only [hlow, hgap, hmesh, (abs_le.mp (hgrid _ h₁)).1,
      mul_le_mul_of_nonneg_right ht₂ hE]
  · linarith only [hupp, hgap, hmesh, (abs_le.mp (hgrid _ h₂)).2,
      mul_le_mul_of_nonneg_right ht₁ hE]

/-- Using monotonicity of the uncentred time integral, we reduce the event
over all times to a union of events at the endpoints of equal subintervals. -/
theorem occupation_grid_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (I : ℝ → Ω → ℝ) {E x T m P : ℝ} {J : ℕ}
    (hE : 0 ≤ E) (_hx : 0 < x) (hT : 0 < T) (hm : 0 < m) (hJ : 0 < J)
    (hmesh : 2 * m * T * E ≤ J * x)
    (hmono : ∀ q, MonotoneOn (fun t => I t q) (Icc 0 (m * T)))
    (hfixed : ∀ t ∈ Icc 0 (m * T), μ.real {q | |I t q - t * E| > x / 2} ≤ P) :
    μ.real {q | ∃ t ∈ Icc 0 m, |I (T * t) q - T * t * E| > x} ≤ (J + 1 : ℝ) * P := by
  let d := m * T / J
  have hd : 0 < d := by unfold d; positivity
  have hend : (J : ℝ) * d = m * T := mul_div_cancel₀ _ (by positivity)
  have hdE : 2 * d * E ≤ x := by
    apply le_of_mul_le_mul_left _ (show 0 < (J : ℝ) by positivity)
    linarith only [hmesh, congrArg (fun z : ℝ => z * E) hend]
  let bad (j : Fin (J + 1)) := {q | |I (j.val * d) q - j.val * d * E| > x / 2}
  have hbad (j : Fin (J + 1)) : μ.real (bad j) ≤ P := by
    apply hfixed
    rw [← hend]
    exact ⟨by positivity, mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Nat.le_of_lt_succ j.isLt)) hd.le⟩
  have hsub : {q | ∃ t ∈ Icc 0 m, |I (T * t) q - T * t * E| > x} ⊆ ⋃ j, bad j := by
    rintro q ⟨t, ht, he⟩
    by_contra hq
    have ht' : T * t ∈ Icc 0 (J * d) := by
      rw [hend, mul_comm m]
      exact ⟨mul_nonneg hT.le ht.1, mul_le_mul_of_nonneg_left ht.2 hT.le⟩
    apply (not_le.mpr he)
    refine grid_approximation hd hE hdE ht' (fun u => I u q) (by rw [hend]; exact hmono q) ?_
    intro j hj
    exact le_of_not_gt (fun h => hq (mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_of_le hj⟩, h⟩))
  calc
    _ ≤ μ.real (⋃ j, bad j) := measureReal_mono hsub
    _ ≤ ∑ j, μ.real (bad j) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _j : Fin (J + 1), P := Finset.sum_le_sum (fun j _ => hbad j)
    _ = _ := by simp

theorem eventually_occupation_grid {m C δ : ℝ} (hm : 0 < m) (_hC : 0 < C) (hδ : δ < 1) :
    ∀ᶠ s : ℝ in atTop, ∀ {J : ℕ} {T E : ℝ}, 0 < T → E ≤ C * s → s ^ 2 ≤ (J : ℝ) →
      2 * m * T * E ≤ J * (T * s ^ (-δ)) := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_rpow_atTop (sub_pos.mpr hδ)).eventually
    (eventually_ge_atTop (2 * m * C))] with s hs hpow
  intro J T E hT hE hJ
  calc
    _ ≤ 2 * m * T * (C * s) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = (2 * m * C) * (T * s) := by ring
    _ ≤ s ^ (1 - δ) * (T * s) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = s ^ 2 * (T * s ^ (-δ)) := by rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hJ (by positivity)

theorem occupation_grid_cost {s C : ℝ} {J : ℕ}
    (hs : 1 ≤ s) (hC : 0 ≤ C) (hJ : (J : ℝ) ≤ 2 * s ^ 2) :
    (J + 1 : ℝ) * (C * s ^ (-14 : ℝ)) ≤ 3 * C * s ^ (-12 : ℝ) := by
  have hs₀ := zero_lt_one.trans_le hs
  refine (mul_le_mul_of_nonneg_right
    (show (J + 1 : ℝ) ≤ 3 * s ^ 2 by linarith only [hJ, one_le_pow₀ hs (n := 2)])
    (by positivity : 0 ≤ C * s ^ (-14 : ℝ))).trans_eq ?_
  rw [show (-12 : ℝ) = 2 + -14 by norm_num, Real.rpow_add hs₀, Real.rpow_two]; ring

end
end SquareIce.FiniteCell.ShortInterval
