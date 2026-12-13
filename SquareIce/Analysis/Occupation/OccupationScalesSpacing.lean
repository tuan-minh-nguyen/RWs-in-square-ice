import SquareIce.Analysis.Occupation.OccupationScales

/-! # Spacing the samples of a local function in Proposition 6.13 -/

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

theorem occupation_exponent_pos {A γ : ℝ} {x : ℕ} (hγ : 0 < γ)
    (hA : 100 < γ * (A - x)) : 0 < A := by
  have h := pos_of_mul_pos_right (show 0 < γ * (A - (x : ℝ)) by linarith only [hA]) hγ.le
  exact (Nat.cast_nonneg (α := ℝ) x).trans_lt (sub_pos.mp h)

private theorem ceil_le_twice {y : ℝ} (hy : 1 ≤ y) : (⌈y⌉₊ : ℝ) ≤ 2 * y :=
  (Nat.ceil_lt_add_one (zero_le_one.trans hy)).le.trans (by linarith only [hy])

private theorem spacing_ratio {γ s : ℝ} (hγ : 0 < γ) (hs : 1 ≤ s) {L : ℕ} (hL : 1 ≤ L) :
    let t := ⌈(2 * (L : ℝ)) * s ^ (62 / γ)⌉₊
    2 * L ≤ t ∧ ((L : ℝ) / t) ^ γ ≤ s ^ (-62 : ℝ) := by
  intro t
  have hs₀ := zero_lt_one.trans_le hs
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L from hL)
  have hpow := Real.one_le_rpow hs (by positivity : (0 : ℝ) ≤ 62 / γ)
  have hlow : 2 * (L : ℝ) * s ^ (62 / γ) ≤ t := Nat.le_ceil _
  have hlt : 2 * (L : ℝ) ≤ t :=
    (le_mul_of_one_le_right (by positivity) hpow).trans hlow
  have ht : 0 < (t : ℝ) := lt_of_lt_of_le (by positivity) hlt
  refine ⟨by exact_mod_cast hlt, ?_⟩
  have h : (L : ℝ) / t ≤ s ^ (-(62 / γ)) := by
    rw [Real.rpow_neg hs₀.le, ← one_div, div_le_div_iff₀ ht (by positivity)]
    linarith only [hlow, ht]
  refine (Real.rpow_le_rpow (by positivity) h hγ.le).trans_eq ?_
  rw [← Real.rpow_mul hs₀.le, neg_mul, div_mul_cancel₀ _ hγ.ne']

private theorem spacing_cost {γ A s T C R : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (x : ℕ) (hA : 100 < γ * (A - (x : ℝ))) (hs : 1 ≤ s) (hT : 0 < T) (hC : 0 < C)
    (hR : 1 ≤ R) (hRT : R ^ 2 / T ≤ C * s ^ (2 * ((x : ℝ) - A))) :
    let N := ⌈s ^ (24 : ℕ)⌉₊
    let L := 14 * ⌈R⌉₊
    let t := ⌈(2 * (L : ℝ)) * s ^ (62 / γ)⌉₊
    (4 * (N : ℝ) * t) ^ 2 ≤ (896 ^ 2 * C) * T * s ^ (-28 : ℝ) := by
  intro N L t
  have hs₀ := zero_lt_one.trans_le hs
  have hN : (N : ℝ) ≤ 2 * s ^ 24 := ceil_le_twice (one_le_pow₀ hs)
  have hL : 1 ≤ (L : ℝ) ∧ (L : ℝ) ≤ 28 * R := by
    dsimp only [L]
    push_cast
    constructor <;> linarith only [hR, Nat.le_ceil R, ceil_le_twice hR]
  have ht : (t : ℝ) ≤ 112 * R * s ^ (62 / γ) := by
    have h₁ := Real.one_le_rpow hs (by positivity : (0 : ℝ) ≤ 62 / γ)
    refine (ceil_le_twice (one_le_mul_of_one_le_of_one_le (show 1 ≤ 2 * (L : ℝ) by
      linarith only [hL.1]) h₁)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hL.2 (zero_le_one.trans h₁)]
  have hcost : 4 * (N : ℝ) * t ≤ 896 * R * s ^ (24 + 62 / γ) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num : (0 : ℝ) ≤ 4))
      ht (by positivity) (by positivity)).trans_eq ?_
    rw [Real.rpow_add hs₀, show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hexp : 2 * ((x : ℝ) - A) + (24 + 62 / γ) * 2 ≤ -28 := by
    apply le_of_mul_le_mul_left _ hγ
    have he : γ * (62 / γ) = 62 := mul_div_cancel₀ _ hγ.ne'
    linarith only [hA, hγ₁, he]
  calc
    _ ≤ (896 * R * s ^ (24 + 62 / γ)) ^ 2 := pow_le_pow_left₀ (by positivity) hcost 2
    _ = 896 ^ 2 * R ^ 2 * (s ^ (24 + 62 / γ)) ^ 2 := by rw [mul_pow, mul_pow]
    _ ≤ 896 ^ 2 * (C * s ^ (2 * ((x : ℝ) - A)) * T) * (s ^ (24 + 62 / γ)) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hT).1 hRT) (by positivity)) (sq_nonneg _)
    _ = (896 ^ 2 * C) * T * s ^ (2 * ((x : ℝ) - A) + (24 + 62 / γ) * 2) := by
      rw [Real.rpow_add hs₀ (2 * ((x : ℝ) - A)), Real.rpow_mul hs₀.le (24 + 62 / γ), Real.rpow_two]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs hexp) (by positivity)

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)

include S hS P hmix

/-- We space the samples so that the mixing error is at most the inverse
sixty-second power of the amplitude. The total displacement of the
sampling points is small compared with the square root of the horizon. -/
theorem exists_occupation_spacing {A γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (x : ℕ)
    (hA : 100 < γ * (A - (x : ℝ))) {J₀ : ℝ} (hJ₀ : 1 ≤ J₀) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let T := (2 : ℝ) ^ n
      let r := occupationSide plane.model A n
      let s := occupationScale plane.model A n
      ∀ R : ℝ, IsLeast {v : ℝ | (∃ m : ℕ, v = 2 ^ m) ∧ J₀ * r * s ^ x ≤ v} R →
        let J := ⌈s ^ (2 : ℕ)⌉₊
        let N := ⌈s ^ (24 : ℕ)⌉₊
        let L := 14 * ⌈R⌉₊
        let t := ⌈(2 * (L : ℝ)) * s ^ (62 / γ)⌉₊
        1 ≤ s ∧ s ^ 2 ≤ (J : ℝ) ∧ (J : ℝ) ≤ 2 * s ^ 2 ∧
          s ^ 24 ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * s ^ 24 ∧ 1 ≤ L ∧ 2 * L ≤ t ∧
          ((L : ℝ) / t) ^ γ ≤ s ^ (-62 : ℝ) ∧ (4 * (N : ℝ) * t) ^ 2 ≤ C * T * s ^ (-28 : ℝ) := by
  have hA₀ := occupation_exponent_pos hγ hA
  obtain ⟨_, C, _, hC, h⟩ := exists_planar_occupation_scales plane S hS P hmix hA₀ x hJ₀
  refine ⟨896 ^ 2 * C, by positivity, ?_⟩
  filter_upwards [h] with n hn
  intro T r s R hR J N L t
  have hs : 1 ≤ s := hn.1
  have hr : 1 ≤ (r : ℝ) := by exact_mod_cast (show 0 < r from occupationSide_pos plane.model A n)
  have hbase : (r : ℝ) ≤ J₀ * r * s ^ x :=
    (le_mul_of_one_le_left (zero_le_one.trans hr) hJ₀).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hJ₀) (zero_le_one.trans hr))
        (one_le_pow₀ hs))
  have hR₁ := hr.trans (hbase.trans hR.1.2)
  have hL : 1 ≤ L := by
    have hceil : 1 ≤ ⌈R⌉₊ := by exact_mod_cast (hR₁.trans (Nat.le_ceil R))
    dsimp only [L]
    omega
  obtain ⟨ht, hmix'⟩ := spacing_ratio hγ hs hL
  exact ⟨hs, Nat.le_ceil _, ceil_le_twice (one_le_pow₀ hs), Nat.le_ceil _,
    ceil_le_twice (one_le_pow₀ hs), hL, ht, hmix', spacing_cost hγ hγ₁ x hA hs
      (by dsimp only [T]; positivity) hC hR₁ (hn.2.2.2.2 R hR).1⟩

end
end SquareIce.FiniteCell.ShortInterval
