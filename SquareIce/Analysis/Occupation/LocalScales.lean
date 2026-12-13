import SquareIce.Analysis.Normalization.RateComparison

/-! # The side length and the cutoff in Proposition 6.12 -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set
open SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale

namespace SquareIce.FiniteCell.ShortInterval

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)

include S hS P hmix

/-- We compare the logarithm of the side with the transverse energy, using
the identification on one fixed large symmetric coefficient. -/
theorem exists_planar_side_energy_bound :
    ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let r : ℕ := 3 ^ k
      let s := Real.sqrt (planarCumulativeEnergy plane.model r)
      1 ≤ s ∧ Real.log r ≤ C * s ^ 2 := by
  obtain ⟨x, hx, ν, hν, hsel⟩ := exists_planar_uniform_cell_identification plane S hS P hmix 2
  obtain ⟨K, hK, i, hi⟩ := hsel ν le_rfl
  obtain ⟨H, hH, hincr⟩ := exists_planar_energy_increment S hS
  have hx' : (1 : ℝ) + 1 ≤ (x : ℝ) := by norm_num; exact_mod_cast hx
  obtain ⟨_, C, _, _, hC, _, hsc⟩ := exists_planar_rate_scales hK hH one_pos ν x hx'
  obtain ⟨_, _, j, hj⟩ := hsc 1 one_pos
  refine ⟨C, hC, max i j, ?_⟩
  intro k hk r s
  obtain ⟨n, hu, _, hlo, hhi, _, hd, hid⟩ :=
    hi k ((le_max_left _ _).trans hk) hν le_rfl le_rfl
  obtain ⟨_, hνs, _, _, _, _, _, hlog, hr, hrR, _⟩ :=
    (hj k ((le_max_right _ _).trans hk)).2.2 (n := n) (w := planarCumulativeEnergy plane.model r)
      hν le_rfl hu hlo hhi hd hid (fun hr' hrR' => hincr hr' hrR')
  have h : (r : ℝ) ≤ 2 + (2 : ℝ) ^ n := by
    dsimp only [r]
    linarith only [hr, hrR]
  exact ⟨hν.trans hνs, (Real.log_le_log (by dsimp only [r]; positivity) h).trans
    ((le_add_of_nonneg_left zero_le_one).trans hlog)⟩

/-- At the least dyadic cutoff we have the same logarithmic bound, for
any fixed power and multiplicative constant in Proposition 6.9. -/
theorem exists_planar_local_scale_bounds (x : ℕ) {J : ℝ} (hJ : 1 ≤ J) :
    ∃ K > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let r : ℕ := 3 ^ k
      let s := Real.sqrt (planarCumulativeEnergy plane.model r)
      ∀ R : ℝ, IsLeast {v : ℝ | (∃ m : ℕ, v = 2 ^ m) ∧ J * r * s ^ x ≤ v} R →
        1 ≤ s ∧ (r : ℝ) ≤ R ∧ Real.log (2 + R) ≤ K * s ^ 2 := by
  obtain ⟨C, hC, i, hi⟩ := exists_planar_side_energy_bound plane S hS P hmix
  refine ⟨4 * J + C + x, by positivity, i, ?_⟩
  intro k hk r s R hR
  obtain ⟨hs, hl⟩ := hi k hk
  change 1 ≤ s at hs
  change Real.log r ≤ C * s ^ 2 at hl
  have hr : 1 ≤ (r : ℝ) := by exact_mod_cast (show 0 < r by dsimp only [r]; positivity)
  have hr' : (r : ℝ) ≤ J * r * s ^ x :=
    (le_mul_of_one_le_left (by positivity) hJ).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs))
  refine ⟨hs, hr'.trans hR.1.2, ?_⟩
  obtain ⟨m, hm, hm'⟩ := exists_least_rate_cutoff (J * r * s ^ x)
  have hupper := (hR.2 (show (2 : ℝ) ^ m ∈ _ from ⟨⟨m, rfl⟩, hm.1⟩)).trans (hm' (hr.trans hr'))
  have hle : 2 + R ≤ 4 * J * r * s ^ x := by linarith only [hupper, hr, hr']
  have h := Real.log_le_log (by linarith only [hr, hr', hR.1.2] : 0 < 2 + R) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at h
  have hsq : s ≤ s ^ 2 := by nlinarith
  have h₀ : Real.log (4 * J) ≤ 4 * J * s ^ 2 :=
    ((Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)).trans
      (le_mul_of_one_le_right (by positivity) (hs.trans hsq))
  have h₁ := mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (by positivity : 0 < s)).trans
      ((sub_le_self _ zero_le_one).trans hsq)) (Nat.cast_nonneg (α := ℝ) x)
  linarith only [h, hl, h₀, h₁]

end SquareIce.FiniteCell.ShortInterval
