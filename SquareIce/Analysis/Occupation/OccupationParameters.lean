import SquareIce.Analysis.Occupation.LocalEstimates
import SquareIce.Analysis.Occupation.OccupationScalesSpacing
import SquareIce.Analysis.Occupation.OccupationGrid

/-! # Common choice of the cutoff for the occupation and drift estimates -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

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

private theorem drift_scale_bounds {r s R C₀ β H : ℝ} {x : ℕ} (hβ : 0 < β)
    (hx : 3296 / β + 1 ≤ (x : ℝ)) (hx₁ : 1 ≤ x)
    (hC₀ : 1 ≤ C₀) (hH : 0 < H) (hr : 4 ≤ r) (hs : 16 ≤ s)
    (hR : C₀ * r * s ^ x ≤ R) (hlog : Real.log (2 + R) ≤ H * s ^ 2) :
    let K := 5 + H + 2 * H / Real.log 2
    1 ≤ R ∧ r ≤ R / 16 ∧ 5 + Real.logb 2 (2 + r ^ 2) ≤ K * s ^ 2 ∧
      1 + Real.log (2 + R) ≤ K * s ^ 2 ∧ r / R ≤ 10 * s ^ (-(824 / β)) := by
  intro K
  have hs₁ : 1 ≤ s := by linarith only [hs]
  have hs₀ := zero_lt_one.trans_le hs₁
  have hr₀ : 0 < r := by linarith only [hr]
  have hJ : r * s ^ x ≤ R :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr₀.le hC₀) (by positivity)).trans hR
  have hlow : r * 16 ≤ R :=
    (mul_le_mul_of_nonneg_left (hs.trans ((pow_one s).symm.trans_le
      (pow_le_pow_right₀ hs₁ hx₁))) hr₀.le).trans hJ
  have hR₁ : 1 ≤ R := by linarith only [hlow, hr]
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hs₂ : 1 ≤ s ^ 2 := one_le_pow₀ hs₁
  refine ⟨hR₁, by linarith only [hlow], ?_, ?_, ?_⟩
  · have hrR : r ≤ R := by linarith only [hr, hlow]
    have hl := Real.log_le_log (show 0 < 2 + r ^ 2 by positivity)
      (show 2 + r ^ 2 ≤ (2 + R) ^ 2 by nlinarith only [hrR, hr, hR₁])
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    have hm : 5 + H + 2 * H / Real.log 2 ≥ 5 + 2 * H / Real.log 2 :=
      add_le_add_left (le_add_of_nonneg_right hH.le) _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg s))
    rw [Real.logb, add_mul, div_mul_eq_mul_div]
    exact add_le_add (le_mul_of_one_le_right (by norm_num) hs₂)
      (div_le_div_of_nonneg_right (by linarith only [hl, hlog]) h₂.le)
  · have hk : 1 + H ≤ K := by
      dsimp only [K]
      linarith only [show 0 ≤ 2 * H / Real.log 2 by positivity]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (sq_nonneg s))
    linarith only [hs₂, hlog]
  · have hlow' : r ≤ R * s ^ (-(x : ℝ)) := by
      rw [Real.rpow_neg hs₀.le, Real.rpow_natCast, ← div_eq_mul_inv]
      exact (le_div_iff₀ (by positivity)).2 hJ
    have he : 824 / β ≤ (x : ℝ) := by
      linarith only [hx, div_le_div_of_nonneg_right (by norm_num : (824 : ℝ) ≤ 3296) hβ.le]
    calc
      _ ≤ s ^ (-(x : ℝ)) := (div_le_iff₀ (zero_lt_one.trans_le hR₁)).2
        (hlow'.trans_eq (mul_comm _ _))
      _ ≤ s ^ (-(824 / β)) := Real.rpow_le_rpow_of_exponent_le hs₁ (neg_le_neg he)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

/-- Scale estimates and local cell bounds at a common cutoff. -/
def PlanarOccupationParameters (D : StationaryModel) (β : ℝ) (x : ℕ) (C C₀ a K : ℝ) : Prop :=
      ∀ {γ A δ m : ℝ}, 0 < γ → γ < 1 → 100 < γ * (A - x) →
        0 < δ → δ < a → δ < 1 / 8 → 0 < m →
      ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
        let T := (2 : ℝ) ^ n
        let r := occupationSide D A n
        let s := occupationScale D A n
        let ε := Real.log r ^ (-a)
        let J := ⌈s ^ (2 : ℕ)⌉₊
        let N := ⌈s ^ (24 : ℕ)⌉₊
        1 ≤ T ∧ 4 ≤ (r : ℝ) ∧ 1 ≤ s ∧ ε ≤ 1 ∧ ε ≤ B * s ^ (-δ) ∧
        (r : ℝ) ^ 2 / T ≤ B * s ^ (-29 : ℝ) ∧
        0 < J ∧ (J : ℝ) ≤ 2 * s ^ 2 ∧ 0 < N ∧ s ^ 24 ≤ (N : ℝ) ∧
        (∀ {E : ℝ}, E ≤ 10 * C * s → 2 * m * T * E ≤ J * (T * s ^ (-δ))) ∧
        ∃ R : ℝ, IsLeast {v : ℝ | (∃ j : ℕ, v = 2 ^ j) ∧ C₀ * r * s ^ x ≤ v} R ∧
          1 ≤ R ∧ (r : ℝ) ≤ R / 16 ∧
          5 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ K * s ^ 2 ∧
          1 + Real.log (2 + R) ≤ K * s ^ 2 ∧
          (r : ℝ) / R ≤ 10 * s ^ (-(824 / β)) ∧
          |Real.log (Real.sqrt T / R)| ≤ B * Real.log (2 + s) ∧
          (∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ 2 →
            PlanarLocalEstimates D (occupationSide_pos D A n) R s C ε p) ∧
          let L := 14 * ⌈R⌉₊
          let t := ⌈(2 * (L : ℝ)) * s ^ (62 / γ)⌉₊
          1 ≤ L ∧ 2 * L ≤ t ∧ ((L : ℝ) / t) ^ γ ≤ s ^ (-62 : ℝ) ∧
          (4 * (N : ℝ) * t) ^ 2 ≤ B * T * s ^ (-28 : ℝ)

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)

include S hS P hmix

/-- We first choose the exponent and the multiplicative constant in
Proposition 6.9. After choosing the occupation exponents and time horizon,
we use the same least dyadic cutoff for the local densities, the sampling
distances and the omitted drift. -/
theorem exists_planar_occupation_parameters :
    ∃ x : ℕ, 3296 / S.beta + 1 ≤ (x : ℝ) ∧ 1 ≤ x ∧
      ∃ C C₀ a K : ℝ, 1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < a ∧ 0 < K ∧
      (∃ M ≥ (1 : ℝ), PlanarRateOne plane.model x M C₀ a) ∧
      PlanarOccupationParameters plane.model S.beta x C C₀ a K := by
  obtain ⟨x, hx, hx₁, M, C₀, a, hM, hC₀, ha, i, hi⟩ :=
    exists_planar_rate_one_large plane S hS P hmix
  obtain ⟨H, hH, j, hj⟩ := exists_planar_local_scale_bounds plane S hS P hmix x hC₀
  obtain ⟨C, hMC, hcell⟩ := exists_planar_local_estimates_of_matrix plane S hS hH hM
  have hC := hM.trans hMC
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let K := 5 + H + 2 * H / Real.log 2
  refine ⟨x, hx, hx₁, C, C₀, a, K, hC, hC₀, ha, by dsimp only [K]; positivity, ⟨M, hM, i, hi⟩, ?_⟩
  intro γ A δ m hγ hγ₁ hA hδ hδa hδ₁ hm
  have hdiff := pos_of_mul_pos_right (show 0 < γ * (A - (x : ℝ)) by linarith only [hA]) hγ.le
  have hA₁ : 100 < A := by
    linarith only [hA, mul_le_of_le_one_left hdiff.le hγ₁.le, Nat.cast_nonneg (α := ℝ) x]
  have hA₀ : 0 < A := by linarith only [hA₁]
  obtain ⟨_, K₁, _, hK₁, hsc⟩ := exists_planar_occupation_scales plane S hS P hmix hA₀ x hC₀
  obtain ⟨K₂, hK₂, hsp⟩ := exists_occupation_spacing plane S hS P hmix hγ hγ₁ x hA hC₀
  obtain ⟨K₃, hK₃, hlog⟩ := exists_occupation_log_decay plane S hS P hmix hA₀ ha hδa
  have hgrid := eventually_occupation_grid hm (show 0 < 10 * C by positivity)
    (show δ < 1 by linarith only [hδ₁])
  let B := K₁ + K₂ + K₃
  have hB₁ : K₁ ≤ B := by dsimp only [B]; linarith
  have hB₂ : K₂ ≤ B := by dsimp only [B]; linarith
  have hB₃ : K₃ ≤ B := by dsimp only [B]; linarith
  have hk := tendsto_occupationIndex plane S hS P hmix hA₀
  have ht := tendsto_occupationScale plane S hS P hmix hA₀
  refine ⟨B, hK₁.trans_le hB₁, ?_⟩
  filter_upwards [hsc, hsp, hlog, ht.eventually hgrid, ht.eventually (eventually_ge_atTop 16),
    (tendsto_occupationSide plane S hS P hmix hA₀).eventually (eventually_ge_atTop 4),
    hk.eventually (eventually_ge_atTop i), hk.eventually (eventually_ge_atTop j)]
    with n hscn hspn hlogn hgridn hs₁₆ hr₄ hni hnj
  intro T r s ε J N
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hT₀ := zero_lt_one.trans_le hT
  have hs : 1 ≤ s := hscn.1
  have hs₀ := zero_lt_one.trans_le hs
  have hrl : 1 ≤ Real.log (r : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith only [hr₄])).2
      (by linarith only [hr₄, Real.exp_one_lt_three])
  have hε : ε ≤ 1 := by
    exact (Real.rpow_le_rpow_of_exponent_le hrl (neg_nonpos.mpr ha.le)).trans_eq (Real.rpow_zero _)
  have hε₀ : 0 ≤ ε := Real.rpow_nonneg (zero_le_one.trans hrl) _
  obtain ⟨_, R, hR, hmat, _⟩ := hi _ hni
  obtain ⟨_, hrR, hl⟩ := hj _ hnj R hR
  obtain ⟨hR₁, hrR', hcount, hlogR, hratio⟩ := drift_scale_bounds S.beta_pos hx hx₁ hC₀ hH
    hr₄ hs₁₆ hR.1.2 hl
  obtain ⟨_, hJ, hJ', hN, _, hspace⟩ := hspn R hR
  have hJ₀ : 0 < J := by exact_mod_cast (pow_pos hs₀ 2).trans_le hJ
  have hN₀ : 0 < N := by exact_mod_cast (pow_pos hs₀ 24).trans_le hN
  have hr := occupationSide_pos plane.model A n
  refine ⟨hT, hr₄, hs, hε, hlogn.trans (mul_le_mul_of_nonneg_right hB₃
    (Real.rpow_nonneg hs₀.le _)), ?_, hJ₀, hJ', hN₀, hN,
    fun hE => hgridn hT₀ hE hJ, R, hR, hR₁, hrR', hcount, hlogR, hratio, ?_,
    hcell hr R s ε hrR hs hl hε₀ hmat, ?_⟩
  · exact hscn.2.2.2.1.trans (mul_le_mul hB₁
      (Real.rpow_le_rpow_of_exponent_le hs (by linarith only [hA₁]))
      (Real.rpow_nonneg hs₀.le _) (hK₁.le.trans hB₁))
  · exact (hscn.2.2.2.2 R hR).2.trans
      (mul_le_mul_of_nonneg_right hB₁ (Real.log_nonneg (by linarith only [hs])))
  · exact ⟨hspace.1, hspace.2.1, hspace.2.2.1, hspace.2.2.2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB₂ hT₀.le)
        (Real.rpow_nonneg hs₀.le _))⟩

end
end SquareIce.FiniteCell.ShortInterval
