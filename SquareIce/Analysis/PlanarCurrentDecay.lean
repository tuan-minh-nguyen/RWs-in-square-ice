import SquareIce.Analysis.PlanarOccupationScales
import SquareIce.Analysis.PlanarNormalization

/-! # Summability of the exponential estimate for the truncated current

We compare the exponent in (qfreed) with a positive power of the
transverse energy along the dyadic sequence.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

open MeasureTheory Filter
open scoped Topology
open SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.TorusLimit SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private lemma current_exponent_lower_bound {K T s a ε δ : ℝ} (hK : 0 < K)
    (hT : 0 < T) (hs : 0 < s) (ha : 0 < a) (hε : 0 < ε)
    (h : T * s / a ^ 2 ≤ 2) :
    ε ^ 2 / (16384 * (2*K + ε)) * s ^ δ ≤
      (ε*a) ^ 2 / (16384 * (K*T*s^(1-δ) + (a*s^(-δ))*(ε*a))) := by
  have hts := (div_le_iff₀ (by positivity : 0 < a ^ 2)).mp h
  rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_one]
  calc
    _ = (ε*a) ^ 2 / (16384 * (K*(2*a^2)*s^(-δ) + (a*s^(-δ))*(ε*a))) := by
      rw [Real.rpow_neg hs.le]
      field_simp
    _ ≤ _ := by
      rw [← mul_assoc (K*T) s _, mul_assoc K T s]
      gcongr

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)

include S hS P hmix

theorem summable_occupationScale_exp_neg {A c δ : ℝ} (hA : 0 < A)
    (hc : 0 < c) (hδ : 0 < δ) :
    Summable (fun n : ℕ => Real.exp (-(c * occupationScale plane.model A n ^ δ))) := by
  have hs := tendsto_occupationScale plane S hS P hmix hA
  apply Summable.of_norm_bounded_eventually_nat
    (summable_occupationScale_rpow plane S hS P hmix hA (by norm_num : (-3:ℝ) < -2))
  filter_upwards [hs.eventually (eventually_ge_atTop 1),
    hs.eventually ((isLittleO_log_rpow_atTop hδ).bound (by positivity : 0 < c / 3))]
    with n hn hl
  have hs₀ := zero_lt_one.trans_le hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hs₀.le _)] at hl
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_def_of_pos hs₀ (-3),
    Real.exp_le_exp]
  linarith only [hl]

/-- We take the level $ε a_T$, the jump bound $a_T s^{-δ}$, and the
squared-current integral bound $K T s^{1-δ}$. -/
theorem summable_planar_qfreed {A K ε δ : ℝ} (hA : 0 < A)
    (hK : 0 < K) (hε : 0 < ε) (hδ : 0 < δ) (T₀ : ℝ) :
    Summable (fun n : ℕ =>
      let T := (2:ℝ)^n
      let s := occupationScale plane.model A n
      let a := planarSpatialScale plane.model T₀ T
      16384 * Real.exp (-((ε*a)^2 / (16384 * (K*T*s^(1-δ) + (a*s^(-δ))*(ε*a)))))) := by
  have hb := tendsto_planarSpatialScale_dyadic plane S hS P hmix T₀ hA
  have hs := tendsto_occupationScale plane S hS P hmix hA
  apply Summable.of_norm_bounded_eventually_nat
    ((summable_occupationScale_exp_neg plane S hS P hmix hA
      (by positivity : 0 < ε ^ 2 / (16384 * (2*K + ε))) hδ).mul_left 16384)
  filter_upwards [hs.eventually (eventually_gt_atTop 0),
    hb.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),
    hb.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hs' hr hr'
  let a := planarSpatialScale plane.model T₀ (2 ^ n)
  have ha : 0 < a := by
    have hnn : 0 ≤ a := Real.sqrt_nonneg _
    refine hnn.lt_of_ne (fun h => ?_)
    change 0 < (2:ℝ)^n * occupationScale plane.model A n / a ^ 2 at hr'
    simp [← h] at hr'
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (current_exponent_lower_bound hK (by positivity) hs' ha hε hr))) (by norm_num)

/-- We add the two separate integrated energy bounds before applying
the summability estimate. -/
theorem summable_planar_qfreed_energy {A G ε δ : ℝ} (hA : 0 < A)
    (hG : 0 < G) (hε : 0 < ε) (hδ : 0 < δ) (T₀ : ℝ) :
    Summable (fun n : ℕ =>
      let T := (2:ℝ)^n
      let s := occupationScale plane.model A n
      let a := planarSpatialScale plane.model T₀ T
      16384 * Real.exp (-((ε*a)^2 /
        (16384 * (4*s*(G*T*s^(-δ)) + T*s*s^(-δ) + (a*s^(-δ))*(ε*a)))))) := by
  refine (summable_planar_qfreed plane S hS P hmix hA
    (by positivity : 0 < 4 * G + 1) hε hδ T₀).congr_atTop ?_
  filter_upwards [(tendsto_occupationScale plane S hS P hmix hA).eventually
    (eventually_gt_atTop 0)] with n hs
  dsimp only
  rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_one]
  ring_nf

end
end SquareIce.FiniteCell.ShortInterval
