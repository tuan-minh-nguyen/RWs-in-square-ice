import SquareIce.Analysis.Occupation.OccupationScalar
import SquareIce.Probability.TiledCorrectorBackwardGlobalAssembly

/-! # Second moment of a divergence along the stationary walk -/

set_option autoImplicit false
set_option maxHeartbeats 850000

open scoped ENNReal
open MeasureTheory Set
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.ComponentBandBridge.O3LocalDependence
open SquareIce.RaySpinka NativeCellCovariance NativeColoringCoupling

open SquareIce.FullPlaneWalk TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

namespace Occupation

variable {U : Rect}

lemma integral_add_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun x => f x ^ 2) μ) (hj : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => (f x + g x) ^ 2) μ ∧
    (∫ x, (f x + g x) ^ 2 ∂μ) ≤ 2 * ((∫ x, f x ^ 2 ∂μ) + ∫ x, g x ^ 2 ∂μ) := by
  have h (x) : (f x + g x) ^ 2 ≤ 2 * (f x ^ 2 + g x ^ 2) := by nlinarith [sq_nonneg (f x - g x)]
  have hI := (hi.add hj).const_mul (2 : ℝ)
  refine ⟨hI.mono' ((hf.add hg).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h x),
    (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hI (ae_of_all _ h)).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hi hj]

variable (D : StationaryModel) {V : Axis → Environment × GridOffset U → ℝ} {K : ℝ}

theorem divergence_second_moment (hm : ∀ i, Measurable (V i)) (hb : ∀ i a, |V i a| ≤ K)
    {u : ℝ} (hu : 0 ≤ u) :
    let μ := tiledAugmentedQuenchedLaw D U 0
    let I := pathIntegral (qfbCurrentDivergence U V) u
    Integrable (fun q => I q ^ 2) μ ∧
      (∫ q, I q ^ 2 ∂μ) ≤ 8 * u * (∫ a, qfbCurrentSquaredNorm V a ∂jointLaw D U) := by
  have hi (i) : Integrable (fun a => V i a ^ 2) (jointLaw D U) := sq_int (hm i) (hb i)
  have hn (i a) : ‖V i a‖ ≤ K := hb i a
  have he (a) : qfbCurrentEnergy U V a ≤ 4 * K ^ 2 := by
    have h (i a) : V i a ^ 2 ≤ K ^ 2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hb i a) 2
    simp only [qfbCurrentEnergy, qfbCurrentTranslate, Fin.sum_univ_two]
    linarith [h 0 a, h 1 a, h 0 (jointTranslate U (-step 0) a), h 1 (jointTranslate U (-step 1) a)]
  have hF (a) : ‖qfbForwardBracketDensity U V a‖ ≤ 4 * K ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (qfbForwardBracketDensity_nonneg _ _ _)]
    exact (qfbForwardBracketDensity_le_energy U V a).trans (he a)
  have hB (a) : ‖qfbBackwardBracketDensity U V a‖ ≤ 4 * K ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (qfbBackwardBracketDensity_nonneg _ _ _)]
    exact (qfbBackwardBracketDensity_le_energy U V a).trans (he a)
  have hf := (integral_qfbForwardResidual_sq_annealed D U V hm hn hF 0 hu).trans_le
    (re_tiledAnnealedOccupation_qfbForwardBracket_le D U V hm hi (B := 4 * K^2)
      (fun a => by rw [Complex.norm_real]; exact hF a) 0 hu)
  have hg := (integral_qfbBackwardResidual_sq_eq_annealedOccupation D U V hm hn hB 0 hu).trans_le
    (re_tiledAnnealedOccupation_qfbBackwardBracket_le D U V hm hi (B := 4 * K^2)
      (fun a => by rw [Complex.norm_real]; exact hB a) 0 hu)
  have h := integral_add_sq_le (measurable_qfbForwardResidual V hm 0 hu)
    (measurable_qfbBackwardResidual V hm 0 hu)
    (integrable_qfbForwardResidual_sq_compProd D V hm hn 0 hu)
    (integrable_qfbBackwardResidual_sq_compProd D V hm hn 0 hu)
  simp only [qfb_residuals_add] at h
  exact ⟨h.1, h.2.trans ((mul_le_mul_of_nonneg_left (add_le_add hf hg)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))⟩

lemma integral_of_divergence {f b : Environment × GridOffset U → ℝ}
    (hm : ∀ i, Measurable (V i)) (hb : ∀ i a, |V i a| ≤ K)
    (hi : Integrable b (jointLaw D U)) (he : ∀ a, f a = b a + qfbCurrentDivergence U V a) :
    (∫ a, f a ∂jointLaw D U) = ∫ a, b a ∂jointLaw D U := by
  have hv (i) : Integrable (V i) (jointLaw D U) :=
    Integrable.of_bound (hm i).aestronglyMeasurable K (ae_of_all _ (hb i))
  have ht (i) : Integrable (fun a => V i (jointTranslate U (-step i) a)) (jointLaw D U) :=
    Integrable.of_bound ((hm i).comp (measurePreserving_jointTranslate D U _).measurable).aestronglyMeasurable
      K (ae_of_all _ fun _ => hb i _)
  have hi' (i) : Integrable (fun a => V i (jointTranslate U (-step i) a) - V i a)
      (jointLaw D U) := (ht i).sub (hv i)
  simp_rw [he, qfbCurrentDivergence, qfbCurrentTranslate]
  rw [integral_add hi (integrable_finsetSum _ fun i _ => hi' i), integral_finsetSum _ fun i _ => hi' i]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_sub (ht i) (hv i)]
  exact sub_eq_zero.mpr ((measurePreserving_jointTranslate D U _).integral_comp'
    (f := jointTranslateEquiv D U _) (V i))


end Occupation
end
end SquareIce.FiniteCell.ShortInterval
