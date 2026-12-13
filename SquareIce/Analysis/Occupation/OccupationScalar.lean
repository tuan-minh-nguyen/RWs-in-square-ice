import SquareIce.Analysis.Occupation.OccupationAverage
import SquareIce.Probability.TiledCorrectorForwardResidualAnnealed

/-! # Scalar occupation estimates for the stationary walk -/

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

abbrev pathIntegral (f : Environment × GridOffset U → ℝ) (u : ℝ)
    (q : (Environment × GridOffset U) × QuenchedSpace) :=
  qfbCurrentOccupation U f q.1 0 u q.2

lemma pathIntegral_add (f g : Environment × GridOffset U → ℝ) (u : ℝ) (q) :
    pathIntegral (fun a => f a + g a) u q = pathIntegral f u q + pathIntegral g u q :=
  integral_add (integrableOn_qfbCurrentOccupand U f q.1 0 q.2)
    (integrableOn_qfbCurrentOccupand U g q.1 0 q.2)

lemma pathIntegral_const (v : ℝ) {u : ℝ} (hu : 0 ≤ u) (q) :
    pathIntegral (U := U) (fun _ => v) u q = u * v := by
  simp only [pathIntegral, qfbCurrentOccupation, setIntegral_const, Real.volume_real_Ioc, sub_zero,
    max_eq_left hu, smul_eq_mul]

lemma pathIntegral_mono {f : Environment × GridOffset U → ℝ} (hf : ∀ a, 0 ≤ f a) (q) :
    Monotone (fun u => pathIntegral f u q) := by
  intro u v huv
  exact setIntegral_mono_set (integrableOn_qfbCurrentOccupand U f q.1 0 q.2)
    (ae_of_all _ fun _ => hf _) (Filter.Eventually.of_forall fun _ h => ⟨h.1, h.2.trans huv⟩)

lemma pathIntegral_sq_le (f : Environment × GridOffset U → ℝ) {u : ℝ} (hu : 0 ≤ u) (q) :
    pathIntegral f u q ^ 2 ≤ u * pathIntegral (fun a => f a ^ 2) u q := by
  obtain rfl | hu' := hu.eq_or_lt
  · simp [pathIntegral, qfbCurrentOccupation]
  let I := pathIntegral f u q
  have h : 0 ≤ pathIntegral (fun a => u ^ 2 * (f a ^ 2) + -(2 * u * I) * f a + I ^ 2) u q := by
    apply integral_nonneg
    intro t
    have hh (x : ℝ) : 0 ≤ u ^ 2 * (x ^ 2) + -(2 * u * I) * x + I ^ 2 := by
      nlinarith [sq_nonneg (u*x-I)]
    exact hh _
  rw [pathIntegral_add, pathIntegral_add, pathIntegral_const _ hu] at h
  have hmul (c : ℝ) (g : Environment × GridOffset U → ℝ) :
      pathIntegral (fun a => c * g a) u q = c * pathIntegral g u q :=
    integral_const_mul _ _
  rw [hmul, hmul] at h
  apply le_of_mul_le_mul_left _ hu'
  unfold I at h
  linarith

variable (D : StationaryModel) {f : Environment × GridOffset U → ℝ} {K u : ℝ}

lemma pathIntegral_integrable (hm : Measurable f) (hb : ∀ a, |f a| ≤ K) (hu : 0 ≤ u) :
    Integrable (pathIntegral f u) (tiledAugmentedQuenchedLaw D U 0) :=
  Integrable.of_bound (measurable_qfbCurrentOccupation f hm 0 hu).aestronglyMeasurable
    (K * max u 0) (ae_of_all _ fun q => norm_qfbCurrentOccupation_le f q.1 0 u q.2 hb)

lemma integral_pathIntegral (hm : Measurable f) (hb : ∀ a, |f a| ≤ K) (hu : 0 ≤ u) :
    (∫ q, pathIntegral f u q ∂tiledAugmentedQuenchedLaw D U 0) = u * ∫ a, f a ∂jointLaw D U := by
  have h := integral_qfbForwardBracketOccupation_annealed D U f hm hb 0 hu
  rw [tiledAnnealedOccupation_eq D U (fun a => (f a : ℂ)) (Complex.measurable_ofReal.comp hm)
    (fun a => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb a) 0 u] at h
  simpa [pathIntegral, RCLike.real_smul_eq_coe_mul, integral_complex_ofReal, Complex.mul_re] using h

lemma scalar_second_moment (hm : Measurable f) (hb : ∀ a, |f a| ≤ K) (hu : 0 ≤ u) :
    Integrable (fun q => pathIntegral f u q ^ 2) (tiledAugmentedQuenchedLaw D U 0) ∧
    (∫ q, pathIntegral f u q ^ 2 ∂tiledAugmentedQuenchedLaw D U 0) ≤
      u ^ 2 * (∫ a, f a ^ 2 ∂jointLaw D U) := by
  have hi : Integrable (fun q => pathIntegral f u q ^ 2) (tiledAugmentedQuenchedLaw D U 0) :=
    sq_int (measurable_qfbCurrentOccupation f hm 0 hu)
      (fun q => norm_qfbCurrentOccupation_le f q.1 0 u q.2 hb)
  have hK (a) : |f a ^ 2| ≤ K ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb a) 2
  refine ⟨hi, (integral_mono hi ((pathIntegral_integrable D (hm.pow_const 2) hK hu).const_mul u)
    (pathIntegral_sq_le f hu)).trans_eq ?_⟩
  rw [integral_const_mul, integral_pathIntegral D (hm.pow_const 2) hK hu, sq, mul_assoc]

lemma scalar_abs_moment (hm : Measurable f) (hb : ∀ a, |f a| ≤ K) (hu : 0 ≤ u) :
    let m := ∫ a, f a ∂jointLaw D U
    Integrable (fun q => |pathIntegral f u q - u * m|) (tiledAugmentedQuenchedLaw D U 0) ∧
    (∫ q, |pathIntegral f u q - u * m| ∂tiledAugmentedQuenchedLaw D U 0) ≤
      2 * u * (∫ a, |f a| ∂jointLaw D U) := by
  intro m
  have hK (a) : |(|f a|)| ≤ K := by simpa using hb a
  have hi := pathIntegral_integrable D hm.abs hK hu
  have ha := ((pathIntegral_integrable D hm hb hu).sub (integrable_const (u*m))).abs
  refine ⟨ha, (integral_mono ha (hi.add (integrable_const |u*m|)) fun q =>
    (abs_sub _ _).trans (add_le_add_left (abs_integral_le_integral_abs) _)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const _), integral_pathIntegral D hm.abs hK hu, integral_const,
    probReal_univ, one_smul, abs_mul, abs_of_nonneg hu]
  have h : |m| ≤ ∫ a, |f a| ∂jointLaw D U := abs_integral_le_integral_abs
  linarith [mul_le_mul_of_nonneg_left h hu]


end Occupation
end
end SquareIce.FiniteCell.ShortInterval
