import SquareIce.SixVertex.Bethe.TailExponential
import SquareIce.SixVertex.Bethe.CDFComparison
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false
set_option warningAsError true

/-!
# Continuum counting function and distribution function

We construct the finite measure of the continuum Bethe density and prove
the normalized integral equation in real form. We differentiate its
counting function and identify its clipped value with the centered
distribution function, both on finite symmetric intervals and on the full
real line. The density and normalization are arXiv:2012.11675v2, (15)--(16).
We prove all symmetry and differentiation properties used here.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SquareIce.SixVertexBethe
noncomputable section

def iceBetheMeasure (s : Set ℝ) : Measure ℝ :=
  volume.withDensity (s.indicator (iceBetheDensity s))

instance instIsFiniteMeasureIceBetheMeasure (s : Set ℝ) : IsFiniteMeasure (iceBetheMeasure s) := by
  apply isFiniteMeasure_withDensity
  apply ne_top_of_le_ne_top (setLIntegral_iceBetheDensity_ne_top s univ)
  have h : (∫⁻ x, s.indicator (iceBetheDensity s) x) ≤ ∫⁻ x, iceBetheDensity s x := by
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]; exact bot_le
  simpa only [Measure.restrict_univ] using h

theorem iceBetheMeasure_mass {s : Set ℝ} (hs : MeasurableSet s) :
    (iceBetheMeasure s).real univ = iceBetheMass s := by
  rw [measureReal_def, iceBetheMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_indicator hs, iceBetheMass]

private theorem Icc_neg_mem (q y : ℝ) : (-y ∈ Icc (-q) q) ↔ y ∈ Icc (-q) q := by
  simp only [mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

private theorem term_neg_Icc (q : ℝ) (k : ℕ) (x : ℝ) :
    iceBetheTerm (Icc (-q) q) k (-x) = iceBetheTerm (Icc (-q) q) k x := by
  induction k generalizing x with
  | zero => exact iceBetheDrive_neg x
  | succ k hk =>
    simp only [iceBetheTerm, iceBetheOperator]
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
    calc
      _ = ∫⁻ y, (Icc (-q) q).indicator
          (fun y => iceBetheTerm (Icc (-q) q) k y * iceBetheDrive (-x - y)) (-y) :=
        (lintegral_neg_eq_self _).symm
      _ = _ := by
        apply lintegral_congr
        intro y
        have he := Icc_neg_mem q y
        by_cases hy : y ∈ Icc (-q) q
        · rw [indicator_of_mem (he.mpr hy), indicator_of_mem hy, hk]
          congr 1
          rw [show -x - -y = -(x - y) by ring, iceBetheDrive_neg]
        · rw [indicator_of_notMem (fun h => hy (he.mp h)), indicator_of_notMem hy]

theorem iceBetheDensity_neg_Icc (q x : ℝ) :
    iceBetheDensity (Icc (-q) q) (-x) = iceBetheDensity (Icc (-q) q) x := by
  unfold iceBetheDensity
  exact tsum_congr fun k => term_neg_Icc q k x

theorem iceBetheDensity_neg_univ (x : ℝ) :
    iceBetheDensity univ (-x) = iceBetheDensity univ x := by
  unfold iceBetheDensity
  apply tsum_congr
  intro k
  induction k generalizing x with
  | zero => exact iceBetheDrive_neg x
  | succ k hk =>
    simp only [iceBetheTerm, iceBetheOperator, Measure.restrict_univ]
    calc
      _ = ∫⁻ y, iceBetheTerm univ k (-y) * iceBetheDrive (-x - -y) :=
        (lintegral_neg_eq_self _).symm
      _ = _ := by
        apply lintegral_congr
        intro y
        rw [hk, show -x - -y = -(x - y) by ring, iceBetheDrive_neg]

theorem integral_iceBetheMeasure {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ y, f y ∂iceBetheMeasure s) = ∫ y in s, (iceBetheDensity s y).toReal * f y := by
  rw [iceBetheMeasure, integral_withDensity_eq_integral_toReal_smul
    ((measurable_iceBetheDensity s).indicator hs)
    (ae_of_all _ fun y => by
      by_cases hy : y ∈ s
      · rw [indicator_of_mem hy]; exact (iceBetheDensity_ne_top s y).lt_top
      · rw [indicator_of_notMem hy]; exact ENNReal.zero_lt_top)]
  rw [← integral_indicator hs]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by by_cases hy : y ∈ s <;> simp [hy, smul_eq_mul]

theorem iceBetheDensity_eq_integral {s : Set ℝ} (hs : MeasurableSet s) (x : ℝ) :
    (iceBetheDensity s x).toReal = iceBetheWeight x +
      ∫ y, iceBetheWeight (x - y) ∂iceBetheMeasure s := by
  have hop : iceBetheOperator s (iceBetheDensity s) x ≠ ∞ :=
    ne_top_of_le_ne_top (iceBetheDensity_ne_top s x) (by
      rw [iceBetheDensity_eq]
      exact le_add_of_nonneg_left (bot_le : 0 ≤ iceBetheDrive x))
  have h := congrArg ENNReal.toReal (iceBetheDensity_eq s x)
  rw [iceBetheDrive, ENNReal.toReal_add ENNReal.ofReal_ne_top hop,
    ENNReal.toReal_ofReal (iceBetheWeight_pos x).le] at h
  rw [h]
  apply congrArg (fun z : ℝ => iceBetheWeight x + z)
  rw [integral_iceBetheMeasure hs]
  have hconv := integral_toReal (f := fun y => iceBetheDensity s y * iceBetheDrive (x - y))
    ((measurable_iceBetheDensity s).mul (measurable_iceBetheDrive.comp
      (measurable_const.sub measurable_id))).aemeasurable
    (μ := volume.restrict s)
    (ae_of_all _ fun y => (ENNReal.mul_ne_top (iceBetheDensity_ne_top s y)
      ENNReal.ofReal_ne_top).lt_top)
  simp only [ENNReal.toReal_mul, iceBetheDrive,
    ENNReal.toReal_ofReal (iceBetheWeight_pos _).le] at hconv
  exact hconv.symm

theorem iceBetheMeasure_real {s A : Set ℝ} (hs : MeasurableSet s) (hA : MeasurableSet A) :
    (iceBetheMeasure s).real A = ∫ y in s ∩ A, (iceBetheDensity s y).toReal := by
  rw [measureReal_def, iceBetheMeasure, withDensity_apply _ hA,
    lintegral_indicator hs, Measure.restrict_restrict hs]
  exact (integral_iceBetheDensity_toReal s (s ∩ A)).symm

def iceBetheContinuumCounting (s : Set ℝ) (t : ℝ) : ℝ :=
  iceBethePhase t + ∫ y, iceBethePhase (t - y) ∂iceBetheMeasure s

theorem hasDerivAt_iceBetheContinuumCounting {s : Set ℝ} (hs : MeasurableSet s) (t : ℝ) :
    HasDerivAt (iceBetheContinuumCounting s) (iceBetheDensity s t).toReal t := by
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := iceBetheMeasure s) (x₀ := t) (s := univ)
    (F := fun x y : ℝ => iceBethePhase (x - y))
    (F' := fun x y : ℝ => iceBetheWeight (x - y)) (bound := fun _ => (1 : ℝ))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun x =>
      (continuous_iceBethePhase.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (integrable_iceBethePhase_sub _ t)
    (continuous_iceBetheWeight.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun y x _ => by
      rw [Real.norm_eq_abs, abs_of_pos (iceBetheWeight_pos _)]
      exact iceBetheWeight_le_one _)
    (integrable_const 1)
    (ae_of_all _ fun y x _ => by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hasDerivAt_iceBethePhase (x - y)).comp x ((hasDerivAt_id x).sub_const y))
  convert! (hasDerivAt_iceBethePhase t).add hparam.2 using 1
  exact iceBetheDensity_eq_integral hs t

theorem strictMono_iceBetheContinuumCounting {s : Set ℝ} (hs : MeasurableSet s) :
    StrictMono (iceBetheContinuumCounting s) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_iceBetheContinuumCounting hs x).deriv]
  exact ENNReal.toReal_pos
    (ne_of_gt ((ENNReal.ofReal_pos.mpr (iceBetheWeight_pos x)).trans_le
      (iceBetheDrive_le_density s x)))
    (iceBetheDensity_ne_top s x)

private theorem integral_measure_neg {s : Set ℝ} (hs : MeasurableSet s)
    (hseven : ∀ y : ℝ, (-y ∈ s) ↔ y ∈ s)
    (hre : ∀ y, iceBetheDensity s (-y) = iceBetheDensity s y) (f : ℝ → ℝ) :
    (∫ y, f (-y) ∂iceBetheMeasure s) = ∫ y, f y ∂iceBetheMeasure s := by
  rw [integral_iceBetheMeasure hs, integral_iceBetheMeasure hs]
  calc
    _ = ∫ y, (s.indicator (fun y => (iceBetheDensity s y).toReal * f y)) (-y) := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        dsimp only
        by_cases hy : y ∈ s
        · rw [indicator_of_mem hy, indicator_of_mem ((hseven y).mpr hy), hre y]
        · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy ((hseven y).mp h))]
    _ = ∫ y, s.indicator (fun y => (iceBetheDensity s y).toReal * f y) y :=
      integral_neg_eq_self _ volume
    _ = _ := integral_indicator hs

private theorem continuumCounting_neg {s : Set ℝ} (hs : MeasurableSet s)
    (hseven : ∀ y : ℝ, (-y ∈ s) ↔ y ∈ s)
    (hre : ∀ y, iceBetheDensity s (-y) = iceBetheDensity s y) (t : ℝ) :
    iceBetheContinuumCounting s (-t) = -iceBetheContinuumCounting s t := by
  have hi : (∫ y, iceBethePhase (-t - y) ∂iceBetheMeasure s) =
      -(∫ y, iceBethePhase (t - y) ∂iceBetheMeasure s) := by
    calc
      _ = ∫ y, iceBethePhase (-t - -y) ∂iceBetheMeasure s :=
        (integral_measure_neg hs hseven hre _).symm
      _ = _ := by
        rw [← integral_neg]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          dsimp only
          rw [← iceBethePhase_neg]
          congr 1
          ring
  unfold iceBetheContinuumCounting
  rw [iceBethePhase_neg, hi]
  ring

private theorem continuumCounting_Icc_endpoint {q : ℝ} (hq : 0 ≤ q) :
    iceBetheContinuumCounting (Icc (-q) q) q = iceBetheMass (Icc (-q) q) / 2 := by
  let s := Icc (-q) q
  have hneg := continuumCounting_neg measurableSet_Icc (Icc_neg_mem q)
    (iceBetheDensity_neg_Icc q) q
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -q) (b := q)
    (fun x _ => hasDerivAt_iceBetheContinuumCounting (s := s) measurableSet_Icc x)
    (integrable_iceBetheDensity_toReal s).intervalIntegrable
  have hm : (∫ x in -q..q, (iceBetheDensity s x).toReal) = iceBetheMass s := by
    rw [intervalIntegral.integral_of_le (by linarith : -q ≤ q),
      ← integral_Icc_eq_integral_Ioc, integral_iceBetheDensity_toReal]
    rfl
  rw [hm] at hi
  change iceBetheContinuumCounting s (-q) = -iceBetheContinuumCounting s q at hneg
  change iceBetheContinuumCounting s q = iceBetheMass s / 2
  linarith

theorem iceBetheContinuumCounting_Icc_cdf {q : ℝ} (hq : 0 ≤ q) (t : ℝ) :
    (iceBetheMeasure (Icc (-q) q)).real (Iic t) - iceBetheMass (Icc (-q) q) / 2 =
      max (-iceBetheMass (Icc (-q) q) / 2)
        (min (iceBetheMass (Icc (-q) q) / 2)
          (iceBetheContinuumCounting (Icc (-q) q) t)) := by
  let s := Icc (-q) q
  let m := iceBetheMass s
  let F := iceBetheContinuumCounting s
  have hmon : Monotone F := (strictMono_iceBetheContinuumCounting measurableSet_Icc).monotone
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hright : F q = m / 2 := continuumCounting_Icc_endpoint hq
  have hleft : F (-q) = -m / 2 := by
    have h := continuumCounting_neg measurableSet_Icc (Icc_neg_mem q)
      (iceBetheDensity_neg_Icc q) q
    change F (-q) = -F q at h
    rw [h, hright]
    ring
  change (iceBetheMeasure s).real (Iic t) - m / 2 = max (-m / 2) (min (m / 2) (F t))
  rcases le_or_gt t (-q) with ht | ht
  · have hnull : volume (s ∩ Iic t) = 0 := by
      apply measure_mono_null (t := {(-q : ℝ)}) _ (measure_singleton _)
      intro y hy
      apply mem_singleton_iff.mpr
      exact le_antisymm (hy.2.trans ht) hy.1.1
    have hzero : (iceBetheMeasure s).real (Iic t) = 0 := by
      rw [iceBetheMeasure_real measurableSet_Icc measurableSet_Iic,
        Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
    have hFt : F t ≤ -m / 2 := (hmon ht).trans_eq hleft
    rw [hzero, max_eq_left ((min_le_right _ _).trans hFt)]
    ring
  · rcases le_or_gt q t with htq | htq
    · have hset : s ∩ Iic t = s := inter_eq_left.mpr (fun y hy => hy.2.trans htq)
      have hmass : (iceBetheMeasure s).real (Iic t) = m := by
        rw [iceBetheMeasure_real measurableSet_Icc measurableSet_Iic, hset,
          integral_iceBetheDensity_toReal]
        rfl
      have hFt : m / 2 ≤ F t := hright.symm.trans_le (hmon htq)
      rw [hmass, min_eq_left hFt, max_eq_right (by linarith : -m / 2 ≤ m / 2)]
      ring
    · have hset : s ∩ Iic t = Icc (-q) t := by
        ext y
        simp only [s, mem_inter_iff, mem_Icc, mem_Iic]
        constructor
        · exact fun h => ⟨h.1.1,h.2⟩
        · exact fun h => ⟨⟨h.1,h.2.trans htq.le⟩,h.2⟩
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -q) (b := t)
        (fun x _ => hasDerivAt_iceBetheContinuumCounting (s := s) measurableSet_Icc x)
        (integrable_iceBetheDensity_toReal s).intervalIntegrable
      change (∫ x in -q..t, (iceBetheDensity s x).toReal) = F t - F (-q) at hi
      have hcdf : (iceBetheMeasure s).real (Iic t) = F t + m / 2 := by
        rw [iceBetheMeasure_real measurableSet_Icc measurableSet_Iic, hset,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le, hi, hleft]
        ring
      have hFtlow : -m / 2 ≤ F t := hleft.symm.trans_le (hmon ht.le)
      have hFthi : F t ≤ m / 2 := (hmon htq.le).trans_eq hright
      rw [hcdf, min_eq_right hFthi, max_eq_right hFtlow]
      ring

theorem iceBetheContinuumCounting_univ_cdf (t : ℝ) :
    (iceBetheMeasure univ).real (Iic t) - 1 / 4 =
      max (-(1 / 4)) (min (1 / 4) (iceBetheContinuumCounting univ t)) := by
  let r : ℝ → ℝ := fun x => (iceBetheDensity univ x).toReal
  let F := iceBetheContinuumCounting univ
  have hr : Integrable r := integrable_iceBetheDensity_toReal univ
  have htotal : (∫ x, r x) = 1 / 2 := by
    rw [show r = (fun x => (iceBetheDensity univ x).toReal) from rfl,
      ← setIntegral_univ, integral_iceBetheDensity_toReal]
    simpa only [Measure.restrict_univ, iceBetheMass] using iceBetheMass_univ
  have hsym : (∫ x in Iic (0 : ℝ), r x) = ∫ x in Ioi (0 : ℝ), r x := by
    have h := integral_comp_neg_Iic (f := r) 0
    simpa only [r, iceBetheDensity_neg_univ, neg_zero] using h
  have hhalf : (∫ x in Iic (0 : ℝ), r x) = 1 / 4 := by
    have h := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hr
    rw [compl_Iic, htotal, ← hsym] at h
    linarith
  have hzero : F 0 = 0 := by
    have h := continuumCounting_neg MeasurableSet.univ
      (fun _ => by simp) iceBetheDensity_neg_univ 0
    simp only [neg_zero] at h
    change F 0 = -F 0 at h
    linarith
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun x _ => hasDerivAt_iceBetheContinuumCounting (s := univ) MeasurableSet.univ x)
    hr.intervalIntegrable
  change (∫ x in 0..t, r x) = F t - F 0 at hi
  have hdiff := intervalIntegral.integral_Iic_sub_Iic (a := (0 : ℝ)) (b := t)
    hr.integrableOn hr.integrableOn
  have hcdf : (iceBetheMeasure univ).real (Iic t) - 1 / 4 = F t := by
    rw [iceBetheMeasure_real MeasurableSet.univ measurableSet_Iic, univ_inter]
    change (∫ x in Iic t, r x) - 1 / 4 = F t
    rw [← hhalf, hdiff, hi, hzero, sub_zero]
  have hlow : -(1 / 4) ≤ F t := by
    have h := measureReal_nonneg (μ := iceBetheMeasure univ) (s := Iic t)
    linarith [hcdf]
  have hhigh : F t ≤ 1 / 4 := by
    have h := measureReal_mono (μ := iceBetheMeasure univ) (subset_univ (Iic t))
    rw [iceBetheMeasure_mass MeasurableSet.univ, iceBetheMass_univ] at h
    linarith [hcdf]
  rw [hcdf, min_eq_right hhigh, max_eq_right hlow]

end
end SquareIce.SixVertexBethe
