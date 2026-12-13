import SquareIce.SixVertex.Bethe.Condensation
import SquareIce.SixVertex.Bethe.LogWeight
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
set_option warningAsError true

/-!
# Uniform logarithmic approximation of the finite Bethe roots

We compare the normalized sum of the literal logarithmic factor with the
constructed continuum integral, uniformly over all sectors up to half
filling. We give an explicit error and prove that it tends to zero.
We construct the roots and continuum measures in the final existence and
limit theorems. We also account for the possible zero root in odd sectors.

The logarithmic expression is arXiv:2012.11675v2, (14), (22), Appendix A.1.
This module proves approximation of that expression. The transfer-matrix
eigenvector and dominant-eigenvalue identification remain separate steps.
-/

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SquareIce.SixVertexBethe
noncomputable section

private theorem capped_tail {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (∫ z in Ioi a, if -z < y ∧ y ≤ z then iceBetheLogDerivative z else 0) =
      iceBetheCappedLogWeight a y := by
  calc
    _ = ∫ z in Ioi (max a |y|), iceBetheLogDerivative z := by
      rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards [volume.ae_ne y] with z hzy
      have he : (a < z ∧ -z < y ∧ y ≤ z) ↔ max a |y| < z := by
        rw [max_lt_iff,abs_lt]
        constructor
        · intro h
          exact ⟨h.1,h.2.1,lt_of_le_of_ne h.2.2 (Ne.symm hzy)⟩
        · exact fun h => ⟨h.1,h.2.1,h.2.2.le⟩
      change (if a < z then (if -z < y ∧ y ≤ z then iceBetheLogDerivative z else 0) else 0) =
        (if max a |y| < z then iceBetheLogDerivative z else 0)
      rw [← ite_and]
      simp only [he]
    _ = _ := integral_iceBetheLogDerivative (lt_of_lt_of_le ha (le_max_left _ _))

private theorem log_incidence_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 < a) :
    Integrable (Function.uncurry (fun z y : ℝ =>
      if -z < y ∧ y ≤ z then iceBetheLogDerivative z else 0))
      ((volume.restrict (Ioi a)).prod μ) := by
  convert! ((integrableOn_iceBetheLogDerivative ha).comp_fst μ).indicator
    ((measurableSet_lt measurable_fst.neg measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)) using 1
  ext p
  simp [Set.indicator_apply,Function.uncurry]

theorem integrable_iceBetheCappedLogWeight (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 < a) : Integrable (iceBetheCappedLogWeight a) μ := by
  convert! (log_incidence_integrable μ ha).integral_prod_right using 1
  funext y
  exact (capped_tail ha y).symm

private theorem integral_log_incidence (μ : Measure ℝ) (z : ℝ) :
    (∫ y, (if -z < y ∧ y ≤ z then iceBetheLogDerivative z else 0) ∂μ) =
      iceBetheLogDerivative z * μ.real (Ioc (-z) z) := by
  have heq : (fun y : ℝ => if -z < y ∧ y ≤ z then iceBetheLogDerivative z else 0) =
      (Ioc (-z) z).indicator (fun _ => iceBetheLogDerivative z) := by
    ext y
    simp only [Set.indicator_apply,mem_Ioc]
  rw [heq,integral_indicator measurableSet_Ioc,integral_const]
  simp [smul_eq_mul,mul_comm]

private theorem integrable_logDerivative_interval (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z => iceBetheLogDerivative z * μ.real (Ioc (-z) z)) (Ioi a) := by
  change Integrable (fun z => iceBetheLogDerivative z * μ.real (Ioc (-z) z))
    (volume.restrict (Ioi a))
  convert! (log_incidence_integrable μ ha).integral_prod_left using 1
  funext z
  simpa only [Function.uncurry] using (integral_log_incidence μ z).symm

private theorem capped_integral_interval (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 < a) :
    (∫ y, iceBetheCappedLogWeight a y ∂μ) =
      ∫ z in Ioi a, iceBetheLogDerivative z * μ.real (Ioc (-z) z) := by
  calc
    _ = ∫ y, (∫ z in Ioi a,
        if -z < y ∧ y ≤ z then iceBetheLogDerivative z else 0) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => (capped_tail ha y).symm
    _ = ∫ z in Ioi a, ∫ y,
        (if -z < y ∧ y ≤ z then iceBetheLogDerivative z else 0) ∂μ :=
      (integral_integral_swap (log_incidence_integrable μ ha)).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => integral_log_incidence μ z

private theorem real_Ioc (μ : Measure ℝ) [IsFiniteMeasure μ] {z : ℝ} (hz : 0 ≤ z) :
    μ.real (Ioc (-z) z) = μ.real (Iic z) - μ.real (Iic (-z)) := by
  have hs : Ioc (-z) z = Iic z \ Iic (-z) := by
    ext y
    simp only [mem_Ioc,Set.mem_sdiff,mem_Iic,not_le]
    tauto
  rw [hs,measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic]

theorem iceBetheCappedLogWeight_cdf_bound (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {D a : ℝ} (ha : 0 < a)
    (hD : ∀ z, |μ.real (Iic z) - ν.real (Iic z)| ≤ D) :
    |(∫ y, iceBetheCappedLogWeight a y ∂μ) -
      (∫ y, iceBetheCappedLogWeight a y ∂ν)| ≤ 2 * D * iceBetheLogWeight a := by
  have hiμ := integrable_logDerivative_interval μ ha
  have hiν := integrable_logDerivative_interval ν ha
  have hi : IntegrableOn (fun z => iceBetheLogDerivative z *
      (μ.real (Ioc (-z) z) - ν.real (Ioc (-z) z))) (Ioi a) := by
    convert! hiμ.sub hiν using 1
    ext z; exact mul_sub _ _ _
  have heq : (∫ y, iceBetheCappedLogWeight a y ∂μ) -
      (∫ y, iceBetheCappedLogWeight a y ∂ν) =
      ∫ z in Ioi a, iceBetheLogDerivative z * (μ.real (Ioc (-z) z) - ν.real (Ioc (-z) z)) := by
    rw [capped_integral_interval μ ha,capped_integral_interval ν ha]
    rw [show (fun z => iceBetheLogDerivative z * (μ.real (Ioc (-z) z) - ν.real (Ioc (-z) z))) =
      (fun z => iceBetheLogDerivative z * μ.real (Ioc (-z) z) -
        iceBetheLogDerivative z * ν.real (Ioc (-z) z)) by ext; ring]
    exact (integral_sub hiμ hiν).symm
  rw [heq]
  calc
    _ ≤ ∫ z in Ioi a, |iceBetheLogDerivative z *
        (μ.real (Ioc (-z) z) - ν.real (Ioc (-z) z))| := abs_integral_le_integral_abs
    _ ≤ ∫ z in Ioi a, iceBetheLogDerivative z * (2 * D) := by
      apply integral_mono_ae hi.abs ((integrableOn_iceBetheLogDerivative ha).mul_const (2 * D))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      change |iceBetheLogDerivative z * (μ.real (Ioc (-z) z) - ν.real (Ioc (-z) z))| ≤ _
      rw [abs_mul,abs_of_pos (iceBetheLogDerivative_pos (ha.trans hz))]
      apply mul_le_mul_of_nonneg_left _ (iceBetheLogDerivative_pos (ha.trans hz)).le
      rw [real_Ioc μ (ha.trans hz).le,real_Ioc ν (ha.trans hz).le]
      calc
        _ = |(μ.real (Iic z) - ν.real (Iic z)) + -(μ.real (Iic (-z)) - ν.real (Iic (-z)))| :=
          by congr 1; ring
        _ ≤ |μ.real (Iic z) - ν.real (Iic z)| +
          |-(μ.real (Iic (-z)) - ν.real (Iic (-z)))| := abs_add_le _ _
        _ ≤ 2 * D := by rw [abs_neg]; linarith [hD z,hD (-z)]
    _ = _ := by rw [integral_mul_const,integral_iceBetheLogDerivative ha]; ring

theorem iceBetheMeasure_le_volume (s : Set ℝ) :
    iceBetheMeasure s ≤ ENNReal.ofReal (3 / 2) • volume := by
  rw [iceBetheMeasure,← withDensity_const]
  apply withDensity_mono
  exact ae_of_all _ fun y => by
    by_cases hy : y ∈ s
    · rw [indicator_of_mem hy]; exact iceBetheDensity_le s y
    · rw [indicator_of_notMem hy]; exact bot_le

theorem integrable_iceBetheLogWeight_measure (s : Set ℝ) :
    Integrable iceBetheLogWeight (iceBetheMeasure s) :=
  (integrable_iceBethe_logWeight.smul_measure ENNReal.ofReal_ne_top).mono_measure
    (iceBetheMeasure_le_volume s)

theorem iceBetheLogWeight_cap_error (s : Set ℝ) {a : ℝ} (ha : 0 < a) :
    let Δ := (∫ y, iceBetheLogWeight y ∂iceBetheMeasure s) -
      ∫ y, iceBetheCappedLogWeight a y ∂iceBetheMeasure s
    0 ≤ Δ ∧ Δ ≤ (3 / 2) * ∫ y in Ioo (-a) a, iceBetheLogWeight y := by
  have hL := integrable_iceBetheLogWeight_measure s
  have hB := integrable_iceBetheCappedLogWeight (iceBetheMeasure s) ha
  have hne : ∀ᵐ y ∂iceBetheMeasure s, y ≠ 0 :=
    (withDensity_absolutelyContinuous volume _).ae_le (volume.ae_ne 0)
  have hBL : (∫ y, iceBetheCappedLogWeight a y ∂iceBetheMeasure s) ≤
      ∫ y, iceBetheLogWeight y ∂iceBetheMeasure s := by
    apply integral_mono_ae hB hL
    exact hne.mono fun y hy => iceBetheCappedLogWeight_le ha hy
  change 0 ≤ _ ∧ _ ≤ _
  refine ⟨sub_nonneg.mpr hBL, ?_⟩
  let f := (Ioo (-a) a).indicator iceBetheLogWeight
  have hf : Integrable f := integrable_iceBethe_logWeight.indicator measurableSet_Ioo
  have hfc := hf.smul_measure (c := ENNReal.ofReal (3 / 2)) ENNReal.ofReal_ne_top
  have hfν : Integrable f (iceBetheMeasure s) := hfc.mono_measure (iceBetheMeasure_le_volume s)
  rw [← integral_sub hL hB]
  calc
    _ ≤ ∫ y, f y ∂iceBetheMeasure s := by
      apply integral_mono (hL.sub hB) hfν
      intro y
      change iceBetheLogWeight y - iceBetheCappedLogWeight a y ≤ f y
      by_cases hy : y ∈ Ioo (-a) a
      · dsimp only [f]
        rw [indicator_of_mem hy]
        exact sub_le_self _ (iceBetheCappedLogWeight_nonneg a y)
      · dsimp only [f]
        rw [indicator_of_notMem hy]
        have haabs : a ≤ |y| := le_of_not_gt fun h => hy (abs_lt.mp h)
        rw [iceBetheCappedLogWeight_eq haabs,sub_self]
    _ ≤ ∫ y, f y ∂(ENNReal.ofReal (3 / 2) • volume) := by
      apply integral_mono_measure (iceBetheMeasure_le_volume s) _ hfc
      exact ae_of_all _ fun y => by
        by_cases hy : y ∈ Ioo (-a) a
        · dsimp only [f]
          rw [indicator_of_mem hy]; exact iceBetheLogWeight_nonneg y
        · dsimp only [f]
          rw [indicator_of_notMem hy]
          simp
    _ = _ := by
      rw [integral_smul_measure,ENNReal.toReal_ofReal (by norm_num)]
      dsimp only [f]
      rw [integral_indicator measurableSet_Ioo]
      rfl

theorem iceBetheRoots_log_cap_error {N n : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) :
    let a := 1 / (2 * ((N : ℝ) + n))
    let Δ := (∫ y, iceBetheCappedLogWeight a y ∂iceBetheEmpiricalMeasure N x) -
      ∫ y, iceBetheLogWeight y ∂iceBetheEmpiricalMeasure N x
    0 ≤ Δ ∧ Δ ≤ iceBetheLogWeight a / (N : ℝ) := by
  classical
  let a : ℝ := 1 / (2 * ((N : ℝ) + n))
  have ha : 0 < a := by dsimp [a]; positivity
  let S : Finset (Fin n) := Finset.univ.filter (fun i => x i = 0)
  have hcard : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact (iceBetheRoots_strictMono hN hx).injective
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have hsum : (∑ i, iceBetheCappedLogWeight a (x i)) - (∑ i, iceBetheLogWeight (x i)) =
      (S.card : ℝ) * iceBetheLogWeight a := by
    have hcount : (∑ i : Fin n, if x i = 0 then (1 : ℝ) else 0) = (S.card : ℝ) := by
      simp only [Finset.sum_boole,S]
    rw [← hcount,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x i = 0
    · simp [hi,iceBetheCappedLogWeight,iceBetheLogWeight_zero,max_eq_left ha.le]
    · rw [iceBetheCappedLogWeight_eq (iceBetheRoots_abs_ge hN hx i hi)]
      simp [hi]
  have hdiff : (∫ y, iceBetheCappedLogWeight a y ∂iceBetheEmpiricalMeasure N x) -
      (∫ y, iceBetheLogWeight y ∂iceBetheEmpiricalMeasure N x) =
      (S.card : ℝ) * iceBetheLogWeight a / (N : ℝ) := by
    rw [iceBetheEmpiricalMeasure_integral,iceBetheEmpiricalMeasure_integral,← sub_div,hsum]
  change 0 ≤ _ ∧ _ ≤ _
  rw [hdiff]
  constructor
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (iceBetheLogWeight_nonneg _))
      (by exact_mod_cast hN.le)
  · apply div_le_div_of_nonneg_right _ (by exact_mod_cast hN.le)
    have hreal : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hreal (iceBetheLogWeight_nonneg a)

def iceBetheLogIntegralError (N : ℕ) : ℝ :=
  (3 / 2) * (∫ y in Ioo (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ))), iceBetheLogWeight y) +
    (5 / (2 * (N : ℝ))) * Real.log (6 * (N : ℝ))

private theorem log_integral_bound {N n : ℕ} (hN : 0 < N) (hnN : 2 * n ≤ N)
    {x : Fin n → ℝ} (hx : IceBetheRoots N n x) (s : Set ℝ)
    (hcdf : ∀ t, |iceBetheEmpiricalCDF N x t - (iceBetheMeasure s).real (Iic t)| ≤
      3 / (4 * (N : ℝ))) :
    |(∫ y, iceBetheLogWeight y ∂iceBetheEmpiricalMeasure N x) -
      (∫ y, iceBetheLogWeight y ∂iceBetheMeasure s)| ≤ iceBetheLogIntegralError N := by
  let a : ℝ := 1 / (2 * ((N : ℝ) + n))
  let b : ℝ := 1 / (2 * (N : ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by
    apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 * (N : ℝ))
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hcap := iceBetheCappedLogWeight_cdf_bound (iceBetheEmpiricalMeasure N x)
    (iceBetheMeasure s) ha (D := 3 / (4 * (N : ℝ))) (fun t => by
      rw [iceBetheEmpiricalMeasure_Iic]
      exact hcdf t)
  have hfinite := iceBetheRoots_log_cap_error hN hx
  have hcont := iceBetheLogWeight_cap_error s ha
  have htail : (∫ y in Ioo (-a) a, iceBetheLogWeight y) ≤
      ∫ y in Ioo (-b) b, iceBetheLogWeight y := by
    apply setIntegral_mono_set integrable_iceBethe_logWeight.integrableOn
      (ae_of_all _ iceBetheLogWeight_nonneg)
    exact ae_of_all _ (Ioo_subset_Ioo (neg_le_neg hab) hab)
  have hcoef : (0 : ℝ) ≤ 5 / (2 * (N : ℝ)) := by positivity
  have hlog := mul_le_mul_of_nonneg_left (iceBetheLogWeight_cutoff_le hN hnN) hcoef
  have hnonneg : 0 ≤ ∫ y in Ioo (-b) b, iceBetheLogWeight y :=
    integral_nonneg iceBetheLogWeight_nonneg
  have hbase :
      |(∫ y, iceBetheLogWeight y ∂iceBetheEmpiricalMeasure N x) -
        (∫ y, iceBetheLogWeight y ∂iceBetheMeasure s)| ≤
      (3 / 2) * (∫ y in Ioo (-b) b, iceBetheLogWeight y) +
        (5 / (2 * (N : ℝ))) * iceBetheLogWeight a := by
    have hcap' := abs_le.mp hcap
    change 0 ≤ _ ∧ _ ≤ iceBetheLogWeight a / (N : ℝ) at hfinite
    change 0 ≤ _ ∧ _ ≤ (3 / 2) * (∫ y in Ioo (-a) a, iceBetheLogWeight y) at hcont
    apply abs_le.mpr
    have hcoefeq : 2 * (3 / (4 * (N : ℝ))) * iceBetheLogWeight a +
        iceBetheLogWeight a / (N : ℝ) = (5 / (2 * (N : ℝ))) * iceBetheLogWeight a := by ring
    constructor <;> nlinarith [hcap'.1,hcap'.2,hfinite.1,hfinite.2,hcont.1,hcont.2]
  exact hbase.trans (add_le_add le_rfl hlog)

theorem iceBetheRoots_log_integral_Icc {N n : ℕ} (hN : 0 < N) (hnN : 2 * n ≤ N)
    {x : Fin n → ℝ} (hx : IceBetheRoots N n x) {q : ℝ} (hq : 0 ≤ q)
    (hm : iceBetheMass (Icc (-q) q) = (n : ℝ) / N) :
    |(∑ i, iceBetheLogWeight (x i)) / (N : ℝ) -
      (∫ y in Icc (-q) q, (iceBetheDensity (Icc (-q) q) y).toReal * iceBetheLogWeight y)| ≤
        iceBetheLogIntegralError N := by
  have h := log_integral_bound hN hnN hx (Icc (-q) q) (iceBetheRoots_cdf_Icc hN hx hq hm)
  rwa [iceBetheEmpiricalMeasure_integral,integral_iceBetheMeasure measurableSet_Icc] at h

theorem iceBetheRoots_log_integral_univ {N n : ℕ} (hN : 0 < N) (hn : 2 * n = N)
    {x : Fin n → ℝ} (hx : IceBetheRoots N n x) :
    |(∑ i, iceBetheLogWeight (x i)) / (N : ℝ) -
      (∫ y, (iceBetheDensity univ y).toReal * iceBetheLogWeight y)| ≤
        iceBetheLogIntegralError N := by
  have h := log_integral_bound hN hn.le hx univ (iceBetheRoots_cdf_univ hN hx hn)
  rwa [iceBetheEmpiricalMeasure_integral,integral_iceBetheMeasure MeasurableSet.univ,
    Measure.restrict_univ] at h

private theorem tendsto_cutoff :
    Tendsto (fun N : ℕ => 1 / (2 * (N : ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1).div_const 2
  convert! h using 1
  · ext N
    rw [div_div,mul_comm (N : ℝ) 2]
  · norm_num

theorem tendsto_iceBetheLogWeight_small_integral :
    Tendsto (fun N : ℕ => ∫ y in Ioo (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ))),
      iceBetheLogWeight y) atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun N => 1 / (2 * (N : ℝ))
  let F : ℕ → ℝ → ℝ := fun N => (Ioo (-b N) (b N)).indicator iceBetheLogWeight
  have hmeas (N : ℕ) : AEStronglyMeasurable (F N) volume :=
    (measurable_iceBetheLogWeight.indicator measurableSet_Ioo).aestronglyMeasurable
  have hbound (N : ℕ) : ∀ᵐ y : ℝ, ‖F N y‖ ≤ iceBetheLogWeight y := by
    exact ae_of_all _ fun y => by
      by_cases hy : y ∈ Ioo (-b N) (b N)
      · simp [F,hy,Real.norm_eq_abs,abs_of_nonneg (iceBetheLogWeight_nonneg y)]
      · simp [F,hy,iceBetheLogWeight_nonneg y]
  have hlim : ∀ᵐ y : ℝ, Tendsto (fun N => F N y) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [volume.ae_ne 0] with y hy
    have hevent : ∀ᶠ N in atTop, F N y = 0 := by
      filter_upwards [tendsto_cutoff.eventually (eventually_lt_nhds (abs_pos.mpr hy))] with N hN
      have hout : y ∉ Ioo (-b N) (b N) := by
        intro hin
        exact (abs_lt.mpr hin).not_ge hN.le
      exact indicator_of_notMem hout _
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent] with N hN
    exact hN.symm
  have h := tendsto_integral_of_dominated_convergence (f := fun _ : ℝ => (0 : ℝ))
    iceBetheLogWeight hmeas integrable_iceBethe_logWeight hbound hlim
  simpa only [F,b,integral_indicator measurableSet_Ioo,integral_zero] using h

private theorem tendsto_log_term :
    Tendsto (fun N : ℕ => (5 / (2 * (N : ℝ))) * Real.log (6 * (N : ℝ))) atTop (𝓝 0) := by
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hbig : Tendsto (fun N : ℕ => 6 * (N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) hnat
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hbig).const_mul 15
  convert! h using 1
  · ext N
    simp only [Function.comp_def,id_eq,div_eq_mul_inv,mul_inv_rev]
    ring
  · norm_num

theorem tendsto_iceBetheLogIntegralError : Tendsto iceBetheLogIntegralError atTop (𝓝 0) := by
  unfold iceBetheLogIntegralError
  simpa only [mul_zero,zero_add] using
    (tendsto_iceBetheLogWeight_small_integral.const_mul (3 / 2)).add tendsto_log_term

theorem exists_iceBetheRoots_log_integral {N n : ℕ} (hN : 0 < N) (hnN : 2 * n ≤ N) :
    ∃ (x : Fin n → ℝ) (s : Set ℝ), IceBetheRoots N n x ∧
      (s = univ ∨ ∃ q : ℝ, 0 ≤ q ∧ s = Icc (-q) q) ∧
      iceBetheMass s = (n : ℝ) / N ∧
      |(∑ i, iceBetheLogWeight (x i)) / (N : ℝ) -
        (∫ y in s, (iceBetheDensity s y).toReal * iceBetheLogWeight y)| ≤
          iceBetheLogIntegralError N := by
  obtain ⟨x,s,hx,hshape,hm,hcdf⟩ := exists_iceBetheRoots_quantitative_condensation hN hnN
  have hs : MeasurableSet s := by
    rcases hshape with rfl | ⟨q,_,rfl⟩
    · exact MeasurableSet.univ
    · exact measurableSet_Icc
  have h := log_integral_bound hN hnN hx s hcdf
  rw [iceBetheEmpiricalMeasure_integral,integral_iceBetheMeasure hs] at h
  exact ⟨x,s,hx,hshape,hm,h⟩

theorem exists_iceBetheRoots_logarithmic_limit {N n : ℕ → ℕ}
    (hN : ∀ k, 0 < N k) (hnN : ∀ k, 2 * n k ≤ N k) (hlim : Tendsto N atTop atTop) :
    ∃ (x : ∀ k, Fin (n k) → ℝ) (s : ℕ → Set ℝ),
      (∀ k, IceBetheRoots (N k) (n k) (x k) ∧
        (s k = univ ∨ ∃ q : ℝ, 0 ≤ q ∧ s k = Icc (-q) q) ∧
        iceBetheMass (s k) = (n k : ℝ) / N k) ∧
      Tendsto (fun k => (∑ i, iceBetheLogWeight (x k i)) / (N k : ℝ) -
        (∫ y in s k, (iceBetheDensity (s k) y).toReal * iceBetheLogWeight y)) atTop (𝓝 0) := by
  classical
  choose x s hx hshape hm hbound using fun k => exists_iceBetheRoots_log_integral (hN k) (hnN k)
  refine ⟨x,s,fun k => ⟨hx k,hshape k,hm k⟩,?_⟩
  apply squeeze_zero_norm _ (tendsto_iceBetheLogIntegralError.comp hlim)
  intro k
  simpa only [Real.norm_eq_abs,Function.comp_def] using hbound k

end
end SquareIce.SixVertexBethe
