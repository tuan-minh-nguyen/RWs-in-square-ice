/-
Fixed-time Poisson law for a concrete rate-two exponential arrival clock.

The finite-dimensional Erlang/gap argument through `hasLaw_count` is adapted
from facebookresearch/atlas-lean, commit
640a566a380c30f7eaa05a9349e635d32ca710bf,
`MathlibExt/Probability/Process/PoissonProcess.lean` (Apache-2.0 license in
that repository).  It has been put in the SquareIce namespace, given a
canonical `Measure.infinitePi` realization, and connected to the existing
`rateTwoPoissonWeight`.  This file intentionally proves no independent
increment, `IsPoissonProcess`, subordination, martingale, or QIP statement.
-/
import SquareIce.Probability.PoissonClock
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Probability.Distributions.Poisson.Basic

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace SquareIce.FixedTimePoisson

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

noncomputable def arrivalTime (T : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, T i ω

/-- The counting process of the interarrival times `T`: `count T t ω` is the number of arrivals
`n ≥ 1` with `S n ≤ t`. When that set is infinite (a null event for exponential interarrivals of
positive rate) `Set.ncard` returns `0`. -/
noncomputable def count (T : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℕ :=
  {n : ℕ | arrivalTime T (n + 1) ω ≤ t}.ncard

private lemma erlang_pdf (n : ℕ) (r x : ℝ) (hx : 0 ≤ x) :
    gammaPDF (n + 1) r x =
      ENNReal.ofReal (r ^ (n + 1) / (n.factorial : ℝ) * x ^ n * Real.exp (-(r * x))) := by
  rw [gammaPDF_of_nonneg hx, Real.Gamma_nat_eq_factorial]
  simp only [add_sub_cancel_right]
  rw [← Nat.cast_add_one, Real.rpow_natCast, Real.rpow_natCast]

private lemma erlang_conv_integrand (n : ℕ) (r x y : ℝ) (hr : 0 < r) :
    gammaPDF (n + 1) r y * gammaPDF 1 r (-y + x) =
      (Icc 0 x).indicator
        (fun y ↦ ENNReal.ofReal
          (r ^ (n + 1) / (n.factorial : ℝ) * r * Real.exp (-(r * x)) * y ^ n)) y := by
  by_cases hy : 0 ≤ y
  · by_cases hxy : y ≤ x
    · rw [erlang_pdf n r y hy]
      change ENNReal.ofReal _ * exponentialPDF r (-y + x) = _
      rw [exponentialPDF_of_nonneg (by linarith),
        indicator_of_mem (show y ∈ Icc 0 x from ⟨hy, hxy⟩)]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have he : Real.exp (-(r * y)) * Real.exp (-(r * (-y + x))) =
          Real.exp (-(r * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = r ^ (n + 1) / (n.factorial : ℝ) * r *
            (Real.exp (-(r * y)) * Real.exp (-(r * (-y + x)))) * y ^ n := by ring
        _ = _ := by rw [he]
    · rw [gammaPDF_of_neg (show -y + x < 0 by linarith), mul_zero,
        indicator_of_notMem (by simp [hxy])]
  · rw [gammaPDF_of_neg (lt_of_not_ge hy), zero_mul,
      indicator_of_notMem (by simp [hy])]

private lemma erlang_density_conv (n : ℕ) (r x : ℝ) (hr : 0 < r) :
    (∫⁻ y, gammaPDF (n + 1) r y * gammaPDF 1 r (-y + x)) =
      gammaPDF (n + 2) r x := by
  simp_rw [erlang_conv_integrand n r x _ hr]
  rw [lintegral_indicator measurableSet_Icc]
  by_cases hx : 0 ≤ x
  · rw [← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous (fun y : ℝ ↦
        r ^ (n + 1) / (n.factorial : ℝ) * r * Real.exp (-(r * x)) * y ^ n)).integrableOn_Icc)]
    · rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hx, integral_pow]
      rw [show (n : ℝ) + 2 = (n + 1 : ℕ) + 1 by push_cast; ring]
      rw [erlang_pdf (n + 1) r x hx]
      congr 1
      simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact mul_nonneg (by positivity) (pow_nonneg hy.1 n)
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hx), Measure.restrict_empty, lintegral_zero_measure,
      gammaPDF_of_neg (lt_of_not_ge hx)]

private lemma erlang_conv (n : ℕ) (r : ℝ) (hr : 0 < r) :
    gammaMeasure (n + 1) r ∗ expMeasure r = gammaMeasure (n + 2) r := by
  unfold expMeasure gammaMeasure
  rw [conv_withDensity_eq_lconvolution (by unfold gammaPDF; fun_prop)
    (by unfold gammaPDF; fun_prop)]
  apply withDensity_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ erlang_density_conv n r x hr

/-- The `(n + 1)`-th arrival time of i.i.d. rate-`r` exponential interarrivals has the Gamma
(Erlang) law with shape `n + 1` and rate `r` (Karlin–Taylor 1975, §4.2). -/
theorem hasLaw_arrivalTime {T : ℕ → Ω → ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) (n : ℕ) :
    HasLaw (arrivalTime T (n + 1)) (gammaMeasure (n + 1) r) P := by
  have hr' : 0 < (r : ℝ) := hr
  have := isProbabilityMeasure_expMeasure hr'
  induction n with
  | zero =>
    convert hT 0 using 1
    · ext ω
      simp [arrivalTime]
    · simp [expMeasure]
  | succ n ih =>
    have := isProbabilityMeasure_gammaMeasure (show 0 < (n : ℝ) + 1 by positivity) hr'
    have hi : IndepFun (arrivalTime T (n + 1)) (T (n + 1)) P := by
      convert hind.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hT i).aemeasurable)
        (s := Finset.range (n + 1)) (i := n + 1) (by simp) using 1
      ext ω
      simp [arrivalTime, Finset.sum_apply]
    have h := hi.hasLaw_add ih (hT (n + 1))
    rw [erlang_conv n (r : ℝ) hr'] at h
    convert h using 1
    · ext ω
      simp [arrivalTime, Finset.sum_range_succ]
    · congr 1
      push_cast
      ring

private lemma exp_survival (r u : ℝ) (hr : 0 < r) (hu : 0 ≤ u) :
    expMeasure r (Ioi u) = ENNReal.ofReal (Real.exp (-(r * u))) := by
  have := isProbabilityMeasure_expMeasure hr
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  change (expMeasure r).real (Ioi u) = _
  have huniv : (expMeasure r).real univ = 1 := by simp [measureReal_def]
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, huniv,
    ← cdf_eq_real, cdf_expMeasure_eq hr, if_pos hu]
  ring

private lemma gamma_gap_integrand (n : ℕ) (r t x : ℝ) (hr : 0 < r) :
    gammaPDF (n + 1) r x *
      (expMeasure r) {y | x ≤ t ∧ t < x + y} =
      (gammaPDF (n + 1) r x * gammaPDF 1 r (-x + t)) *
        (ENNReal.ofReal r)⁻¹ := by
  by_cases hx : x ≤ t
  · have heq : {y : ℝ | x ≤ t ∧ t < x + y} = Ioi (-x + t) := by
      ext y
      simp only [mem_ofPred_eq, mem_Ioi]
      constructor
      · rintro ⟨_, h⟩
        linarith
      · intro h
        exact ⟨hx, by linarith⟩
    rw [heq, exp_survival r (-x + t) hr (by linarith)]
    change _ = (gammaPDF (n + 1) r x * exponentialPDF r (-x + t)) * _
    rw [exponentialPDF_of_nonneg (by linarith), ENNReal.ofReal_mul hr.le]
    have hr0 : ENNReal.ofReal r ≠ 0 := by positivity
    calc
      _ = (gammaPDF (n + 1) r x * ENNReal.ofReal (Real.exp (-(r * (-x + t))))) *
          (ENNReal.ofReal r * (ENNReal.ofReal r)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hr0 ENNReal.ofReal_ne_top, mul_one]
      _ = _ := by ac_rfl
  · have heq : {y : ℝ | x ≤ t ∧ t < x + y} = ∅ := by simp [hx]
    rw [heq, measure_empty, mul_zero, gammaPDF_of_neg (x := -x + t) (by linarith),
      mul_zero, zero_mul]

private lemma gamma_gap_measure (n : ℕ) (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t) :
    ((gammaMeasure (n + 1) r).prod (expMeasure r))
        {z | z.1 ≤ t ∧ t < z.1 + z.2} =
      ENNReal.ofReal (Real.exp (-(r * t)) * (r * t) ^ (n + 1) /
        ((n + 1).factorial : ℝ)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [Measure.prod_apply (by measurability)]
  change (∫⁻ x, (expMeasure r) {y | x ≤ t ∧ t < x + y}
    ∂(volume.withDensity (gammaPDF (n + 1) r))) = _
  have hg : Measurable fun x : ℝ ↦ (expMeasure r) {y | x ≤ t ∧ t < x + y} := by
    convert measurable_measure_prodMk_left (ν := expMeasure r)
      (s := {z : ℝ × ℝ | z.1 ≤ t ∧ t < z.1 + z.2}) (by measurability) using 1
    ext x
    congr 1
  rw [lintegral_withDensity_eq_lintegral_mul volume (by unfold gammaPDF; fun_prop) hg]
  simp only [Pi.mul_apply]
  simp_rw [gamma_gap_integrand n r t _ hr]
  rw [lintegral_mul_const _ (by unfold gammaPDF; fun_prop),
    erlang_density_conv n r t hr]
  rw [show (n : ℝ) + 2 = (n + 1 : ℕ) + 1 by push_cast; ring,
    erlang_pdf (n + 1) r t ht, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hr]
  congr 1
  rw [pow_succ, mul_pow]
  field_simp

private lemma arrivalTime_mono {Ω : Type*} (T : ℕ → Ω → ℝ) (ω : Ω)
    (hT : ∀ i, 0 ≤ T i ω) : Monotone (fun n ↦ arrivalTime T n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [arrivalTime, Finset.sum_range_succ]
  exact le_add_of_nonneg_right (hT n)

private lemma count_of_gap {Ω : Type*} (T : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (hT : ∀ i, 0 ≤ T i ω) (k : ℕ)
    (hk : arrivalTime T k ω ≤ t ∧ t < arrivalTime T (k + 1) ω) :
    count T t ω = k := by
  have hm := arrivalTime_mono T ω hT
  have heq : {n : ℕ | arrivalTime T (n + 1) ω ≤ t} = Iio k := by
    ext n
    simp only [mem_ofPred_eq, mem_Iio]
    constructor
    · intro hn
      by_contra hnk
      have hle := hm (Nat.add_le_add_right (Nat.le_of_not_gt hnk) 1)
      linarith [hk.2]
    · intro hn
      exact (hm (by omega)).trans hk.1
  unfold count
  rw [heq, Set.ncard_Iio_nat]

private lemma ae_nonneg_exp (r : ℝ) :
    ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
  rw [ae_iff]
  have heq : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext; simp
  rw [heq]
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

private lemma arrivalTime_aemeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T : ℕ → Ω → ℝ} (hT : ∀ i, AEMeasurable (T i) P) (n : ℕ) :
    AEMeasurable (arrivalTime T n) P := by
  change AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, T i ω) P
  fun_prop

private lemma gap_probability {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℕ → Ω → ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P)
    (t : ℝ≥0) (k : ℕ) :
    P {ω | arrivalTime T k ω ≤ t ∧ t < arrivalTime T (k + 1) ω} =
      (poissonMeasure (r * t)) {k} := by
  have hr' : 0 < (r : ℝ) := hr
  have := isProbabilityMeasure_expMeasure hr'
  have := (hT 0).isProbabilityMeasure
  rw [poissonMeasure_singleton]
  cases k with
  | zero =>
    have heq : {ω | arrivalTime T 0 ω ≤ t ∧ t < arrivalTime T (0 + 1) ω} =
        {ω | (t : ℝ) < T 0 ω} := by
      ext ω
      simp [arrivalTime, t.coe_nonneg]
    rw [heq]
    have hl := (hT 0).measure_eq (p := fun x ↦ (t : ℝ) < x) measurableSet_Ioi
    convert hl.trans (exp_survival (r : ℝ) t hr' t.coe_nonneg) using 1
    simp
  | succ n =>
    have hi : IndepFun (arrivalTime T (n + 1)) (T (n + 1)) P := by
      convert hind.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hT i).aemeasurable)
        (s := Finset.range (n + 1)) (i := n + 1) (by simp) using 1
      ext ω
      simp [arrivalTime, Finset.sum_apply]
    have hp := hi.hasLaw_prod (hasLaw_arrivalTime hr hT hind n) (hT (n + 1))
    have hl := hp.measure_eq
      (p := fun z : ℝ × ℝ ↦ z.1 ≤ t ∧ (t : ℝ) < z.1 + z.2) (by measurability)
    convert hl.trans (gamma_gap_measure n (r : ℝ) t hr' t.coe_nonneg) using 1
    · congr 1
      ext ω
      simp [arrivalTime, Finset.sum_range_succ]
    · simp

/-- The number of arrivals in `[0, t]` of i.i.d. rate-`r` exponential interarrivals has the
Poisson law of mean `r t` (Karlin–Taylor 1975, §4.2, Theorem 2.1). -/
theorem hasLaw_count {T : ℕ → Ω → ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) (t : ℝ≥0) :
    HasLaw (count T t) (poissonMeasure (r * t)) P := by
  have hr' : 0 < (r : ℝ) := hr
  have := isProbabilityMeasure_expMeasure hr'
  have := (hT 0).isProbabilityMeasure
  have hS := arrivalTime_aemeasurable (fun i ↦ (hT i).aemeasurable)
  have hN : AEMeasurable (count T t) P := by
    change AEMeasurable (fun ω ↦ {n | arrivalTime T (n + 1) ω ≤ t}.ncard) P
    apply measurable_ncard.comp_aemeasurable
    apply MeasurableEquiv.setOfPred.measurable.comp_aemeasurable
    apply aemeasurable_pi_lambda
    intro n
    rcases nullMeasurableSet_le (hS (n + 1)) aemeasurable_const with ⟨u, hu, h⟩
    exact ⟨fun ω ↦ ω ∈ u, hu.mem, h⟩
  have hpos : ∀ᵐ ω ∂P, ∀ i, 0 ≤ T i ω := by
    apply ae_all_iff.mpr
    intro i
    exact ((hT i).ae_iff measurableSet_Ici.mem).mpr (ae_nonneg_exp (r : ℝ))
  let E : ℕ → Set Ω := fun k ↦
    {ω | arrivalTime T k ω ≤ t ∧ t < arrivalTime T (k + 1) ω}
  have hE : ∀ k, NullMeasurableSet (E k) P := fun k ↦
    (nullMeasurableSet_le (hS k) aemeasurable_const).inter
      (nullMeasurableSet_lt aemeasurable_const (hS (k + 1)))
  have hd : Pairwise (Function.onFun (AEDisjoint P) E) := by
    intro i j hij
    change AEDisjoint P (E i) (E j)
    rw [AEDisjoint]
    apply measure_mono_null_ae (t := ∅) ?_ measure_empty
    filter_upwards [hpos] with ω hω
    rintro ⟨hi, hj⟩
    have hm := arrivalTime_mono T ω hω
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle := hm (show i + 1 ≤ j by omega)
      exact (not_lt_of_ge (hle.trans hj.1)) hi.2
    · have hle := hm (show j + 1 ≤ i by omega)
      exact (not_lt_of_ge (hle.trans hi.1)) hj.2
  have hprob : ∀ k, P (E k) = (poissonMeasure (r * t)) {k} :=
    gap_probability hr hT hind t
  have hU : P (⋃ k, E k) = 1 := by
    rw [measure_iUnion₀ hd hE]
    simp_rw [hprob]
    rw [← measure_iUnion (f := fun k : ℕ ↦ ({k} : Set ℕ))
      (by intro i j hij; exact disjoint_singleton.mpr hij) measurableSet_singleton]
    rw [show (⋃ k : ℕ, ({k} : Set ℕ)) = univ by ext x; simp]
    exact measure_univ
  have hgood : ∀ᵐ ω ∂P, ω ∈ ⋃ k, E k := by
    rw [ae_iff]
    change P (⋃ k, E k)ᶜ = 0
    rw [measure_compl₀ (NullMeasurableSet.iUnion hE) (measure_ne_top _ _),
      measure_univ, hU, tsub_self]
  refine ⟨hN, Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hN (measurableSet_singleton k)]
  calc
    P ((count T t) ⁻¹' {k}) = P (E k) := by
      apply measure_congr
      filter_upwards [hpos, hgood] with ω hω hg
      obtain ⟨j, hj⟩ := mem_iUnion.mp hg
      have hjc := count_of_gap T t ω hω j hj
      apply propext
      constructor
      · intro hk
        have hjk : j = k := hjc.symm.trans hk
        change ω ∈ E k
        simpa [hjk] using hj
      · intro hk
        exact count_of_gap T t ω hω k hk
    _ = _ := hprob k

/-! ## The canonical rate-two realization -/

/-- The concrete sample space is the infinite product of rate-two exponential
laws; a sample `ω : ℕ → ℝ` is the entire interarrival sequence. -/
noncomputable def canonicalGapMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ expMeasure (2 : ℝ))

/-- The canonical coordinate interarrival variables. -/
def canonicalGap (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

local instance expMeasure_two_probability :
    IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

instance canonicalGapMeasure_isProbability : IsProbabilityMeasure canonicalGapMeasure := by
  unfold canonicalGapMeasure
  infer_instance

lemma measurable_canonicalGap (i : ℕ) : Measurable (canonicalGap i) := by
  exact measurable_pi_apply i

lemma hasLaw_canonicalGap (i : ℕ) :
    HasLaw (canonicalGap i) (expMeasure (2 : ℝ)) canonicalGapMeasure := by
  change HasLaw (fun ω : ℕ → ℝ ↦ ω i) (expMeasure (2 : ℝ))
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure (2 : ℝ))
  exact (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ expMeasure (2 : ℝ)) i).hasLaw

lemma iIndepFun_canonicalGap : iIndepFun canonicalGap canonicalGapMeasure := by
  change iIndepFun (fun _i (ω : ℕ → ℝ) ↦ ω _i)
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure (2 : ℝ))
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure (2 : ℝ))
    (X := fun (_ : ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)

/-- On the concrete infinite-product space, the number of arrivals in `[0,t]`
has the Poisson law of mean `2*t`.  This is a fixed-time marginal theorem. -/
theorem hasLaw_canonicalCount (t : ℝ≥0) :
    HasLaw (count canonicalGap t) (poissonMeasure ((2 : ℝ≥0) * t)) canonicalGapMeasure := by
  exact hasLaw_count (P := canonicalGapMeasure) (T := canonicalGap) (r := (2 : ℝ≥0))
    (by norm_num) hasLaw_canonicalGap iIndepFun_canonicalGap t

/-- Mathlib's singleton Poisson mass is exactly the pre-existing square-ice
rate-two weight, including its real-valued (rather than `ENNReal`) form. -/
theorem poissonMeasure_real_singleton_rateTwo (t : ℝ≥0) (n : ℕ) :
    (poissonMeasure ((2 : ℝ≥0) * t)).real {n} = rateTwoPoissonWeight (t : ℝ) n := by
  rw [poissonMeasure_real_singleton]
  simp only [NNReal.coe_mul, NNReal.coe_ofNat]
  rfl

/-- The realized fixed-time count therefore has the root's singleton weights. -/
theorem canonicalCount_singleton_real (t : ℝ≥0) (n : ℕ) :
    canonicalGapMeasure.real {ω | count canonicalGap t ω = n} =
      rateTwoPoissonWeight (t : ℝ) n := by
  have hm : MeasurableSet {x : ℕ | x = n} := by
    simpa only [ofPred_eq_eq_singleton] using (measurableSet_singleton n)
  calc
    _ = (poissonMeasure ((2 : ℝ≥0) * t)).real {x | x = n} :=
      (hasLaw_canonicalCount t).measureReal_eq hm
    _ = _ := by
      simpa only [ofPred_eq_eq_singleton] using poissonMeasure_real_singleton_rateTwo t n

/-- The same comparison in the `ENNReal` measure-valued convention. -/
theorem canonicalCount_singleton (t : ℝ≥0) (n : ℕ) :
    canonicalGapMeasure {ω | count canonicalGap t ω = n} =
      ENNReal.ofReal (rateTwoPoissonWeight (t : ℝ) n) := by
  have hm : MeasurableSet {x : ℕ | x = n} := by
    simpa only [ofPred_eq_eq_singleton] using (measurableSet_singleton n)
  calc
    _ = (poissonMeasure ((2 : ℝ≥0) * t)) {x | x = n} :=
      (hasLaw_canonicalCount t).measure_eq hm
    _ = _ := by
      rw [ofPred_eq_eq_singleton, poissonMeasure_singleton]
      congr 1

end SquareIce.FixedTimePoisson
