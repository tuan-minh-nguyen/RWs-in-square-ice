/-
Finite-dimensional laws of exponential interarrival times.

The proof mechanism is an independent adaptation of the finite-arrival argument in
facebookresearch/atlas-lean at commit 640a566a380c30f7eaa05a9349e635d32ca710bf.
Only the pinned Lean/Mathlib environment is used here. No counting-process or
independent-increment assertion is made.
-/
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
open scoped NNReal ENNReal

namespace SquareIce.Probability.Erlang

open ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The canonical countable-product space of real holding times. -/
abbrev CanonicalClockSpace := ℕ → ℝ

/-- The actual countable product of exponential holding-time laws. -/
noncomputable def canonicalGapMeasure (r : ℝ) : Measure CanonicalClockSpace :=
  Measure.infinitePi fun _ : ℕ ↦ expMeasure r

/-- A canonical coordinate holding time. -/
def canonicalGap (i : ℕ) (g : CanonicalClockSpace) : ℝ := g i

theorem hasLaw_canonicalGap {r : ℝ} (hr : 0 < r) (i : ℕ) :
    HasLaw (canonicalGap i) (expMeasure r) (canonicalGapMeasure r) := by
  letI := isProbabilityMeasure_expMeasure hr
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure r) i).hasLaw

theorem iIndepFun_canonicalGap {r : ℝ} (hr : 0 < r) :
    iIndepFun canonicalGap (canonicalGapMeasure r) := by
  letI := isProbabilityMeasure_expMeasure hr
  unfold canonicalGapMeasure canonicalGap
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)

/-- The vector of the first `n` holding times. -/
noncomputable def gapVector (T : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun i ↦ T i ω

/-- The `n`th arrival, with `arrivalTime T 0 = 0` and `arrivalTime T 1 = T 0`. -/
noncomputable def arrivalTime (T : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, T i ω

@[simp] lemma arrivalTime_zero (T : ℕ → Ω → ℝ) (ω : Ω) :
    arrivalTime T 0 ω = 0 := by
  simp [arrivalTime]

lemma arrivalTime_succ (T : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    arrivalTime T (n + 1) ω = arrivalTime T n ω + T n ω := by
  simp [arrivalTime, Finset.sum_range_succ]

@[simp] lemma arrivalTime_one (T : ℕ → Ω → ℝ) (ω : Ω) :
    arrivalTime T 1 ω = T 0 ω := by
  rw [show 1 = 0 + 1 by omega, arrivalTime_succ, arrivalTime_zero, zero_add]

/-- Independence and the marginal exponential laws give the exact finite product law. -/
theorem hasLaw_gapVector {T : ℕ → Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) (n : ℕ) :
    HasLaw (gapVector T n) (Measure.pi fun _ : Fin n ↦ expMeasure r) P := by
  letI := isProbabilityMeasure_expMeasure hr
  have hfin : iIndepFun (fun i : Fin n ↦ T (i : ℕ)) P :=
    hind.precomp Fin.val_injective
  exact hfin.hasLaw_pi (fun i ↦ hT (i : ℕ))

/-- The density of an integer-shape gamma law, written without `Real.Gamma` or real powers. -/
theorem gammaPDF_naturalShape (n : ℕ) (r x : ℝ) (hx : 0 ≤ x) :
    gammaPDF (n + 1) r x =
      ENNReal.ofReal (r ^ (n + 1) / (n.factorial : ℝ) * x ^ n *
        Real.exp (-(r * x))) := by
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
    · rw [gammaPDF_naturalShape n r y hy]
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
      rw [gammaPDF_naturalShape (n + 1) r x hx]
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

/-- The `(n + 1)`st arrival has the integer-shape gamma (Erlang) law. -/
theorem hasLaw_arrivalTime {T : ℕ → Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) (n : ℕ) :
    HasLaw (arrivalTime T (n + 1)) (gammaMeasure (n + 1) r) P := by
  letI := isProbabilityMeasure_expMeasure hr
  induction n with
  | zero =>
    convert hT 0 using 1
    · ext ω
      simp
    · simp [expMeasure]
  | succ n ih =>
    letI := isProbabilityMeasure_gammaMeasure (show 0 < (n : ℝ) + 1 by positivity) hr
    have hi : IndepFun (arrivalTime T (n + 1)) (T (n + 1)) P := by
      convert hind.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hT i).aemeasurable)
        (s := Finset.range (n + 1)) (i := n + 1) (by simp) using 1
      ext ω
      simp [arrivalTime, Finset.sum_apply]
    have h := hi.hasLaw_add ih (hT (n + 1))
    rw [erlang_conv n r hr] at h
    convert h using 1
    · ext ω
      simp [arrivalTime, Finset.sum_range_succ]
    · congr 1
      push_cast
      ring

private lemma exp_survival (r u : ℝ) (hr : 0 < r) (hu : 0 ≤ u) :
    expMeasure r (Ioi u) = ENNReal.ofReal (Real.exp (-(r * u))) := by
  letI := isProbabilityMeasure_expMeasure hr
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
  letI := isProbabilityMeasure_expMeasure hr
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
    gammaPDF_naturalShape (n + 1) r t ht, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hr]
  congr 1
  rw [pow_succ, mul_pow]
  field_simp

private lemma arrivalTime_aemeasurable {T : ℕ → Ω → ℝ}
    (hT : ∀ i, AEMeasurable (T i) P) (n : ℕ) :
    AEMeasurable (arrivalTime T n) P := by
  change AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, T i ω) P
  fun_prop

private lemma ae_nonneg_exp (r : ℝ) :
    ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
  rw [ae_iff]
  have heq : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext; simp
  rw [heq, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

private lemma ae_nonneg_gap {T : ℕ → Ω → ℝ} {r : ℝ}
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (i : ℕ) :
    ∀ᵐ ω ∂P, 0 ≤ T i ω := by
  exact ((hT i).ae_iff measurableSet_Ici.mem).mpr (ae_nonneg_exp r)

/-- The exact probability of crossing `t` between two consecutive arrivals. -/
theorem gap_probability {T : ℕ → Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    P {ω | arrivalTime T n ω ≤ t ∧ t < arrivalTime T (n + 1) ω} =
      ENNReal.ofReal (Real.exp (-(r * t)) * (r * t) ^ n / (n.factorial : ℝ)) := by
  letI := isProbabilityMeasure_expMeasure hr
  letI : IsProbabilityMeasure P := (hT 0).isProbabilityMeasure
  cases n with
  | zero =>
    have heq : {ω | arrivalTime T 0 ω ≤ t ∧ t < arrivalTime T (0 + 1) ω} =
        {ω | t < T 0 ω} := by
      ext ω
      simp [arrivalTime, ht]
    rw [heq]
    have hl := (hT 0).measure_eq (p := fun x ↦ t < x) measurableSet_Ioi
    convert hl.trans (exp_survival r t hr ht) using 1 <;> simp
  | succ n =>
    have hi : IndepFun (arrivalTime T (n + 1)) (T (n + 1)) P := by
      convert hind.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hT i).aemeasurable)
        (s := Finset.range (n + 1)) (i := n + 1) (by simp) using 1
      ext ω
      simp [arrivalTime, Finset.sum_apply]
    have hp := hi.hasLaw_prod (hasLaw_arrivalTime hr hT hind n) (hT (n + 1))
    have hl := hp.measure_eq
      (p := fun z : ℝ × ℝ ↦ z.1 ≤ t ∧ t < z.1 + z.2) (by measurability)
    convert hl.trans (gamma_gap_measure n r t hr ht) using 1
    congr 1
    ext ω
    simp [arrivalTime, Finset.sum_range_succ]

/-- Erlang survival as the finite exponential sum, for the `(n + 1)`st arrival. -/
theorem survival_arrivalTime {T : ℕ → Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    P {ω | t < arrivalTime T (n + 1) ω} =
      ENNReal.ofReal (Real.exp (-(r * t)) *
        ∑ k ∈ Finset.range (n + 1), (r * t) ^ k / (k.factorial : ℝ)) := by
  letI := isProbabilityMeasure_expMeasure hr
  letI : IsProbabilityMeasure P := (hT 0).isProbabilityMeasure
  have hS : ∀ m, AEMeasurable (arrivalTime T m) P :=
    arrivalTime_aemeasurable (fun i ↦ (hT i).aemeasurable)
  induction n with
  | zero =>
    have hl := (hT 0).measure_eq (p := fun x ↦ t < x) measurableSet_Ioi
    convert hl.trans (exp_survival r t hr ht) using 1 <;> simp [arrivalTime]
  | succ n ih =>
    let A : Set Ω := {ω | t < arrivalTime T (n + 1) ω}
    let G : Set Ω := {ω | arrivalTime T (n + 1) ω ≤ t ∧
      t < arrivalTime T ((n + 1) + 1) ω}
    have hset : {ω | t < arrivalTime T ((n + 1) + 1) ω} =ᵐ[P] (A ∪ G : Set Ω) := by
      filter_upwards [ae_nonneg_gap hT (n + 1)] with ω hω
      apply propext
      change (t < arrivalTime T ((n + 1) + 1) ω) ↔
        (t < arrivalTime T (n + 1) ω ∨
          (arrivalTime T (n + 1) ω ≤ t ∧ t < arrivalTime T ((n + 1) + 1) ω))
      rw [arrivalTime_succ]
      constructor
      · intro h
        rcases lt_or_ge t (arrivalTime T (n + 1) ω) with hA | hG
        · exact Or.inl hA
        · exact Or.inr ⟨hG, h⟩
      · rintro (hA | ⟨_, hG⟩)
        · linarith
        · exact hG
    have hGm : NullMeasurableSet G P := by
      exact (nullMeasurableSet_le (hS (n + 1)) aemeasurable_const).inter
        (nullMeasurableSet_lt aemeasurable_const (hS ((n + 1) + 1)))
    have hd : Disjoint A G := by
      rw [Set.disjoint_left]
      intro ω hA hG
      exact (not_le_of_gt hA) hG.1
    calc
      P {ω | t < arrivalTime T ((n + 1) + 1) ω} = P (A ∪ G) := measure_congr hset
      _ = P A + P G := measure_union₀ hGm hd.aedisjoint
      _ = ENNReal.ofReal (Real.exp (-(r * t)) *
            ∑ k ∈ Finset.range (n + 1), (r * t) ^ k / (k.factorial : ℝ)) +
          ENNReal.ofReal (Real.exp (-(r * t)) * (r * t) ^ (n + 1) /
            ((n + 1).factorial : ℝ)) := by
        dsimp [A, G]
        rw [ih, gap_probability hr hT hind t ht (n + 1)]
      _ = ENNReal.ofReal ((Real.exp (-(r * t)) *
            ∑ k ∈ Finset.range (n + 1), (r * t) ^ k / (k.factorial : ℝ)) +
          (Real.exp (-(r * t)) * (r * t) ^ (n + 1) /
            ((n + 1).factorial : ℝ))) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = _ := by
        congr 1
        conv_rhs => rw [Finset.sum_range_succ]
        ring

/-- Rate-two specialization of the finite product holding-time law. -/
theorem hasLaw_gapVector_rateTwo {T : ℕ → Ω → ℝ}
    (hT : ∀ i, HasLaw (T i) (expMeasure 2) P) (hind : iIndepFun T P) (n : ℕ) :
    HasLaw (gapVector T n) (Measure.pi fun _ : Fin n ↦ expMeasure 2) P :=
  hasLaw_gapVector (by norm_num) hT hind n

/-- Rate-two specialization of the Erlang arrival law. -/
theorem hasLaw_arrivalTime_rateTwo {T : ℕ → Ω → ℝ}
    (hT : ∀ i, HasLaw (T i) (expMeasure 2) P) (hind : iIndepFun T P) (n : ℕ) :
    HasLaw (arrivalTime T (n + 1)) (gammaMeasure (n + 1) 2) P :=
  hasLaw_arrivalTime (by norm_num) hT hind n

/-- The rate-two arrival survival probability, with its endpoint convention made explicit. -/
theorem survival_arrivalTime_rateTwo {T : ℕ → Ω → ℝ}
    (hT : ∀ i, HasLaw (T i) (expMeasure 2) P) (hind : iIndepFun T P)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    P {ω | t < arrivalTime T (n + 1) ω} =
      ENNReal.ofReal (Real.exp (-(2 * t)) *
        ∑ k ∈ Finset.range (n + 1), (2 * t) ^ k / (k.factorial : ℝ)) :=
  survival_arrivalTime (by norm_num) hT hind t ht n

instance : IsProbabilityMeasure (canonicalGapMeasure (2 : ℝ)) := by
  letI := isProbabilityMeasure_expMeasure (show 0 < (2 : ℝ) by norm_num)
  unfold canonicalGapMeasure
  infer_instance

theorem hasLaw_canonicalGap_rateTwo (i : ℕ) :
    HasLaw (canonicalGap i) (expMeasure 2) (canonicalGapMeasure 2) :=
  hasLaw_canonicalGap (by norm_num) i

theorem iIndepFun_canonicalGap_rateTwo :
    iIndepFun canonicalGap (canonicalGapMeasure 2) :=
  iIndepFun_canonicalGap (by norm_num)

/-- On the actual product measure, the first `n` rate-two gaps have the finite product law. -/
theorem hasLaw_canonicalGapVector_rateTwo (n : ℕ) :
    HasLaw (gapVector canonicalGap n) (Measure.pi fun _ : Fin n ↦ expMeasure 2)
      (canonicalGapMeasure 2) :=
  hasLaw_gapVector_rateTwo (fun i ↦ hasLaw_canonicalGap_rateTwo i)
    iIndepFun_canonicalGap_rateTwo n

/-- On the actual product measure, every positive-indexed rate-two arrival is Erlang. -/
theorem hasLaw_canonicalArrivalTime_rateTwo (n : ℕ) :
    HasLaw (arrivalTime canonicalGap (n + 1)) (gammaMeasure (n + 1) 2)
      (canonicalGapMeasure 2) :=
  hasLaw_arrivalTime_rateTwo (fun i ↦ hasLaw_canonicalGap_rateTwo i)
    iIndepFun_canonicalGap_rateTwo n

/-- The exact arrival-survival series on the concrete rate-two product space. -/
theorem survival_canonicalArrivalTime_rateTwo (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (canonicalGapMeasure 2) {g | t < arrivalTime canonicalGap (n + 1) g} =
      ENNReal.ofReal (Real.exp (-(2 * t)) *
        ∑ k ∈ Finset.range (n + 1), (2 * t) ^ k / (k.factorial : ℝ)) :=
  survival_arrivalTime_rateTwo (fun i ↦ hasLaw_canonicalGap_rateTwo i)
    iIndepFun_canonicalGap_rateTwo t ht n

end SquareIce.Probability.Erlang
