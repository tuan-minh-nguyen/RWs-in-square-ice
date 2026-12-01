import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Terminal eighth moments of discrete martingales

The scalar Taylor estimate has the quadratic time exponent needed for
the completed-arrival martingale. We retain only the actual conditional
centering premise, not a continuous-time maximal inequality.
-/

open MeasureTheory
open scoped ProbabilityTheory

namespace SquareIce.Analysis.O2DiscreteEighthMoment

noncomputable section

lemma abs_pow_eight (x : ℝ) : |x|^8 = x^8 := by
  rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ x^8)]

lemma mixed_power_scaled (a b s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 1 ≤ s) (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 8) :
    a^(8-j)*b^j ≤ a^8/s^2+s^6*b^8 := by
  have hs0 : 0 < s := by linarith
  have hsum : 8-j+j = 8 := Nat.sub_add_cancel hj'
  by_cases h : a ≤ s*b
  · have h₁ := pow_le_pow_left₀ ha h (8-j)
    have h₂ : s^(8-j) ≤ s^6 := pow_le_pow_right₀ hs (by omega)
    calc
      _ ≤ (s*b)^(8-j)*b^j := mul_le_mul_of_nonneg_right h₁ (pow_nonneg hb _)
      _ = s^(8-j)*b^8 := by rw [mul_pow,mul_assoc,← pow_add,hsum]
      _ ≤ s^6*b^8 := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hb _)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have hba : b ≤ a/s := (le_div_iff₀ hs0).2
      (by rw [mul_comm]; exact (lt_of_not_ge h).le)
    have h₁ := pow_le_pow_left₀ hb hba j
    have h₂ : s^2 ≤ s^j := pow_le_pow_right₀ hs hj
    calc
      _ ≤ a^(8-j)*(a/s)^j := mul_le_mul_of_nonneg_left h₁ (pow_nonneg ha _)
      _ = a^8/s^j := by rw [div_pow,← mul_div_assoc,← pow_add,hsum]
      _ ≤ a^8/s^2 := div_le_div_of_nonneg_left (pow_nonneg ha _) (pow_pos hs0 _) h₂
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

lemma signed_mixed_power_scaled (a b s : ℝ) (hs : 1 ≤ s)
    (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 8) :
    a^(8-j)*b^j ≤ a^8/s^2+s^6*b^8 := by
  calc
    _ ≤ |a^(8-j)*b^j| := le_abs_self _
    _ = |a|^(8-j)*|b|^j := by rw [abs_mul,abs_pow,abs_pow]
    _ ≤ |a|^8/s^2+s^6*|b|^8 :=
      mixed_power_scaled _ _ _ (abs_nonneg _) (abs_nonneg _) hs j hj hj'
    _ = _ := by rw [abs_pow_eight,abs_pow_eight]

/-- Taylor expansion, retaining the linear term for conditional centering. -/
theorem pow_eight_taylor_le (a b s : ℝ) (hs : 1 ≤ s) :
    (a+b)^8 ≤ a^8+8*a^7*b+247*(a^8/s^2+s^6*b^8) := by
  have h2 := signed_mixed_power_scaled a b s hs 2 (by decide) (by decide)
  have h3 := signed_mixed_power_scaled a b s hs 3 (by decide) (by decide)
  have h4 := signed_mixed_power_scaled a b s hs 4 (by decide) (by decide)
  have h5 := signed_mixed_power_scaled a b s hs 5 (by decide) (by decide)
  have h6 := signed_mixed_power_scaled a b s hs 6 (by decide) (by decide)
  have h7 := signed_mixed_power_scaled a b s hs 7 (by decide) (by decide)
  have h8 := signed_mixed_power_scaled a b s hs 8 (by decide) (by decide)
  norm_num at h2 h3 h4 h5 h6 h7 h8
  nlinarith only [h2,h3,h4,h5,h6,h7,h8]

/-- Choose the Taylor parameter proportional to sqrt(n+1). The
coefficient of the previous eighth moment is at most 1+1/(n+1). -/
theorem pow_eight_taylor_time (a b : ℝ) (n : ℕ) :
    (a+b)^8 ≤ (1+1/((n:ℝ)+1))*a^8 + 8*a^7*b +
      4294967296*((n:ℝ)+1)^3*b^8 := by
  let t : ℝ := (n:ℝ)+1
  let s := Real.sqrt (256*t)
  have ht : 1 ≤ t := by
    dsimp [t]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have ht0 : 0 < t := by linarith
  have hst : 1 ≤ 256*t := by linarith
  have hs : 1 ≤ s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hst
  have hs2 : s^2 = 256*t := Real.sq_sqrt (by positivity)
  have hs6 : s^6 = 256^3*t^3 := by
    calc
      s^6 = (s^2)^3 := by ring
      _ = _ := by rw [hs2,mul_pow]
  have hc : 247*(a^8/(256*t)) ≤ a^8/t := by
    rw [show 247*(a^8/(256*t)) = (247/256)*(a^8/t) by
      field_simp [ht0.ne']]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (247:ℝ)/256 ≤ 1)
      (by positivity : 0 ≤ a^8/t)).trans_eq (one_mul _)
  have hd : 247*(256^3*t^3*b^8) ≤ 4294967296*t^3*b^8 := by
    have h := mul_le_mul_of_nonneg_right
      (by norm_num : (247:ℝ)*256^3 ≤ 4294967296)
      (by positivity : 0 ≤ t^3*b^8)
    simpa only [mul_assoc] using h
  have h := pow_eight_taylor_le a b s hs
  rw [hs2,hs6] at h
  change _ ≤ (1+1/t)*a^8+8*a^7*b+4294967296*t^3*b^8
  calc
    _ ≤ a^8+8*a^7*b+(247*(a^8/(256*t))+247*(256^3*t^3*b^8)) := by
      simpa only [mul_add] using h
    _ ≤ a^8+8*a^7*b+(a^8/t+4294967296*t^3*b^8) := by
      gcongr
    _ = _ := by ring

/-- The scalar induction has precisely fourth-power growth. -/
lemma fourth_power_recurrence (n : ℕ) :
    (1+1/((n:ℝ)+1))*(n:ℝ)^4+((n:ℝ)+1)^3 ≤ ((n:ℝ)+1)^4 := by
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hd : 0 < (n:ℝ)+1 := by positivity
  have h : (n:ℝ)^4/((n:ℝ)+1) ≤ (n:ℝ)^3 := by
    apply (div_le_iff₀ hd).2
    nlinarith only [pow_nonneg hn 3]
  calc
    _ = (n:ℝ)^4+(n:ℝ)^4/((n:ℝ)+1)+((n:ℝ)+1)^3 := by ring
    _ ≤ (n:ℝ)^4+(n:ℝ)^3+((n:ℝ)+1)^3 := by
      gcongr
    _ ≤ _ := by nlinarith only [hn,sq_nonneg (n:ℝ),pow_nonneg hn 3]

/-- Integrated Taylor recurrence for a centered-increment process.
The product cancellation is proved from the conditional expectation
below, so no moment-growth hypothesis is placed on the process. -/
theorem terminal_eighth_moment_of_cancellation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M d : ℕ → Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hzero : ∀ x, M 0 x = 0)
    (hstep : ∀ n x, M (n+1) x = M n x+d n x)
    (hM : ∀ n, Integrable (fun x => M n x^8) μ)
    (hd : ∀ n, Integrable (fun x => d n x^8) μ)
    (hmix : ∀ n, Integrable (fun x => M n x^7*d n x) μ)
    (hcancel : ∀ n, (∫ x, M n x^7*d n x ∂μ) = 0)
    (hbound : ∀ n, (∫ x, d n x^8 ∂μ) ≤ K) :
    ∀ n, (∫ x, M n x^8 ∂μ) ≤ 4294967296*K*(n:ℝ)^4 := by
  intro n
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
    let t : ℝ := (n:ℝ)+1
    have ht : 0 < t := by dsimp [t]; positivity
    have hc : 0 ≤ 1+1/t := add_nonneg zero_le_one (div_nonneg zero_le_one ht.le)
    have hC : 0 ≤ 4294967296*t^3 := by positivity
    have hmaj : Integrable
        (fun x => (1+1/t)*M n x^8+8*(M n x^7*d n x)+
          (4294967296*t^3)*d n x^8) μ :=
      (((hM n).const_mul _).add ((hmix n).const_mul _)).add ((hd n).const_mul _)
    calc
      _ ≤ ∫ x, (1+1/t)*M n x^8+8*(M n x^7*d n x)+
          (4294967296*t^3)*d n x^8 ∂μ := by
        apply integral_mono_ae (hM (n+1)) hmaj
        exact ae_of_all _ fun x => by
          change M (n+1) x^8 ≤ _
          rw [hstep n x]
          simpa only [t,mul_assoc] using pow_eight_taylor_time (M n x) (d n x) n
      _ = (∫ x, (1+1/t)*M n x^8+8*(M n x^7*d n x) ∂μ) +
          ∫ x, (4294967296*t^3)*d n x^8 ∂μ :=
        integral_add (((hM n).const_mul _).add ((hmix n).const_mul _))
          ((hd n).const_mul _)
      _ = ((∫ x, (1+1/t)*M n x^8 ∂μ) + ∫ x, 8*(M n x^7*d n x) ∂μ) +
          ∫ x, (4294967296*t^3)*d n x^8 ∂μ := by
        rw [integral_add ((hM n).const_mul _) ((hmix n).const_mul _)]
      _ = (1+1/t)*(∫ x, M n x^8 ∂μ)+(4294967296*t^3)*(∫ x, d n x^8 ∂μ) := by
        rw [integral_const_mul,integral_const_mul,integral_const_mul,hcancel,mul_zero,add_zero]
      _ ≤ (1+1/t)*(4294967296*K*(n:ℝ)^4)+(4294967296*t^3)*K :=
        add_le_add (mul_le_mul_of_nonneg_left ih hc) (mul_le_mul_of_nonneg_left (hbound n) hC)
      _ = (4294967296*K)*((1+1/t)*(n:ℝ)^4+t^3) := by ring
      _ ≤ (4294967296*K)*t^4 := mul_le_mul_of_nonneg_left
        (fourth_power_recurrence n) (by positivity)
      _ = _ := by simp [t,Nat.cast_succ]

/-- The Taylor linear term has zero expectation for genuinely
conditionally centered increments on any finite probability space. -/
theorem integral_linear_term_eq_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (f d : Ω → ℝ) (hf : StronglyMeasurable[m] f)
    (hd : Integrable d μ) (hprod : Integrable (fun x => f x^7*d x) μ)
    (hcenter : μ[d | m] =ᵐ[μ] 0) :
    (∫ x, f x^7*d x ∂μ) = 0 := by
  have hp : StronglyMeasurable[m] (fun x => f x^7) :=
    (hf.measurable.pow_const 7).stronglyMeasurable
  have hce := condExp_mul_of_stronglyMeasurable_left hp hprod hd
  have he : μ[(fun x => f x^7) * d | m] =ᵐ[μ] 0 := by
    filter_upwards [hce,hcenter] with x h1 h2
    simpa only [Pi.mul_apply,Pi.zero_apply,h2,mul_zero] using h1
  change (∫ x, ((fun x => f x^7) * d) x ∂μ) = 0
  rw [← integral_condExp hm]
  exact (integral_congr_ae he).trans (integral_zero _ _)

lemma abs_mixed_linear_le (a b : ℝ) :
    |a^7*b| ≤ a^8+b^8 := by
  rw [abs_mul,abs_pow]
  by_cases h : |a| ≤ |b|
  · calc
      _ ≤ |b|^7*|b| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) h 7) (abs_nonneg b)
      _ = b^8 := by rw [← pow_succ,abs_pow_eight]
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · calc
      _ ≤ |a|^7*|a| :=
        mul_le_mul_of_nonneg_left (le_of_not_ge h) (pow_nonneg (abs_nonneg _) _)
      _ = a^8 := by rw [← pow_succ,abs_pow_eight]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

lemma integrable_eighth_power {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 8 μ) :
    Integrable (fun x => f x^8) μ := by
  have h := hf.integrable_norm_pow (p := 8) (by decide)
  simpa only [Real.norm_eq_abs,abs_pow_eight] using h

/-- The terminal moment theorem applied to a genuine discrete martingale.
The only quantitative input is the uniform eighth moment of its increments.
In particular, the cancellation is not an additional assumption. -/
theorem terminal_eighth_moment_martingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M F μ) (hm : ∀ n, MemLp (M n) 8 μ)
    (hzero : ∀ x, M 0 x = 0) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ n, (∫ x, (M (n+1) x-M n x)^8 ∂μ) ≤ K) :
    ∀ n, (∫ x, M n x^8 ∂μ) ≤ 4294967296*K*(n:ℝ)^4 := by
  let d : ℕ → Ω → ℝ := fun n x => M (n+1) x-M n x
  have hmem (n : ℕ) : MemLp (d n) 8 μ := (hm (n+1)).sub (hm n)
  have hint (n : ℕ) : Integrable (fun x => M n x^7*d n x) μ := by
    have hf : StronglyMeasurable (M n) :=
      (hM.stronglyMeasurable n).mono (F.le n)
    have hD : StronglyMeasurable (d n) :=
      ((hM.stronglyMeasurable (n+1)).mono (F.le (n+1))).sub hf
    apply ((integrable_eighth_power (hm n)).add
      (integrable_eighth_power (hmem n))).mono'
      ((hf.measurable.pow_const 7).mul hD.measurable).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact abs_mixed_linear_le _ _
  have hcenter (n : ℕ) : μ[d n | F n] =ᵐ[μ] 0 := by
    change μ[M (n+1)-M n | F n] =ᵐ[μ] 0
    filter_upwards [condExp_sub (hM.integrable (n+1)) (hM.integrable n) (F n),
      hM.condExp_ae_eq (Nat.le_succ n),hM.condExp_ae_eq (le_refl n)] with x h₀ h₁ h₂
    simpa only [Pi.sub_apply,Pi.zero_apply,h₁,h₂,sub_self] using h₀
  apply terminal_eighth_moment_of_cancellation μ M d K hK hzero
    (fun n x => by dsimp [d]; ring)
    (fun n => integrable_eighth_power (hm n))
    (fun n => integrable_eighth_power (hmem n)) hint
  · intro n
    exact integral_linear_term_eq_zero μ (F n) (F.le n) (M n) (d n)
      (hM.stronglyMeasurable n) ((hmem n).integrable (by norm_num)) (hint n) (hcenter n)
  · exact hbound

end

end SquareIce.Analysis.O2DiscreteEighthMoment
