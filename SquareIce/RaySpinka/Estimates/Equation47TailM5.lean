import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Moments.Basic

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.RaySpinka.Equation47M5

noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- The fundamental-theorem calculation used in the exponential layer-cake formula. -/
lemma integral_exp_mul_deriv (a x : ℝ) :
    (∫ t in (0 : ℝ)..x, a * Real.exp (a * t)) = Real.exp (a * x) - 1 := by
  have D : ∀ y : ℝ, HasDerivAt (fun z : ℝ => Real.exp (a * z))
      (a * Real.exp (a * y)) y := by
    intro y
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (a * y)).comp y ((hasDerivAt_id y).const_mul a)
  rw [intervalIntegral.integral_deriv_eq_sub' (f := fun z : ℝ => Real.exp (a * z))]
  · simp
  · exact funext fun y => (D y).deriv
  · exact fun y _ => (D y).differentiableAt
  · exact continuous_const.mul
      (Real.continuous_exp.comp (continuous_const_mul a)) |>.continuousOn

/-- The explicit improper exponential integral on the positive half-line. -/
lemma integral_exp_mul_Ioi_zero {a : ℝ} (ha : a < 0) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (a * t)) = -a⁻¹ := by
  rw [integral_exp_mul_Ioi ha 0]
  simp only [mul_zero, Real.exp_zero, neg_div]
  simp only [one_div]


/-- Exponential tails give a finite, explicit layer-cake bound for the exponential moment
with the constant one subtracted.  All measures are genuine measures; no finite enumeration
or default value is used. -/
lemma lintegral_exp_sub_one_le_of_tail [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω)
    {A c lam : ℝ} (hA : 0 ≤ A) (_hc : 0 < c) (hlam : 0 < lam) (hlc : lam < c)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ X ω} ≤ A * Real.exp (-c * t)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω) - 1) ∂μ) ≤
      ENNReal.ofReal (A * lam / (c - lam)) := by
  let g : ℝ → ℝ := fun t => lam * Real.exp (lam * t)
  have hgint : ∀ t > 0, IntervalIntegrable g volume 0 t := by
    intro t ht
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const_mul lam))).intervalIntegrable 0 t
  have hgn : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ g t := by
    filter_upwards with t
    exact mul_nonneg hlam.le (Real.exp_pos _).le
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul μ
    (f := X) (g := g) (Eventually.of_forall hX0) hX.aemeasurable hgint hgn
  simp_rw [g, integral_exp_mul_deriv] at hlayer
  rw [hlayer]
  have hpoint : ∀ t : ℝ, 0 ≤ t →
      μ {ω | t ≤ X ω} * ENNReal.ofReal (lam * Real.exp (lam * t)) ≤
        ENNReal.ofReal (A * lam * Real.exp ((lam - c) * t)) := by
    intro t ht
    calc
      μ {ω | t ≤ X ω} * ENNReal.ofReal (lam * Real.exp (lam * t)) =
          ENNReal.ofReal (μ.real {ω | t ≤ X ω}) *
            ENNReal.ofReal (lam * Real.exp (lam * t)) := by rw [ofReal_measureReal]
      _ ≤ ENNReal.ofReal (A * Real.exp (-c * t)) *
            ENNReal.ofReal (lam * Real.exp (lam * t)) := by
          gcongr
          exact htail t ht
      _ = ENNReal.ofReal (A * lam * Real.exp ((lam - c) * t)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_pos _).le)]
          congr 1
          rw [show (lam - c) * t = lam * t + -c * t by ring, Real.exp_add]
          ring
  calc
    (∫⁻ t in Set.Ioi 0, μ {ω | t ≤ X ω} *
        ENNReal.ofReal (lam * Real.exp (lam * t))) ≤
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (A * lam * Real.exp ((lam - c) * t)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        exact hpoint t ht.le
    _ = ENNReal.ofReal (∫ t in Set.Ioi 0, A * lam * Real.exp ((lam - c) * t)) := by
        have hi : IntegrableOn (fun t : ℝ => A * lam * Real.exp ((lam - c) * t))
            (Set.Ioi 0) := (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
        symm
        exact ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun t => by positivity)
    _ = ENNReal.ofReal (A * lam / (c - lam)) := by
        rw [integral_const_mul, integral_exp_mul_Ioi_zero (by linarith)]
        congr 1
        rw [div_eq_mul_inv, show c - lam = -(lam - c) by ring, inv_neg]


/-- A nonnegative random variable whose upper tail is bounded by `A * exp (-c * t)` has
an integrable exponential moment at every tilt `0 < lam < c`, with the explicit bound
`mgf X μ lam ≤ 1 + A * lam / (c - lam)`. -/
theorem integrable_exp_mul_and_mgf_le_of_tail [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω)
    {A c lam : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hlam : 0 < lam) (hlc : lam < c)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ X ω} ≤ A * Real.exp (-c * t)) :
    Integrable (fun ω => Real.exp (lam * X ω)) μ ∧
      mgf X μ lam ≤ 1 + A * lam / (c - lam) := by
  have hbound := lintegral_exp_sub_one_le_of_tail hX hX0 hA hc hlam hlc htail
  have hminus0 : ∀ ω, 0 ≤ Real.exp (lam * X ω) - 1 := by
    intro ω
    have hx : 0 ≤ lam * X ω := mul_nonneg hlam.le (hX0 ω)
    exact sub_nonneg.mpr (Real.one_le_exp hx)
  have hminusM : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (lam * X ω) - 1)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((Real.measurable_exp.comp (hX.const_mul lam)).sub measurable_const).aemeasurable
  have hleft : (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω) - 1) ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hi0 := integrable_toReal_of_lintegral_ne_top hminusM hleft
  have hiMinus : Integrable (fun ω => Real.exp (lam * X ω) - 1) μ := by
    convert hi0 using 1
    ext ω
    exact (ENNReal.toReal_ofReal (hminus0 ω)).symm
  have hiExp : Integrable (fun ω => Real.exp (lam * X ω)) μ := by
    have heq : (fun ω => Real.exp (lam * X ω)) =
        (fun ω => (Real.exp (lam * X ω) - 1) + 1) := by
      funext ω
      ring
    rw [heq]
    exact hiMinus.add (integrable_const (1 : ℝ))
  refine ⟨hiExp, ?_⟩
  have hK : 0 ≤ A * lam / (c - lam) := div_nonneg (mul_nonneg hA hlam.le) (by linarith)
  have hIntMinus : (∫ ω, Real.exp (lam * X ω) - 1 ∂μ) ≤ A * lam / (c - lam) := by
    have heq := ofReal_integral_eq_lintegral_ofReal hiMinus (Eventually.of_forall hminus0)
    apply (ENNReal.ofReal_le_ofReal_iff hK).mp
    rw [heq]
    exact hbound
  calc
    mgf X μ lam = ∫ ω, Real.exp (lam * X ω) ∂μ := rfl
    _ = 1 + ∫ ω, Real.exp (lam * X ω) - 1 ∂μ := by
      rw [integral_sub hiExp (integrable_const (1 : ℝ))]
      simp
    _ ≤ 1 + A * lam / (c - lam) := add_le_add_right hIntMinus 1


/-- Odd integer thresholds suffice for an all-real exponential tail.  The quarter-rate
and the extra factor `exp c` are deliberate crude constants; they avoid any hidden
choice of a dominating law. -/
theorem real_tail_of_nat_odd_threshold [IsProbabilityMeasure μ]
    {N : Ω → ℕ} {C c u : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (hodd : ∀ t : ℕ, μ.real {ω | 2 * t + 1 ≤ N ω} ≤ C * Real.exp (-c * t))
    (_hu : 0 ≤ u) :
    μ.real {ω | u ≤ (N ω : ℝ)} ≤
      (2 * C * Real.exp c) * Real.exp (-(c / 4) * u) := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  by_cases hu2 : u ≤ 2
  · have hprob : μ.real {ω | u ≤ (N ω : ℝ)} ≤ 1 := by
      have hmono := measureReal_mono (μ := μ) (s₁ := {ω | u ≤ (N ω : ℝ)})
        (s₂ := Set.univ) (Set.subset_univ _) (measure_ne_top _ _)
      calc
        _ ≤ μ.real Set.univ := hmono
        _ = 1 := by simp
    have hexp : 1 ≤ Real.exp c * Real.exp (-(c / 4) * u) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have hu' : (c / 4) * u ≤ c / 2 := by nlinarith
      linarith
    have h2C : (1 : ℝ) ≤ 2 * C := by linarith
    have hprod := mul_le_mul h2C hexp (by positivity) (by positivity)
    apply hprob.trans
    calc
      (1 : ℝ) ≤ (2 * C) * (Real.exp c * Real.exp (-(c / 4) * u)) := by
        simpa only [one_mul] using hprod
      _ = (2 * C * Real.exp c) * Real.exp (-(c / 4) * u) := by ring
  · have hu2' : 2 ≤ u := le_of_not_ge hu2
    let t : ℕ := Nat.floor (u / 4)
    have ht_upper : (t : ℝ) ≤ u / 4 := Nat.floor_le (by positivity)
    have ht_lower : u / 4 < (t : ℝ) + 1 := by
      simpa only [t, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (u / 4)
    have hthreshold : ((2 * t + 1 : ℕ) : ℝ) ≤ u := by
      push_cast
      linarith
    have hsub : {ω | u ≤ (N ω : ℝ)} ⊆ {ω | 2 * t + 1 ≤ N ω} := by
      intro ω hω
      have hreal : ((2 * t + 1 : ℕ) : ℝ) ≤ (N ω : ℝ) := hthreshold.trans hω
      exact_mod_cast hreal
    have hfirst : μ.real {ω | u ≤ (N ω : ℝ)} ≤ C * Real.exp (-c * t) := by
      apply (measureReal_mono hsub (measure_ne_top _ _)).trans
      exact hodd t
    have hexp : Real.exp (-c * t) ≤ Real.exp c * Real.exp (-(c / 4) * u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc0 : 0 ≤ c := hc.le
      nlinarith
    apply hfirst.trans
    calc
      C * Real.exp (-c * t) ≤ C * (Real.exp c * Real.exp (-(c / 4) * u)) :=
        mul_le_mul_of_nonneg_left hexp hC0.le
      _ ≤ (2 * C * Real.exp c) * Real.exp (-(c / 4) * u) := by
        have he : 0 < Real.exp c * Real.exp (-(c / 4) * u) := by positivity
        nlinarith

/-- The tail-to-MGF theorem specialized to the exact odd-threshold form of the
Ray--Spinka scale-loss estimate. -/
theorem integrable_exp_mul_and_mgf_le_of_nat_odd_threshold [IsProbabilityMeasure μ]
    {N : Ω → ℕ} (hN : Measurable (fun ω => (N ω : ℝ)))
    {C c lam : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hlam : 0 < lam) (hlc : lam < c / 4)
    (hodd : ∀ t : ℕ, μ.real {ω | 2 * t + 1 ≤ N ω} ≤ C * Real.exp (-c * t)) :
    Integrable (fun ω => Real.exp (lam * (N ω : ℝ))) μ ∧
      mgf (fun ω => (N ω : ℝ)) μ lam ≤
        1 + (2 * C * Real.exp c) * lam / (c / 4 - lam) := by
  apply integrable_exp_mul_and_mgf_le_of_tail hN (fun ω => Nat.cast_nonneg _)
    (by positivity) (by linarith) hlam hlc
  intro u hu
  exact real_tail_of_nat_odd_threshold hC hc hodd hu

end

end SquareIce.RaySpinka.Equation47M5
