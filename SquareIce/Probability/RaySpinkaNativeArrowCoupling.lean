/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaLimitCoupling
import SquareIce.InfiniteVolume.Basic

/-! Basic coupling estimates and arrow observations used in local mixing. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

/-- Cauchy--Schwarz for a scalar observable dominated by a product of square
roots. The hypotheses are explicitly ae hypotheses, so the result also applies
on a good path-space event represented by a restricted measure. -/
theorem abs_integral_le_sqrt_integral_mul_sqrt_integral
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {e A B : Ω → ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ)
    (hA0 : 0 ≤ᵐ[μ] A) (hB0 : 0 ≤ᵐ[μ] B)
    (he : ∀ᵐ x ∂μ, |e x| ≤ Real.sqrt (A x) * Real.sqrt (B x)) :
    |∫ x, e x ∂μ| ≤
      Real.sqrt (∫ x, A x ∂μ) * Real.sqrt (∫ x, B x ∂μ) := by
  let X : Ω → ℝ := fun x => Real.sqrt (A x)
  let Y : Ω → ℝ := fun x => Real.sqrt (B x)
  have hXmeas : AEStronglyMeasurable X μ :=
    hA.aemeasurable.sqrt.aestronglyMeasurable
  have hYmeas : AEStronglyMeasurable Y μ :=
    hB.aemeasurable.sqrt.aestronglyMeasurable
  have hXsq : (fun x => X x ^ 2) =ᵐ[μ] A := by
    filter_upwards [hA0] with x hx
    exact Real.sq_sqrt hx
  have hYsq : (fun x => Y x ^ 2) =ᵐ[μ] B := by
    filter_upwards [hB0] with x hx
    exact Real.sq_sqrt hx
  have hXi : Integrable (fun x => X x ^ 2) μ := hA.congr hXsq.symm
  have hYi : Integrable (fun x => Y x ^ 2) μ := hB.congr hYsq.symm
  have hX : MemLp X 2 μ := (memLp_two_iff_integrable_sq hXmeas).2 hXi
  have hY : MemLp Y 2 μ := (memLp_two_iff_integrable_sq hYmeas).2 hYi
  have hprod : Integrable (X * Y) μ := hX.integrable_mul hY
  have hmajor0 : ‖∫ x, e x ∂μ‖ ≤ ∫ x, (X * Y) x ∂μ := by
    apply norm_integral_le_of_norm_le (f := e) (g := X * Y) hprod
    simpa only [Pi.mul_apply, Real.norm_eq_abs, X, Y] using he
  have hmajor : |∫ x, e x ∂μ| ≤ ∫ x, X x * Y x ∂μ := by
    simpa only [Real.norm_eq_abs, Pi.mul_apply] using hmajor0
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (f := X) (g := Y)
    (ae_of_all _ (fun x => Real.sqrt_nonneg _))
    (ae_of_all _ (fun x => Real.sqrt_nonneg _))
    (by simpa only [ENNReal.ofReal_ofNat] using hX)
    (by simpa only [ENNReal.ofReal_ofNat] using hY)
  have hXpow : (fun x => X x ^ (2 : ℝ)) =ᵐ[μ] A := by
    filter_upwards [hA0] with x hx
    rw [Real.rpow_two]
    exact Real.sq_sqrt hx
  have hYpow : (fun x => Y x ^ (2 : ℝ)) =ᵐ[μ] B := by
    filter_upwards [hB0] with x hx
    rw [Real.rpow_two]
    exact Real.sq_sqrt hx
  have hXint : (∫ x, X x ^ (2 : ℝ) ∂μ) = ∫ x, A x ∂μ :=
    integral_congr_ae hXpow
  have hYint : (∫ x, Y x ^ (2 : ℝ) ∂μ) = ∫ x, B x ∂μ :=
    integral_congr_ae hYpow
  rw [hXint, hYint] at hcs
  exact hmajor.trans (by simpa only [Real.sqrt_eq_rpow] using hcs)

end
end SquareIce.InfiniteVolume.StationaryCellTrial

namespace SquareIce.RaySpinka.CovarianceL4

open SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exact covariance error for a coupling with a factored mixed moment. -/
theorem integral_covariance_eq_coupled_difference
    {μ : Measure Ω} {γ : Measure (Ω × Ω)} (F H : Ω → ℝ)
    (hF : AEStronglyMeasurable F μ) (hH : AEStronglyMeasurable H μ)
    (hfirst : γ.map Prod.fst = μ)
    (hint₁ : Integrable (fun z => F z.1 * H z.1) γ)
    (hint₂ : Integrable (fun z => F z.2 * H z.1) γ)
    (hcross : (∫ z, F z.2 * H z.1 ∂γ) = (∫ ω, F ω ∂μ) * ∫ ω, H ω ∂μ) :
    (∫ ω, F ω * H ω ∂μ) - (∫ ω, F ω ∂μ) * (∫ ω, H ω ∂μ) =
      ∫ z, (F z.1 - F z.2) * H z.1 ∂γ := by
  have hmap : (∫ z, F z.1 * H z.1 ∂γ) = ∫ ω, F ω * H ω ∂μ := by
    calc
      (∫ z, F z.1 * H z.1 ∂γ) = ∫ ω, F ω * H ω ∂γ.map Prod.fst := by
        symm
        apply integral_map measurable_fst.aemeasurable
        rw [hfirst]
        exact hF.mul hH
      _ = _ := by rw [hfirst]
  rw [← hmap, ← hcross, ← integral_sub hint₁ hint₂]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by ring

/-- Fourth-moment coupling bound with the literal failure mass. -/
theorem abs_coupled_difference_le_fourth_moments
    {γ : Measure (Ω × Ω)} [IsFiniteMeasure γ]
    (F H : Ω → ℝ) (A : Set (Ω × Ω)) (hA : MeasurableSet A)
    (hF₁ : MemLp (fun z => F z.1) 4 γ) (hF₂ : MemLp (fun z => F z.2) 4 γ)
    (hH₁ : MemLp (fun z => H z.1) 4 γ)
    (hagree : ∀ z ∉ A, F z.1 = F z.2) :
    |∫ z, (F z.1 - F z.2) * H z.1 ∂γ| ≤
      Real.sqrt (Real.sqrt (∫ z, (F z.1 - F z.2) ^ 4 ∂γ) *
        Real.sqrt (∫ z, H z.1 ^ 4 ∂γ)) * Real.sqrt (γ.real A) := by
  let D : Ω × Ω → ℝ := fun z => F z.1 - F z.2
  let Y : Ω × Ω → ℝ := fun z => H z.1
  let Z : Ω × Ω → ℝ := A.indicator (fun _ => 1)
  have hD4 : MemLp D 4 γ := hF₁.sub hF₂
  have hD4i : Integrable (fun z => D z ^ 4) γ := by
    have h := hD4.integrable_norm_pow (p := 4) (by norm_num)
    convert h using 1
    funext z
    simp only [Real.norm_eq_abs]
    calc
      D z ^ 4 = (D z ^ 2) ^ 2 := by ring
      _ = (|D z| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |D z| ^ 4 := by ring
  have hY4i : Integrable (fun z => Y z ^ 4) γ := by
    have h := hH₁.integrable_norm_pow (p := 4) (by norm_num)
    convert h using 1
    funext z
    simp only [Real.norm_eq_abs]
    calc
      Y z ^ 4 = (Y z ^ 2) ^ 2 := by ring
      _ = (|Y z| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |Y z| ^ 4 := by ring
  have hD2 : MemLp (fun z => D z ^ 2) 2 γ := by
    apply (memLp_two_iff_integrable_sq (hD4.1.pow 2)).2
    convert hD4i using 1
    funext z
    change (D z ^ 2) ^ 2 = D z ^ 4
    ring
  have hY2 : MemLp (fun z => Y z ^ 2) 2 γ := by
    apply (memLp_two_iff_integrable_sq (hH₁.1.pow 2)).2
    convert hY4i using 1
    funext z
    change (Y z ^ 2) ^ 2 = Y z ^ 4
    ring
  have hDY2 : Integrable (fun z => (D z * Y z) ^ 2) γ := by
    have h := hD2.integrable_mul hY2
    have heq : ((fun z => D z ^ 2) * (fun z => Y z ^ 2)) =
        (fun z => (D z * Y z) ^ 2) := by
      funext z
      simp only [Pi.mul_apply, mul_pow]
    rw [heq] at h
    exact h
  have hZsq : (fun z => Z z ^ 2) = A.indicator (fun _ => (1 : ℝ)) := by
    funext z
    by_cases hz : z ∈ A <;> simp [Z, Set.indicator_of_mem, Set.indicator_of_notMem, hz]
  have hZi : Integrable (fun z => Z z ^ 2) γ := by
    rw [hZsq]
    exact (integrable_const 1).indicator hA
  have hfirst := abs_integral_le_sqrt_integral_mul_sqrt_integral
    (μ := γ) (e := fun z => D z * Y z)
    (A := fun z => (D z * Y z) ^ 2) (B := fun z => Z z ^ 2)
    hDY2 hZi (ae_of_all _ fun z => sq_nonneg _) (ae_of_all _ fun z => sq_nonneg _) (by
      filter_upwards [] with z
      by_cases hz : z ∈ A
      · simp [Z, hz, Real.sqrt_sq_eq_abs, abs_mul]
      · have hzero : D z = 0 := sub_eq_zero.mpr (hagree z hz)
        simp [Z, hz, hzero])
  have hZint : (∫ z, Z z ^ 2 ∂γ) = γ.real A := by
    rw [hZsq]
    exact integral_indicator_one hA
  rw [hZint] at hfirst
  have hsecond0 := abs_integral_le_sqrt_integral_mul_sqrt_integral
    (μ := γ) (e := fun z => (D z * Y z) ^ 2)
    (A := fun z => D z ^ 4) (B := fun z => Y z ^ 4)
    hD4i hY4i (ae_of_all _ fun z => by positivity) (ae_of_all _ fun z => by positivity) (by
      filter_upwards [] with z
      rw [show D z ^ 4 = (D z ^ 2) ^ 2 by ring,
        show Y z ^ 4 = (Y z ^ 2) ^ 2 by ring,
        Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
        abs_of_nonneg (sq_nonneg (D z)), abs_of_nonneg (sq_nonneg (Y z))]
      rw [abs_of_nonneg (sq_nonneg (D z * Y z)), mul_pow])
  have hsecond : (∫ z, (D z * Y z) ^ 2 ∂γ) ≤
      Real.sqrt (∫ z, D z ^ 4 ∂γ) * Real.sqrt (∫ z, Y z ^ 4 ∂γ) := by
    have hnonneg : 0 ≤ ∫ z, (D z * Y z) ^ 2 ∂γ := integral_nonneg fun z => sq_nonneg _
    rw [abs_of_nonneg hnonneg] at hsecond0
    exact hsecond0
  calc
    |∫ z, (F z.1 - F z.2) * H z.1 ∂γ| = |∫ z, D z * Y z ∂γ| := rfl
    _ ≤ Real.sqrt (∫ z, (D z * Y z) ^ 2 ∂γ) * Real.sqrt (γ.real A) := hfirst
    _ ≤ Real.sqrt (Real.sqrt (∫ z, D z ^ 4 ∂γ) * Real.sqrt (∫ z, Y z ^ 4 ∂γ)) *
        Real.sqrt (γ.real A) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsecond) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.sqrt (∫ z, (F z.1 - F z.2) ^ 4 ∂γ) *
        Real.sqrt (∫ z, H z.1 ^ 4 ∂γ)) * Real.sqrt (γ.real A) := rfl

/-- Independence gives precisely the mixed-moment factorization used by the
coupling identity.  No independence of the two observables under one copy is
asserted. -/
theorem coupled_mixed_integral_of_indep
    {μ : Measure Ω} {γ : Measure (Ω × Ω)} (F H : Ω → ℝ)
    (hF : AEStronglyMeasurable F μ) (hH : AEStronglyMeasurable H μ)
    (hfirst : γ.map Prod.fst = μ) (hsecond : γ.map Prod.snd = μ)
    (hind : IndepFun (fun z : Ω × Ω => H z.1) (fun z => F z.2) γ) :
    (∫ z, F z.2 * H z.1 ∂γ) = (∫ ω, F ω ∂μ) * ∫ ω, H ω ∂μ := by
  have hFmap : AEStronglyMeasurable F (γ.map Prod.snd) := by rwa [hsecond]
  have hHmap : AEStronglyMeasurable H (γ.map Prod.fst) := by rwa [hfirst]
  have hFγ : AEStronglyMeasurable (fun z : Ω × Ω => F z.2) γ := by
    change AEStronglyMeasurable (F ∘ Prod.snd) γ
    exact hFmap.comp_aemeasurable measurable_snd.aemeasurable
  have hHγ : AEStronglyMeasurable (fun z : Ω × Ω => H z.1) γ := by
    change AEStronglyMeasurable (H ∘ Prod.fst) γ
    exact hHmap.comp_aemeasurable measurable_fst.aemeasurable
  have hfactor := hind.integral_fun_mul_eq_mul_integral hHγ hFγ
  have hmeanF : (∫ z, F z.2 ∂γ) = ∫ ω, F ω ∂μ := by
    calc
      (∫ z, F z.2 ∂γ) = ∫ ω, F ω ∂γ.map Prod.snd := by
        symm
        apply integral_map measurable_snd.aemeasurable
        rw [hsecond]
        exact hF
      _ = _ := by rw [hsecond]
  have hmeanH : (∫ z, H z.1 ∂γ) = ∫ ω, H ω ∂μ := by
    calc
      (∫ z, H z.1 ∂γ) = ∫ ω, H ω ∂γ.map Prod.fst := by
        symm
        apply integral_map measurable_fst.aemeasurable
        rw [hfirst]
        exact hH
      _ = _ := by rw [hfirst]
  calc
    (∫ z, F z.2 * H z.1 ∂γ) = ∫ z, H z.1 * F z.2 ∂γ := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => mul_comm _ _
    _ = (∫ z, H z.1 ∂γ) * ∫ z, F z.2 ∂γ := hfactor
    _ = (∫ ω, F ω ∂μ) * ∫ ω, H ω ∂μ := by rw [hmeanF, hmeanH, mul_comm]

/-- Absolute covariance on one common law, from the exact two marginals and
independence of the original `H` copy from the coupled `F` copy. -/
theorem abs_covariance_le_of_failure_fourth_moments
    {μ : Measure Ω} {γ : Measure (Ω × Ω)} [IsFiniteMeasure γ]
    (F H : Ω → ℝ) (A : Set (Ω × Ω)) (hA : MeasurableSet A)
    (hfirst : γ.map Prod.fst = μ) (hsecond : γ.map Prod.snd = μ)
    (hF : MemLp F 4 μ) (hH : MemLp H 4 μ)
    (hind : IndepFun (fun z : Ω × Ω => H z.1) (fun z => F z.2) γ)
    (hagree : ∀ z ∉ A, F z.1 = F z.2) :
    |(∫ ω, F ω * H ω ∂μ) - (∫ ω, F ω ∂μ) * (∫ ω, H ω ∂μ)| ≤
      Real.sqrt (Real.sqrt (∫ z, (F z.1 - F z.2) ^ 4 ∂γ) *
        Real.sqrt (∫ z, H z.1 ^ 4 ∂γ)) * Real.sqrt (γ.real A) := by
  have hFmap₁ : MemLp F 4 (γ.map Prod.fst) := by rwa [hfirst]
  have hFmap₂ : MemLp F 4 (γ.map Prod.snd) := by rwa [hsecond]
  have hHmap₁ : MemLp H 4 (γ.map Prod.fst) := by rwa [hfirst]
  have hF₁ : MemLp (fun z => F z.1) 4 γ := by
    change MemLp (F ∘ Prod.fst) 4 γ
    exact hFmap₁.comp_of_map measurable_fst.aemeasurable
  have hF₂ : MemLp (fun z => F z.2) 4 γ := by
    change MemLp (F ∘ Prod.snd) 4 γ
    exact hFmap₂.comp_of_map measurable_snd.aemeasurable
  have hH₁ : MemLp (fun z => H z.1) 4 γ := by
    change MemLp (H ∘ Prod.fst) 4 γ
    exact hHmap₁.comp_of_map measurable_fst.aemeasurable
  have hint₁ : Integrable (fun z => F z.1 * H z.1) γ :=
    (hF₁.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
      (hH₁.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  have hint₂ : Integrable (fun z => F z.2 * H z.1) γ :=
    (hF₂.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
      (hH₁.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
  have hcross := coupled_mixed_integral_of_indep F H hF.1 hH.1 hfirst hsecond hind
  rw [integral_covariance_eq_coupled_difference F H hF.1 hH.1 hfirst hint₁ hint₂ hcross]
  exact abs_coupled_difference_le_fourth_moments F H A hA hF₁ hF₂ hH₁ hagree

private theorem abs_four (a : ℝ) : |a| ^ 4 = a ^ 4 := by
  calc
    |a| ^ 4 = (|a| ^ 2) ^ 2 := by ring
    _ = (a ^ 2) ^ 2 := by rw [sq_abs]
    _ = a ^ 4 := by ring

/-- The two common marginals control the coupled difference fourth moment. -/
theorem integral_coupled_sub_four_le_sixteen
    {μ : Measure Ω} {γ : Measure (Ω × Ω)} (F : Ω → ℝ)
    (hfirst : γ.map Prod.fst = μ) (hsecond : γ.map Prod.snd = μ)
    (hF : MemLp F 4 μ) :
    (∫ z, (F z.1 - F z.2) ^ 4 ∂γ) ≤ 16 * ∫ ω, F ω ^ 4 ∂μ := by
  have hFmap₁ : MemLp F 4 (γ.map Prod.fst) := by rwa [hfirst]
  have hFmap₂ : MemLp F 4 (γ.map Prod.snd) := by rwa [hsecond]
  have hF₁ : MemLp (fun z => F z.1) 4 γ := by
    change MemLp (F ∘ Prod.fst) 4 γ
    exact hFmap₁.comp_of_map measurable_fst.aemeasurable
  have hF₂ : MemLp (fun z => F z.2) 4 γ := by
    change MemLp (F ∘ Prod.snd) 4 γ
    exact hFmap₂.comp_of_map measurable_snd.aemeasurable
  have hF₁i : Integrable (fun z => F z.1 ^ 4) γ := by
    have h := hF₁.integrable_norm_pow (p := 4) (by norm_num)
    convert h using 1
    funext z
    exact (abs_four (F z.1)).symm
  have hF₂i : Integrable (fun z => F z.2 ^ 4) γ := by
    have h := hF₂.integrable_norm_pow (p := 4) (by norm_num)
    convert h using 1
    funext z
    exact (abs_four (F z.2)).symm
  have hDi : Integrable (fun z => (F z.1 - F z.2) ^ 4) γ := by
    have h := (hF₁.sub hF₂).integrable_norm_pow (p := 4) (by norm_num)
    convert h using 1
    funext z
    exact (abs_four (F z.1 - F z.2)).symm
  have hpoint (z : Ω × Ω) : (F z.1 - F z.2) ^ 4 ≤
      8 * (F z.1 ^ 4 + F z.2 ^ 4) := by
    calc
      (F z.1 - F z.2) ^ 4 = |F z.1 - F z.2| ^ 4 := (abs_four _).symm
      _ ≤ (|F z.1| + |F z.2|) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 4
      _ ≤ 2 ^ (4 - 1) * (|F z.1| ^ 4 + |F z.2| ^ 4) :=
        add_pow_le (abs_nonneg _) (abs_nonneg _) 4
      _ = 8 * (F z.1 ^ 4 + F z.2 ^ 4) := by rw [abs_four, abs_four]; norm_num
  have hmain := integral_mono hDi ((hF₁i.add hF₂i).const_mul 8) hpoint
  have hmap₁ : (∫ z, F z.1 ^ 4 ∂γ) = ∫ ω, F ω ^ 4 ∂μ := by
    calc
      (∫ z, F z.1 ^ 4 ∂γ) = ∫ ω, F ω ^ 4 ∂γ.map Prod.fst := by
        symm
        apply integral_map measurable_fst.aemeasurable
        rw [hfirst]
        exact hF.1.pow 4
      _ = _ := by rw [hfirst]
  have hmap₂ : (∫ z, F z.2 ^ 4 ∂γ) = ∫ ω, F ω ^ 4 ∂μ := by
    calc
      (∫ z, F z.2 ^ 4 ∂γ) = ∫ ω, F ω ^ 4 ∂γ.map Prod.snd := by
        symm
        apply integral_map measurable_snd.aemeasurable
        rw [hsecond]
        exact hF.1.pow 4
      _ = _ := by rw [hsecond]
  simp only [Pi.add_apply] at hmain
  rw [integral_const_mul, integral_add hF₁i hF₂i, hmap₁, hmap₂] at hmain
  nlinarith

/-- Simplified common-marginal covariance bound: two fourth-root moment
factors and the square root of the agreement-failure probability. -/
theorem abs_covariance_le_two_mul_moment_mul_sqrt_failure
    {μ : Measure Ω} {γ : Measure (Ω × Ω)} [IsFiniteMeasure γ]
    (F H : Ω → ℝ) (A : Set (Ω × Ω)) (hA : MeasurableSet A)
    (hfirst : γ.map Prod.fst = μ) (hsecond : γ.map Prod.snd = μ)
    (hF : MemLp F 4 μ) (hH : MemLp H 4 μ)
    (hind : IndepFun (fun z : Ω × Ω => H z.1) (fun z => F z.2) γ)
    (hagree : ∀ z ∉ A, F z.1 = F z.2) :
    |(∫ ω, F ω * H ω ∂μ) - (∫ ω, F ω ∂μ) * (∫ ω, H ω ∂μ)| ≤
      2 * Real.sqrt (Real.sqrt (∫ ω, F ω ^ 4 ∂μ) *
        Real.sqrt (∫ ω, H ω ^ 4 ∂μ)) * Real.sqrt (γ.real A) := by
  have hmain := abs_covariance_le_of_failure_fourth_moments F H A hA hfirst hsecond
    hF hH hind hagree
  have hD := integral_coupled_sub_four_le_sixteen F hfirst hsecond hF
  have hY : (∫ z, H z.1 ^ 4 ∂γ) = ∫ ω, H ω ^ 4 ∂μ := by
    calc
      (∫ z, H z.1 ^ 4 ∂γ) = ∫ ω, H ω ^ 4 ∂γ.map Prod.fst := by
        symm
        apply integral_map measurable_fst.aemeasurable
        rw [hfirst]
        exact hH.1.pow 4
      _ = _ := by rw [hfirst]
  rw [hY] at hmain
  have hsqrt16 : Real.sqrt (16 * ∫ ω, F ω ^ 4 ∂μ) =
      4 * Real.sqrt (∫ ω, F ω ^ 4 ∂μ) := by
    rw [show 16 * (∫ ω, F ω ^ 4 ∂μ) = (4 : ℝ) ^ 2 * (∫ ω, F ω ^ 4 ∂μ) by ring,
      Real.sqrt_mul (sq_nonneg (4 : ℝ)), Real.sqrt_sq_eq_abs]
    norm_num
  have hsimplify : Real.sqrt (Real.sqrt (16 * ∫ ω, F ω ^ 4 ∂μ) *
      Real.sqrt (∫ ω, H ω ^ 4 ∂μ)) =
      2 * Real.sqrt (Real.sqrt (∫ ω, F ω ^ 4 ∂μ) *
        Real.sqrt (∫ ω, H ω ^ 4 ∂μ)) := by
    rw [hsqrt16, show 4 * Real.sqrt (∫ ω, F ω ^ 4 ∂μ) *
      Real.sqrt (∫ ω, H ω ^ 4 ∂μ) = 4 * (Real.sqrt (∫ ω, F ω ^ 4 ∂μ) *
        Real.sqrt (∫ ω, H ω ^ 4 ∂μ)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  calc
    |(∫ ω, F ω * H ω ∂μ) - (∫ ω, F ω ∂μ) * (∫ ω, H ω ∂μ)| ≤
        Real.sqrt (Real.sqrt (∫ z, (F z.1 - F z.2) ^ 4 ∂γ) *
          Real.sqrt (∫ ω, H ω ^ 4 ∂μ)) * Real.sqrt (γ.real A) := hmain
    _ ≤ Real.sqrt (Real.sqrt (16 * ∫ ω, F ω ^ 4 ∂μ) *
          Real.sqrt (∫ ω, H ω ^ 4 ∂μ)) * Real.sqrt (γ.real A) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hD) (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (Real.sqrt (∫ ω, F ω ^ 4 ∂μ) *
          Real.sqrt (∫ ω, H ω ^ 4 ∂μ)) * Real.sqrt (γ.real A) := by rw [hsimplify]
/-- Native exterior-coupling covariance estimate for a local observable and an
observable of the retained exterior.  The only statistical input is the actual
full-field coupling and its pointwise disagreement rates. -/
theorem abs_covariance_le_of_exteriorCoupling
    {ι α : Type*} [Countable ι] [Finite α]
    [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α] [BorelSpace α]
    {μ : ProbabilityMeasure (ι → α)} {D C : Set ι} {r : ι → ℝ}
    (c : LimitCoupling.ExteriorCoupling μ μ D C r)
    (I : Finset ι) (F H : (ι → α) → ℝ)
    (He : (↥(D \ C) → α) → ℝ) (hHe : Measurable He)
    (hHdef : ∀ ω, H ω = He (fun s : ↥(D \ C) => ω s.1))
    (hFmeas : Measurable F) (hF4 : MemLp F 4 μ) (hH4 : MemLp H 4 μ)
    (hlocal : ∀ ω η, (∀ v ∈ I, ω v = η v) → F ω = F η) :
    |(∫ ω, F ω * H ω ∂(μ : Measure (ι → α))) -
        (∫ ω, F ω ∂(μ : Measure (ι → α))) *
          (∫ ω, H ω ∂(μ : Measure (ι → α)))| ≤
      2 * Real.sqrt (Real.sqrt (∫ ω, F ω ^ 4 ∂(μ : Measure (ι → α))) *
        Real.sqrt (∫ ω, H ω ^ 4 ∂(μ : Measure (ι → α)))) *
        Real.sqrt (∑ v ∈ I, r v) := by
  let A : Set ((ι → α) × (ι → α)) := finiteDisagreement I
  have hA : MeasurableSet A := by
    apply Finset.measurableSet_biUnion
    intro v hv
    exact (LimitCoupling.isClopen_disagreementAt (A := α) v).1.measurableSet
  have hmass : (c.law : Measure ((ι → α) × (ι → α))).real A ≤ ∑ v ∈ I, r v := by
    calc
      (c.law : Measure ((ι → α) × (ι → α))).real A ≤
          ∑ v ∈ I, (c.law : Measure ((ι → α) × (ι → α))).real
            (LimitCoupling.disagreementAt (A := α) v) :=
        measureReal_biUnion_finset_le I _
      _ ≤ ∑ v ∈ I, r v := by
        apply Finset.sum_le_sum
        intro v hv
        exact c.disagreement_le v
  have hagree : ∀ z ∉ A, F z.1 = F z.2 := by
    intro z hz
    apply hlocal
    intro v hv
    by_contra hne
    apply hz
    change z ∈ ⋃ v ∈ I, LimitCoupling.disagreementAt (A := α) v
    simp only [Set.mem_iUnion]
    exact ⟨v, ⟨hv, hne⟩⟩
  have hind : IndepFun (fun z : (ι → α) × (ι → α) => H z.1)
      (fun z => F z.2) (c.law : Measure ((ι → α) × (ι → α))) := by
    have hi := c.independent.comp hHe hFmeas
    change IndepFun
      (He ∘ (fun (z : (ι → α) × (ι → α)) (s : ↥(D \ C)) => z.1 s.1))
      (F ∘ Prod.snd) (c.law : Measure ((ι → α) × (ι → α))) at hi
    apply hi.congr
    · exact ae_of_all _ fun z => by
        simp only [Function.comp_apply]
        exact (hHdef z.1).symm
    · exact ae_of_all _ fun z => rfl
  have hfirst : (c.law : Measure ((ι → α) × (ι → α))).map Prod.fst =
      (μ : Measure (ι → α)) := congrArg ProbabilityMeasure.toMeasure c.map_fst
  have hsecond : (c.law : Measure ((ι → α) × (ι → α))).map Prod.snd =
      (μ : Measure (ι → α)) := congrArg ProbabilityMeasure.toMeasure c.map_snd
  have hmain := abs_covariance_le_two_mul_moment_mul_sqrt_failure F H A hA hfirst hsecond
    hF4 hH4 hind hagree
  exact hmain.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmass)
    (by positivity : 0 ≤ 2 * Real.sqrt (Real.sqrt (∫ ω, F ω ^ 4 ∂(μ : Measure (ι → α))) *
      Real.sqrt (∫ ω, H ω ^ 4 ∂(μ : Measure (ι → α))))))


end
end SquareIce.RaySpinka.CovarianceL4


namespace SquareIce.RaySpinka.NativeCellCovariance

open SquareIce Environment InfiniteVolume

noncomputable section

local instance nativeArrowCovariancePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Finite lattice cube of radius `R` about `z`. -/
def colorCube (z : Lattice) (R : ℕ) : Finset Lattice :=
  ((Finset.Icc (-(R : ℤ)) (R : ℤ)).product
    (Finset.Icc (-(R : ℤ)) (R : ℤ))).image (· + z)

lemma mem_colorCube {z x : Lattice} {R : ℕ} :
    x ∈ colorCube z R ↔
      |x.1 - z.1| ≤ (R : ℤ) ∧ |x.2 - z.2| ≤ (R : ℤ) := by
  classical
  constructor
  · intro hx
    rw [colorCube, Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' := (Finset.mem_product).1 hy
    have hy₁ := (Finset.mem_Icc).1 hy'.1
    have hy₂ := (Finset.mem_Icc).1 hy'.2
    simp only [Prod.fst_add, Prod.snd_add]
    constructor <;> rw [abs_le] <;> constructor <;> omega
  · rintro ⟨hx₁, hx₂⟩
    rw [colorCube, Finset.mem_image]
    refine ⟨x - z, ?_, by simp⟩
    apply (Finset.mem_product).2
    rw [abs_le] at hx₁ hx₂
    simp only [Prod.fst_sub, Prod.snd_sub]
    constructor <;> apply (Finset.mem_Icc).2 <;> constructor <;> omega

/-- One signed-arrow coordinate on which two environments can disagree. -/
def arrowDisagreementAt (q : Axis × Lattice) : Set (Environment × Environment) :=
  {z | arrow q.1 z.1 q.2 ≠ arrow q.1 z.2 q.2}

lemma measurableSet_arrowDisagreementAt (q : Axis × Lattice) :
    MeasurableSet (arrowDisagreementAt q) := by
  exact (measurableSet_eq_fun
    ((measurable_arrow q.1 q.2).comp measurable_fst)
    ((measurable_arrow q.1 q.2).comp measurable_snd)).compl

/-- A full-field coupling of one stationary square-ice law, with the exact
exterior-independence and arrow-disagreement controls used in local mixing. -/
structure NativeExteriorCoupling (D : StationaryModel) (E C : Set (Axis × Lattice))
    (r : Axis × Lattice → ℝ) where
  law : ProbabilityMeasure (Environment × Environment)
  map_fst : (law : Measure (Environment × Environment)).map Prod.fst = D.π
  map_snd : (law : Measure (Environment × Environment)).map Prod.snd = D.π
  independent : IndepFun
    (fun (z : Environment × Environment) (q : ↥(E \ C)) => arrow q.1.1 z.1 q.1.2)
    Prod.snd (law : Measure (Environment × Environment))
  disagreement_le : ∀ q, (law : Measure (Environment × Environment)).real
    (arrowDisagreementAt q) ≤ r q

/-- Finite-arrow disagreement event for a native exterior coupling. -/
def finiteArrowDisagreement (I : Finset (Axis × Lattice)) : Set (Environment × Environment) :=
  ⋃ q ∈ I, arrowDisagreementAt q

/-- Covariance on the common native square-ice law, from arrow-locality and an
actual exterior coupling. -/
theorem abs_covariance_le_of_nativeExteriorCoupling
    (D : StationaryModel) {E C : Set (Axis × Lattice)} {r : Axis × Lattice → ℝ}
    (c : NativeExteriorCoupling D E C r)
    (I : Finset (Axis × Lattice)) (F H : Environment → ℝ)
    (He : (↥(E \ C) → ℤ) → ℝ) (hHe : Measurable He)
    (hHdef : ∀ ω, H ω = He (fun q : ↥(E \ C) => arrow q.1.1 ω q.1.2))
    (hFmeas : Measurable F) (hF4 : MemLp F 4 D.π) (hH4 : MemLp H 4 D.π)
    (hlocal : ∀ ω η, (∀ q ∈ I, arrow q.1 ω q.2 = arrow q.1 η q.2) →
      F ω = F η) :
    |(∫ ω, F ω * H ω ∂D.π) - (∫ ω, F ω ∂D.π) * (∫ ω, H ω ∂D.π)| ≤
      2 * Real.sqrt (Real.sqrt (∫ ω, F ω ^ 4 ∂D.π) *
        Real.sqrt (∫ ω, H ω ^ 4 ∂D.π)) * Real.sqrt (∑ q ∈ I, r q) := by
  let A : Set (Environment × Environment) := finiteArrowDisagreement I
  have hA : MeasurableSet A := by
    apply Finset.measurableSet_biUnion
    intro q hq
    exact measurableSet_arrowDisagreementAt q
  have hmass : (c.law : Measure (Environment × Environment)).real A ≤ ∑ q ∈ I, r q := by
    calc
      (c.law : Measure (Environment × Environment)).real A ≤
          ∑ q ∈ I, (c.law : Measure (Environment × Environment)).real
            (arrowDisagreementAt q) := measureReal_biUnion_finset_le I _
      _ ≤ ∑ q ∈ I, r q := by
        apply Finset.sum_le_sum
        intro q hq
        exact c.disagreement_le q
  have hagree : ∀ z ∉ A, F z.1 = F z.2 := by
    intro z hz
    apply hlocal
    intro q hq
    by_contra hne
    apply hz
    change z ∈ ⋃ q ∈ I, arrowDisagreementAt q
    simp only [Set.mem_iUnion]
    exact ⟨q, ⟨hq, hne⟩⟩
  have hind : IndepFun (fun z : Environment × Environment => H z.1)
      (fun z => F z.2) (c.law : Measure (Environment × Environment)) := by
    have hi := c.independent.comp hHe hFmeas
    change IndepFun
      (He ∘ (fun (z : Environment × Environment) (q : ↥(E \ C)) =>
        arrow q.1.1 z.1 q.1.2)) (F ∘ Prod.snd)
      (c.law : Measure (Environment × Environment)) at hi
    apply hi.congr
    · exact ae_of_all _ fun z => by
        simp only [Function.comp_apply]
        exact (hHdef z.1).symm
    · exact ae_of_all _ fun z => rfl
  have hmain := CovarianceL4.abs_covariance_le_two_mul_moment_mul_sqrt_failure
    F H A hA c.map_fst c.map_snd hF4 hH4 hind hagree
  exact hmain.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmass)
    (by positivity : 0 ≤ 2 * Real.sqrt (Real.sqrt (∫ ω, F ω ^ 4 ∂D.π) *
      Real.sqrt (∫ ω, H ω ^ 4 ∂D.π))))

/-- Exterior representation of an arrow-local observable on the native model. -/
noncomputable def exteriorArrowLocalObservable (J : Finset (Axis × Lattice))
    (E : Set (Axis × Lattice)) (hJ : ∀ q ∈ J, q ∈ E) (H : Environment → ℝ)
    (e : ↥E → ℤ) : ℝ :=
  let k : (J → ℤ) → ℝ := fun v =>
    if h : ∃ ω : Environment, ∀ q : J, arrow q.1.1 ω q.1.2 = v q then
      H (Classical.choose h) else 0
  k (fun q => e ⟨q.1, hJ q.1 q.2⟩)

lemma measurable_exteriorArrowLocalObservable (J : Finset (Axis × Lattice))
    (E : Set (Axis × Lattice)) (hJ : ∀ q ∈ J, q ∈ E) (H : Environment → ℝ) :
    Measurable (exteriorArrowLocalObservable J E hJ H) := by
  let k : (J → ℤ) → ℝ := fun v =>
    if h : ∃ ω : Environment, ∀ q : J, arrow q.1.1 ω q.1.2 = v q then
      H (Classical.choose h) else 0
  change Measurable (fun (e : ↥E → ℤ) =>
    k (fun (q : J) => e ⟨q.1, hJ q.1 q.2⟩))
  exact (measurable_of_countable k).comp
    (measurable_pi_lambda _ (fun (q : J) =>
      measurable_pi_apply (⟨q.1, hJ q.1 q.2⟩ : ↥E)))

lemma exteriorArrowLocalObservable_eq_of_local (J : Finset (Axis × Lattice))
    (E : Set (Axis × Lattice)) (hJ : ∀ q ∈ J, q ∈ E) (H : Environment → ℝ)
    (hlocal : ∀ ω η : Environment,
      (∀ q ∈ J, arrow q.1 ω q.2 = arrow q.1 η q.2) → H ω = H η)
    (ω : Environment) :
    exteriorArrowLocalObservable J E hJ H
      (fun q : ↥E => arrow q.1.1 ω q.1.2) = H ω := by
  let k : (J → ℤ) → ℝ := fun v =>
    if h : ∃ ω : Environment, ∀ q : J, arrow q.1.1 ω q.1.2 = v q then
      H (Classical.choose h) else 0
  change k (fun q => arrow q.1.1 ω q.1.2) = H ω
  have hex : ∃ η : Environment, ∀ q : J, arrow q.1.1 η q.1.2 = arrow q.1.1 ω q.1.2 :=
    ⟨ω, fun _ => rfl⟩
  change (if h : ∃ η : Environment, ∀ q : J,
    arrow q.1.1 η q.1.2 = arrow q.1.1 ω q.1.2 then H (Classical.choose h) else 0) = H ω
  rw [dif_pos hex]
  apply hlocal
  intro q hq
  exact Classical.choose_spec hex ⟨q, hq⟩

/-- Signed-arrow observation box, with both arrow directions at every vertex. -/
def arrowObservationBox (z : Lattice) (R : ℕ) : Finset (Axis × Lattice) :=
  Finset.univ.product (colorCube z R)

end
end SquareIce.RaySpinka.NativeCellCovariance
