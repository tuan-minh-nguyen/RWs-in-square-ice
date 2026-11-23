import Mathlib

/-!
# Localized translation tails of finite-regularity inverse Fourier kernels

The translation argument is adapted from roos-j/lean-spherical (Apache-2.0),
commit f0dde64dcef87118c1d1dc9253e039da8f3f0482.  The new output-set
restriction and final Hörmander-exterior statements are project-local additions.
-/

open scoped BigOperators FourierTransform
open Filter MeasureTheory Set FourierTransform

namespace LocalizedMikhlin

/-- The finite-dimensional real Euclidean space used by the Fourier API. -/
abbrev Euclidean (d : Nat) := EuclideanSpace ℝ (Fin d)

noncomputable section

set_option maxHeartbeats 800000

/-- The usual Euclidean Hörmander exterior, with a strict factor-two inclusion
expressed using closed norm inequalities. -/
def euclideanHoermanderExterior {d : Nat} (h : Euclidean d) : Set (Euclidean d) :=
  {x | 2 * ‖h‖ ≤ ‖x‖}

lemma measurableSet_euclideanHoermanderExterior {d : Nat} (h : Euclidean d) :
    MeasurableSet (euclideanHoermanderExterior h) :=
  (isClosed_le continuous_const continuous_norm).measurableSet

/-- Integrability of the translation difference and its quantitative global
bound are proved together.  This avoids inferring integrability from the value
of a Bochner integral (which is zero by convention when not integrable). -/
theorem integrable_norm_sub_translate_and_integral_le
    {d : Nat} (f : Euclidean d → ℂ) (hf : ContDiff ℝ 1 f)
    (hdf : Integrable (fderiv ℝ f) volume) (h : Euclidean d) :
    Integrable (fun x => ‖f (x + h) - f x‖) volume ∧
      (∫ x : Euclidean d, ‖f (x + h) - f x‖) ≤
        ‖h‖ * ∫ x : Euclidean d, ‖fderiv ℝ f x‖ := by
  let D : Euclidean d → ℝ := fun x => ‖fderiv ℝ f x‖
  let F : ℝ × Euclidean d → ℝ := fun z => ‖h‖ * D (z.2 + z.1 • h)
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hDcont : Continuous D := (hf.continuous_fderiv (by norm_num)).norm
  have hFcont : Continuous F := by
    apply continuous_const.mul
    exact hDcont.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  have hFmeas : AEStronglyMeasurable F (μ.prod volume) := hFcont.aestronglyMeasurable
  have hFfiber (t : ℝ) : Integrable (fun x : Euclidean d => F (t, x)) volume := by
    change Integrable (fun x : Euclidean d => ‖h‖ * D (x + t • h)) volume
    exact (hdf.norm.comp_add_right (t • h)).const_mul _
  have hFfiber_norm (t : ℝ) :
      (∫ x : Euclidean d, ‖F (t, x)‖) = ‖h‖ * ∫ x : Euclidean d, D x := by
    change (∫ x : Euclidean d, ‖‖h‖ * D (x + t • h)‖) = _
    calc
      (∫ x : Euclidean d, ‖‖h‖ * D (x + t • h)‖) =
          ∫ x : Euclidean d, ‖h‖ * D (x + t • h) := by
        apply integral_congr_ae
        filter_upwards with x
        exact Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by rw [integral_const_mul, integral_add_right_eq_self]
  have hFprod : Integrable F (μ.prod volume) := by
    apply (integrable_prod_iff hFmeas).mpr
    constructor
    · filter_upwards with t
      exact hFfiber t
    · have hconst : Integrable (fun _ : ℝ => ‖h‖ * ∫ x : Euclidean d, D x) μ := by
        change IntegrableOn (fun _ : ℝ => ‖h‖ * ∫ x : Euclidean d, D x)
          (Ioc (0 : ℝ) 1) volume
        exact integrableOn_const (measure_Ioc_lt_top.ne)
      rw [show (fun t : ℝ => ∫ x : Euclidean d, ‖F (t, x)‖) =
          fun _ : ℝ => ‖h‖ * ∫ x : Euclidean d, D x by
        funext t
        exact hFfiber_norm t]
      exact hconst
  have hswap :
      (∫ t : ℝ, ∫ x : Euclidean d, F (t, x) ∂volume ∂μ) =
        ∫ x : Euclidean d, ∫ t : ℝ, F (t, x) ∂μ ∂volume :=
    integral_integral_swap hFprod
  have hright : (∫ x : Euclidean d, ∫ t : ℝ, F (t, x) ∂μ) =
      ‖h‖ * ∫ x : Euclidean d, D x := by
    rw [← hswap]
    have hleft : (fun t : ℝ => ∫ x : Euclidean d, F (t, x)) =
        fun _ : ℝ => ‖h‖ * ∫ x : Euclidean d, D x := by
      funext t
      calc
        (∫ x : Euclidean d, F (t, x)) = ∫ x : Euclidean d, ‖F (t, x)‖ := by
          apply integral_congr_ae
          filter_upwards with x
          exact (Real.norm_of_nonneg
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
        _ = _ := hFfiber_norm t
    rw [hleft]
    change (∫ t in Ioc (0 : ℝ) 1, ‖h‖ * ∫ x : Euclidean d, D x) = _
    rw [setIntegral_const]
    have hvol : volume.real (Ioc (0 : ℝ) 1) = 1 := by
      rw [Measure.real, Real.volume_Ioc]
      norm_num
    rw [hvol]
    simp
  have hpoint (x : Euclidean d) :
      ‖f (x + h) - f x‖ ≤ ∫ t : ℝ in (0 : ℝ)..1, F (t, x) := by
    have hline_cont : Continuous (fun t : ℝ => f (x + t • h)) :=
      hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hline_diff : DifferentiableOn ℝ (fun t : ℝ => f (x + t • h))
        (Ioo (0 : ℝ) 1) := by
      intro t _
      simpa [Function.comp_def] using
        ((hf.differentiable (by norm_num)).differentiableAt.comp t
          ((hasDerivAt_const t x).add
            ((hasDerivAt_id t).smul_const h)).differentiableAt).differentiableWithinAt
    have hline := norm_sub_le_integral_of_norm_deriv_le_of_le
      (B := fun t : ℝ => F (t, x)) zero_le_one hline_cont.continuousOn hline_diff
    apply (by simpa using hline)
    · exact Filter.Eventually.of_forall (fun t _ _ => by
        have hline_deriv : HasDerivAt (fun u : ℝ => f (x + u • h))
            (fderiv ℝ f (x + t • h) h) t := by
          simpa [Function.comp_def] using
            ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt
              t ((hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const h)))
        change ‖deriv (fun u : ℝ => f (x + u • h)) t‖ ≤ F (t, x)
        rw [hline_deriv.deriv]
        change ‖fderiv ℝ f (x + t • h) h‖ ≤ ‖h‖ * D (x + t • h)
        exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by simp [D, mul_comm]))
    · exact (hFcont.comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => x))).intervalIntegrable 0 1
  have hpoint' : ∀ x : Euclidean d, ‖f (x + h) - f x‖ ≤ ∫ t : ℝ, F (t, x) ∂μ := by
    intro x
    rw [show (∫ t : ℝ, F (t, x) ∂μ) = ∫ t : ℝ in (Ioc (0 : ℝ) 1), F (t, x) by rfl,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact hpoint x
  have hright_int : Integrable (fun x : Euclidean d => ∫ t : ℝ, F (t, x) ∂μ) volume :=
    hFprod.integral_prod_right
  have hleft_int : Integrable (fun x : Euclidean d => ‖f (x + h) - f x‖) volume := by
    refine hright_int.mono' ?_ ?_
    · exact ((hf.continuous.comp
          (continuous_id.add (continuous_const : Continuous fun _ : Euclidean d => h))).sub
        hf.continuous).norm.aestronglyMeasurable
    · filter_upwards with x
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hpoint' x
  refine ⟨hleft_int, ?_⟩
  calc
    (∫ x : Euclidean d, ‖f (x + h) - f x‖) ≤
        ∫ x : Euclidean d, ∫ t : ℝ, F (t, x) ∂μ :=
      integral_mono_ae hleft_int hright_int (Filter.Eventually.of_forall hpoint')
    _ = ‖h‖ * ∫ x : Euclidean d, D x := hright
    _ = _ := by rfl

/-- Global Euclidean translation estimate, with no assumption that `f` itself
is integrable. -/
theorem integral_norm_sub_translate_le_norm_mul_integral_norm_fderiv
    {d : Nat} (f : Euclidean d → ℂ) (hf : ContDiff ℝ 1 f)
    (hdf : Integrable (fderiv ℝ f) volume) (h : Euclidean d) :
    (∫ x : Euclidean d, ‖f (x + h) - f x‖) ≤
      ‖h‖ * ∫ x : Euclidean d, ‖fderiv ℝ f x‖ :=
  (integrable_norm_sub_translate_and_integral_le f hf hdf h).2

/-- The derivative bound remains valid after restriction to any measurable
output set.  Lebesgue measure on `Euclidean d` is the measure throughout. -/
theorem integralOn_norm_sub_translate_le_norm_mul_integral_norm_fderiv
    {d : Nat} (f : Euclidean d → ℂ) (hf : ContDiff ℝ 1 f)
    (hdf : Integrable (fderiv ℝ f) volume) (h : Euclidean d)
    (E : Set (Euclidean d)) (_hE : MeasurableSet E) :
    (∫ x in E, ‖f (x + h) - f x‖) ≤
      ‖h‖ * ∫ x : Euclidean d, ‖fderiv ℝ f x‖ := by
  have hdata := integrable_norm_sub_translate_and_integral_le f hf hdf h
  calc
    (∫ x in E, ‖f (x + h) - f x‖) ≤ ∫ x in Set.univ, ‖f (x + h) - f x‖ := by
      exact setIntegral_mono_set hdata.1.integrableOn
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (by
        filter_upwards with x
        intro _
        exact Set.mem_univ x)
    _ = ∫ x, ‖f (x + h) - f x‖ := by rw [Measure.restrict_univ]
    _ ≤ _ := hdata.2

/-- Localized Hörmander translation estimate with the exact displacement and
first-derivative hypotheses; no finite spatial cutoff is inserted. -/
theorem integralOn_hoermanderExterior_norm_sub_translate_le
    {d : Nat} (f : Euclidean d → ℂ) (hf : ContDiff ℝ 1 f)
    (hdf : Integrable (fderiv ℝ f) volume) (h : Euclidean d) :
    (∫ x in euclideanHoermanderExterior h, ‖f (x + h) - f x‖) ≤
      ‖h‖ * ∫ x : Euclidean d, ‖fderiv ℝ f x‖ :=
  integralOn_norm_sub_translate_le_norm_mul_integral_norm_fderiv f hf hdf h _
    (measurableSet_euclideanHoermanderExterior h)


/-- The finite derivative `L¹` sum used by order-`N` Fourier integration by
parts.  The factor `2^N` is the one in the public spherical proof. -/
def compactFourierIBPConstant {d N : Nat} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace Complex E]
    (ψ : Euclidean d → E) : Real :=
  (2 : Real) ^ N * ∑ n ∈ Finset.range (N + 1), ∫ ξ, ‖iteratedFDeriv Real n ψ ξ‖

/-- Order-`N` inverse-Fourier decay under explicit derivative-integrability
hypotheses. -/
theorem pow_norm_fourierInv_le_compactFourierIBPConstant
    {d N : Nat} {E : Type*} [NormedAddCommGroup E] [NormedSpace Complex E]
    (ψ : Euclidean d → E) (hψ : ContDiff Real N ψ)
    (hψ_int : ∀ n ≤ N, Integrable (fun ξ => ‖iteratedFDeriv Real n ψ ξ‖))
    (x : Euclidean d) :
    ‖x‖ ^ N * ‖𝓕⁻ ψ x‖ ≤ compactFourierIBPConstant (N := N) ψ := by
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le
    (f := ψ) (K := 0) (N := N) hψ
    (fun k n hk hn => by
      have hk' : k = 0 := by simpa using hk
      subst k
      simpa using hψ_int n (by simpa using hn))
    (k := 0) (n := N) (by simp) (by simp) (-x)
  rw [Finset.sum_product, Finset.sum_range_one] at h
  simpa [compactFourierIBPConstant, Real.fourierInv_eq_fourier_neg] using h

/-- Compact support supplies all derivative integrability needed for decay. -/
theorem compact_cN_fourierInv_decay
    {d N : Nat} {E : Type*} [NormedAddCommGroup E] [NormedSpace Complex E]
    (ψ : Euclidean d → E) (hψ : ContDiff Real N ψ)
    (hψ_supp : HasCompactSupport ψ) :
    ∃ A : Real, ∀ x : Euclidean d, ‖x‖ ^ N * ‖𝓕⁻ ψ x‖ ≤ A := by
  refine ⟨compactFourierIBPConstant (N := N) ψ, fun x =>
    pow_norm_fourierInv_le_compactFourierIBPConstant ψ hψ ?_ x⟩
  intro n hn
  have hcont : Continuous (iteratedFDeriv Real n ψ) :=
    hψ.continuous_iteratedFDeriv (by exact_mod_cast hn)
  simpa using ((hcont.integrable_of_hasCompactSupport (μ := volume)
    (hψ_supp.iteratedFDeriv n)).norm)

/-- A bounded kernel with power decay of order strictly larger than the
ambient dimension is integrable for volume measure. -/
theorem integrable_of_uniform_and_power_decay
    {d N : Nat} {E : Type*} [NormedAddCommGroup E]
    {f : Euclidean d → E} (hNd : d < N)
    (hf_meas : AEStronglyMeasurable f volume)
    {A B : Real} (hB : ∀ x, ‖f x‖ ≤ B)
    (hA : ∀ x, ‖x‖ ^ N * ‖f x‖ ≤ A) : Integrable f volume := by
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le d) hNd
  have hBnonneg : 0 ≤ B := (norm_nonneg (f 0)).trans (hB 0)
  have hAnonneg : 0 ≤ A := by simpa [Nat.ne_of_gt hNpos] using hA 0
  have hdim : (Module.finrank Real (Euclidean d) : Real) < (N : Real) := by
    simpa using (show (d : Real) < (N : Real) by exact_mod_cast hNd)
  have hweight : Integrable (fun x : Euclidean d => (1 + ‖x‖) ^ (-(N : Real))) volume :=
    integrable_one_add_norm hdim
  refine (hweight.const_mul ((2 : Real) ^ N * (B + A))).mono' hf_meas ?_
  filter_upwards with x
  have hpoint : ‖f x‖ ≤ (2 : Real) ^ N * (B + A) * (1 + ‖x‖) ^ (-(N : Real)) := by
    simpa using (pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := N)
      (norm_nonneg x) (norm_nonneg (f x)) (hB x) (by simpa using hA x))
  have hnonneg : 0 ≤ (2 : Real) ^ N * (B + A) * (1 + ‖x‖) ^ (-(N : Real)) := by
    positivity
  simpa [smul_eq_mul, abs_of_nonneg hnonneg] using hpoint

/-- Compact `C^N` regularity with `N > d` makes the inverse-Fourier kernel
integrable. -/
theorem compact_cN_fourierInv_integrable
    {d N : Nat} {E : Type*} [NormedAddCommGroup E] [NormedSpace Complex E]
    (ψ : Euclidean d → E) (hψ : ContDiff Real N ψ)
    (hψ_supp : HasCompactSupport ψ) (hNd : d < N) : Integrable (𝓕⁻ ψ) volume := by
  have hψ_int : Integrable ψ volume :=
    hψ.continuous.integrable_of_hasCompactSupport (μ := volume) hψ_supp
  have hFcont : Continuous (𝓕 ψ) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL Real).continuous₂ hψ_int
  have hKcont : Continuous (𝓕⁻ ψ) := by
    have hEq : 𝓕⁻ ψ = fun x => 𝓕 ψ (-x) := by
      funext x
      exact Real.fourierInv_eq_fourier_neg ψ x
    rw [hEq]
    exact hFcont.comp continuous_neg
  rcases compact_cN_fourierInv_decay ψ hψ hψ_supp with ⟨A, hA⟩
  apply integrable_of_uniform_and_power_decay hNd hKcont.aestronglyMeasurable
  · intro x
    rw [Real.fourierInv_eq_fourier_neg]
    change ‖VectorFourier.fourierIntegral Real.fourierChar volume
      (innerSL Real).toLinearMap₁₂ ψ (-x)‖ ≤ ∫ v, ‖ψ v‖
    exact VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerSL Real).toLinearMap₁₂ ψ (-x)
  · exact hA

/-- Spatial derivative of an inverse Fourier transform, in the same unscaled
Mathlib Fourier normalization as the public source. -/
theorem fderiv_fourierInv_eq_fourierInv_fourierSMulRight
    {d : Nat} (ψ : Euclidean d → Complex)
    (hψ_int : Integrable ψ volume)
    (hψ_weight : Integrable (fun v : Euclidean d => ‖v‖ * ‖ψ v‖)) :
    fderiv Real (𝓕⁻ ψ) = 𝓕⁻ (VectorFourier.fourierSMulRight (-innerSL Real) ψ) := by
  change fderiv Real (VectorFourier.fourierIntegral Real.fourierChar volume
      (-innerSL Real).toLinearMap₁₂ ψ) =
    VectorFourier.fourierIntegral Real.fourierChar volume (-innerSL Real).toLinearMap₁₂
      (VectorFourier.fourierSMulRight (-innerSL Real) ψ)
  exact VectorFourier.fderiv_fourierIntegral (-innerSL Real) hψ_int hψ_weight

theorem contDiff_fourierSMulRight_one
    {d N : Nat} (ψ : Euclidean d → Complex) (hψ : ContDiff Real N ψ) :
    ContDiff Real N (VectorFourier.fourierSMulRight (-innerSL Real) ψ) := by
  let C := continuousMultilinearCurryFin1 Real (Euclidean d) Complex
  have hEq : VectorFourier.fourierSMulRight (-innerSL Real) ψ =
      fun v => C (VectorFourier.fourierPowSMulRight (-innerSL Real) ψ v 1) := by
    funext v
    ext w
    simp [C, VectorFourier.fourierPowSMulRight_apply, VectorFourier.fourierSMulRight_apply]
  rw [hEq]
  exact C.contDiff.comp (hψ.fourierPowSMulRight (L := -innerSL Real) 1)

theorem hasCompactSupport_fourierSMulRight_one
    {d : Nat} (ψ : Euclidean d → Complex) (hψ_supp : HasCompactSupport ψ) :
    HasCompactSupport (VectorFourier.fourierSMulRight (-innerSL Real) ψ) := by
  rw [hasCompactSupport_iff_eventuallyEq] at hψ_supp ⊢
  filter_upwards [hψ_supp] with x hx
  simp [VectorFourier.fourierSMulRight, hx]

theorem integrable_fderiv_fourierInv_of_compact_fourierSMulRight
    {d N : Nat} (ψ : Euclidean d → Complex) (hψ : ContDiff Real N ψ)
    (hψ_supp : HasCompactSupport ψ)
    (hfactor_supp : HasCompactSupport (VectorFourier.fourierSMulRight (-innerSL Real) ψ))
    (hNd : d < N) : Integrable (fderiv Real (𝓕⁻ ψ)) volume := by
  have hψ_int : Integrable ψ volume :=
    hψ.continuous.integrable_of_hasCompactSupport (μ := volume) hψ_supp
  have hψ_weight : Integrable (fun v : Euclidean d => ‖v‖ * ‖ψ v‖) volume := by
    refine (continuous_norm.mul hψ.continuous.norm).integrable_of_hasCompactSupport
      (μ := volume) ?_
    exact hψ_supp.norm.mul_left
  rw [fderiv_fourierInv_eq_fourierInv_fourierSMulRight ψ hψ_int hψ_weight]
  exact compact_cN_fourierInv_integrable _ (contDiff_fourierSMulRight_one ψ hψ)
    hfactor_supp hNd

/-- The exact `N > d` derivative-integrability input used by the tail bound. -/
theorem integrable_fderiv_compact_cN_fourierInv
    {d N : Nat} (ψ : Euclidean d → Complex) (hψ : ContDiff Real N ψ)
    (hψ_supp : HasCompactSupport ψ) (hNd : d < N) :
    Integrable (fderiv Real (𝓕⁻ ψ)) volume := by
  apply integrable_fderiv_fourierInv_of_compact_fourierSMulRight ψ hψ hψ_supp
    (hasCompactSupport_fourierSMulRight_one ψ hψ_supp) hNd

/-- Compact support and finite regularity also give the `C¹` spatial kernel
needed by the line-integral estimate. -/
theorem contDiff_one_compact_cN_fourierInv
    {d N : Nat} (ψ : Euclidean d → Complex) (hψ : ContDiff Real N ψ)
    (hψ_supp : HasCompactSupport ψ) : ContDiff Real 1 (𝓕⁻ ψ) := by
  have hFone : ContDiff Real 1 (𝓕 ψ) := by
    apply Real.contDiff_fourier
    intro n hn
    exact (continuous_norm.pow n).mul hψ.continuous.norm |>.integrable_of_hasCompactSupport
      (μ := volume) hψ_supp.norm.mul_left
  have hEq : 𝓕⁻ ψ = fun x => 𝓕 ψ (-x) := by
    funext x
    exact Real.fourierInv_eq_fourier_neg ψ x
  rw [hEq]
  simpa [Function.comp_def] using hFone.comp contDiff_neg

/-- **Compact finite-regularity inverse-Fourier Hörmander tail.**  Volume is
ordinary Lebesgue measure on `EuclideanSpace ℝ (Fin d)`.  The symbol need only
be compactly supported and `C^N`, with `N > d`; no Schwartz hypothesis is used. -/
theorem integralOn_compact_cN_fourierInv_sub_translate_le
    {d N : Nat} (ψ : Euclidean d → Complex) (hψ : ContDiff Real N ψ)
    (hψ_supp : HasCompactSupport ψ) (hNd : d < N) (h : Euclidean d)
    (E : Set (Euclidean d)) (hE : MeasurableSet E) :
    (∫ x in E, ‖𝓕⁻ ψ (x + h) - 𝓕⁻ ψ x‖) ≤
      ‖h‖ * ∫ x : Euclidean d, ‖fderiv Real (𝓕⁻ ψ) x‖ := by
  exact integralOn_norm_sub_translate_le_norm_mul_integral_norm_fderiv (𝓕⁻ ψ)
    (contDiff_one_compact_cN_fourierInv ψ hψ hψ_supp)
    (integrable_fderiv_compact_cN_fourierInv ψ hψ hψ_supp hNd) h E hE

/-- Reflected (`x - h`) form of the compact-kernel bound.  The norm of the
translation is unchanged, and no absolute-value or sign is silently dropped. -/
theorem integralOn_compact_cN_fourierInv_sub_translate_neg_le
    {d N : Nat} (ψ : Euclidean d → Complex) (hψ : ContDiff Real N ψ)
    (hψ_supp : HasCompactSupport ψ) (hNd : d < N) (h : Euclidean d)
    (E : Set (Euclidean d)) (hE : MeasurableSet E) :
    (∫ x in E, ‖𝓕⁻ ψ (x - h) - 𝓕⁻ ψ x‖) ≤
      ‖h‖ * ∫ x : Euclidean d, ‖fderiv Real (𝓕⁻ ψ) x‖ := by
  simpa [sub_eq_add_neg, norm_neg] using
    (integralOn_compact_cN_fourierInv_sub_translate_le ψ hψ hψ_supp hNd (-h) E hE)

/-- The same compact-kernel bound on the canonical factor-two Hörmander
exterior. -/
theorem integralOn_compact_cN_fourierInv_hoermanderTail_le
    {d N : Nat} (ψ : Euclidean d → Complex) (hψ : ContDiff Real N ψ)
    (hψ_supp : HasCompactSupport ψ) (hNd : d < N) (h : Euclidean d) :
    (∫ x in euclideanHoermanderExterior h, ‖𝓕⁻ ψ (x + h) - 𝓕⁻ ψ x‖) ≤
      ‖h‖ * ∫ x : Euclidean d, ‖fderiv Real (𝓕⁻ ψ) x‖ := by
  exact integralOn_compact_cN_fourierInv_sub_translate_le ψ hψ hψ_supp hNd h _
    (measurableSet_euclideanHoermanderExterior h)


/-- Reflected form on the standard Hörmander exterior, matching the usual
`K (x - h) - K x` discrete Calderón--Zygmund orientation. -/
theorem integralOn_compact_cN_fourierInv_hoermanderTail_neg_le
    {d N : Nat} (ψ : Euclidean d → Complex) (hψ : ContDiff Real N ψ)
    (hψ_supp : HasCompactSupport ψ) (hNd : d < N) (h : Euclidean d) :
    (∫ x in euclideanHoermanderExterior h, ‖𝓕⁻ ψ (x - h) - 𝓕⁻ ψ x‖) ≤
      ‖h‖ * ∫ x : Euclidean d, ‖fderiv Real (𝓕⁻ ψ) x‖ := by
  simpa [euclideanHoermanderExterior, sub_eq_add_neg, norm_neg] using
    (integralOn_compact_cN_fourierInv_hoermanderTail_le ψ hψ hψ_supp hNd (-h))

end

end LocalizedMikhlin
