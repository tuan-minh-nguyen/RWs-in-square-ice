import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Moments.Basic

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.Equation47M5

noncomputable section

/-- A measurable random variable with an exponential-moment bound at one fixed
positive tilt, relative to a kernel and an outer measure. -/
structure BoundedKernelMGF {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} (X : Ω → ℝ) (lam B : ℝ)
    (κ : Kernel Ω' Ω) (ν : Measure Ω') : Prop where
  measurable_X : Measurable X
  nonneg_B : 0 ≤ B
  integrable_exp_mul : Integrable (fun ω => Real.exp (lam * X ω)) (κ ∘ₘ ν)
  mgf_le : ∀ᵐ ω' ∂ν, mgf X (κ ω') lam ≤ B

namespace BoundedKernelMGF

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {ν : Measure Ω'} {κ : Kernel Ω' Ω} {X : Ω → ℝ} {lam B : ℝ}

lemma ae_integrable_exp_mul (h : BoundedKernelMGF X lam B κ ν) :
    ∀ᵐ ω' ∂ν, Integrable (fun y => Real.exp (lam * X y)) (κ ω') :=
  Measure.ae_integrable_of_integrable_comp h.integrable_exp_mul


variable {Ω'' : Type*} {mΩ'' : MeasurableSpace Ω''} {Y : Ω'' → ℝ} {BY : ℝ}
variable [SFinite ν]

/-- Almost every fibre of a composed kernel has an integrable exponential sum.
Only the tilt `lam` is used. -/
lemma ae_integrable_exp_add_compProd {η : Kernel (Ω' × Ω) Ω''}
    [IsZeroOrMarkovKernel η] (hX : BoundedKernelMGF X lam B κ ν)
    (hY : BoundedKernelMGF Y lam BY η (ν ⊗ₘ κ)) :
    ∀ᵐ a ∂ν, Integrable (fun p => Real.exp (lam * (X p.1 + Y p.2))) ((κ ⊗ₖ η) a) := by
  by_cases hκ : IsSFiniteKernel κ
  swap; · simp [hκ]
  filter_upwards [hX.ae_integrable_exp_mul,
    Measure.ae_ae_of_ae_compProd hY.ae_integrable_exp_mul,
    Measure.ae_ae_of_ae_compProd hY.mgf_le] with a haX haYint haYbound
  have hmeas : Measurable (fun p : Ω × Ω'' => Real.exp (lam * (X p.1 + Y p.2))) :=
    Real.measurable_exp.comp (((hX.measurable_X.comp measurable_fst).add
      (hY.measurable_X.comp measurable_snd)).const_mul lam)
  simp_rw [mul_add, Real.exp_add]
  rw [ProbabilityTheory.integrable_compProd_iff
    (by simpa only [mul_add, Real.exp_add] using hmeas.aestronglyMeasurable)]
  constructor
  · filter_upwards [haYint] with x hx
    exact hx.const_mul _
  · simp_rw [Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le), integral_const_mul]
    have houter : AEStronglyMeasurable
        (fun x => Real.exp (lam * X x) * ∫ y, Real.exp (lam * Y y) ∂(η (a, x))) (κ a) := by
      simpa only [mul_add, Real.exp_add, integral_const_mul] using
        hmeas.aestronglyMeasurable.integral_kernel_compProd (κ := κ) (η := η) (a := a)
    refine Integrable.mono' (haX.mul_const BY) houter ?_
    filter_upwards [haYbound] with x hx
    change (∫ y, Real.exp (lam * Y y) ∂(η (a, x))) ≤ BY at hx
    have hBY : 0 ≤ BY := (integral_nonneg fun _ => (Real.exp_pos _).le).trans hx
    calc
      ‖Real.exp (lam * X x) * ∫ y, Real.exp (lam * Y y) ∂(η (a, x))‖ =
          Real.exp (lam * X x) * ∫ y, Real.exp (lam * Y y) ∂(η (a, x)) :=
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (integral_nonneg fun _ => (Real.exp_pos _).le))
      _ ≤ Real.exp (lam * X x) * BY := mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le


/-- The exponential of a sum is integrable against the composed measure, and
its expectation factors as the outer integral of the two kernel moments. -/
lemma integrable_exp_add_compProd {η : Kernel (Ω' × Ω) Ω''}
    [IsZeroOrMarkovKernel η] (hX : BoundedKernelMGF X lam B κ ν)
    (hY : BoundedKernelMGF Y lam BY η (ν ⊗ₘ κ)) :
    Integrable (fun p => Real.exp (lam * (X p.1 + Y p.2))) ((κ ⊗ₖ η) ∘ₘ ν) := by
  by_cases hκ : IsSFiniteKernel κ
  swap; · simp [hκ]
  have hmeas : Measurable (fun p : Ω × Ω'' => Real.exp (lam * (X p.1 + Y p.2))) :=
    Real.measurable_exp.comp (((hX.measurable_X.comp measurable_fst).add
      (hY.measurable_X.comp measurable_snd)).const_mul lam)
  have hlocal := hX.ae_integrable_exp_add_compProd hY
  rw [Measure.integrable_comp_iff hmeas.aestronglyMeasurable]
  refine ⟨hlocal, ?_⟩
  have hnorm := Measure.integrable_integral_norm_of_integrable_comp hX.integrable_exp_mul
  refine Integrable.mono' (hnorm.const_mul BY)
    (hmeas.norm.stronglyMeasurable.integral_kernel (κ := (κ ⊗ₖ η))).aestronglyMeasurable ?_
  filter_upwards [hlocal, hX.ae_integrable_exp_mul,
    Measure.ae_ae_of_ae_compProd hY.mgf_le] with a haProd haX haYbound
  have hleft := haProd.integral_norm_compProd
  simp_rw [mul_add, Real.exp_add, Real.norm_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le), integral_const_mul] at hleft
  calc
    ‖∫ z, ‖Real.exp (lam * (X z.1 + Y z.2))‖ ∂((κ ⊗ₖ η) a)‖ =
        ∫ z, ‖Real.exp (lam * (X z.1 + Y z.2))‖ ∂((κ ⊗ₖ η) a) :=
      Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)
    _ = ∫ x, Real.exp (lam * X x) * ∫ y, Real.exp (lam * Y y) ∂(η (a, x)) ∂(κ a) := by
      simp_rw [mul_add, Real.exp_add, Real.norm_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      have haProd' : Integrable (fun p : Ω × Ω'' =>
          Real.exp (lam * X p.1) * Real.exp (lam * Y p.2)) ((κ ⊗ₖ η) a) := by
        simpa only [mul_add, Real.exp_add] using haProd
      rw [ProbabilityTheory.integral_compProd haProd']
      simp_rw [integral_const_mul]
    _ ≤ ∫ x, Real.exp (lam * X x) * BY ∂(κ a) := by
      apply integral_mono_ae hleft (haX.mul_const BY)
      filter_upwards [haYbound] with x hx
      change (∫ y, Real.exp (lam * Y y) ∂(η (a, x))) ≤ BY at hx
      exact mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
    _ = BY * ∫ x, ‖Real.exp (lam * X x)‖ ∂(κ a) := by
      rw [integral_mul_const]
      simp only [Real.norm_of_nonneg (Real.exp_pos _).le]
      ring



/-- Fixed-tilt MGF bounds multiply under a composition of kernels. -/
lemma add_compProd {η : Kernel (Ω' × Ω) Ω''} [IsZeroOrMarkovKernel η]
    (hX : BoundedKernelMGF X lam B κ ν)
    (hY : BoundedKernelMGF Y lam BY η (ν ⊗ₘ κ)) :
    BoundedKernelMGF (fun p => X p.1 + Y p.2) lam (B * BY) (κ ⊗ₖ η) ν := by
  by_cases hκ : IsSFiniteKernel κ
  swap; · exact {
    measurable_X := (hX.measurable_X.comp measurable_fst).add
      (hY.measurable_X.comp measurable_snd)
    nonneg_B := mul_nonneg hX.nonneg_B hY.nonneg_B
    integrable_exp_mul := by simp [hκ]
    mgf_le := by simp [hκ, mul_nonneg hX.nonneg_B hY.nonneg_B] }
  refine {
    measurable_X := (hX.measurable_X.comp measurable_fst).add
      (hY.measurable_X.comp measurable_snd)
    nonneg_B := mul_nonneg hX.nonneg_B hY.nonneg_B
    integrable_exp_mul := hX.integrable_exp_add_compProd hY
    mgf_le := ?_ }
  filter_upwards [hX.mgf_le, hX.ae_integrable_exp_mul,
    hX.ae_integrable_exp_add_compProd hY,
    Measure.ae_ae_of_ae_compProd hY.mgf_le] with a hXbound haX haProd haYbound
  have hleft := haProd.integral_norm_compProd
  simp_rw [mul_add, Real.exp_add, Real.norm_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le), integral_const_mul] at hleft
  calc
    mgf (fun p => X p.1 + Y p.2) ((κ ⊗ₖ η) a) lam =
        ∫ x, Real.exp (lam * X x) * ∫ y, Real.exp (lam * Y y) ∂(η (a, x)) ∂(κ a) := by
      have haProd' : Integrable (fun p : Ω × Ω'' =>
          Real.exp (lam * X p.1) * Real.exp (lam * Y p.2)) ((κ ⊗ₖ η) a) := by
        simpa only [mul_add, Real.exp_add] using haProd
      simp_rw [mgf, mul_add, Real.exp_add]
      rw [ProbabilityTheory.integral_compProd haProd']
      simp_rw [integral_const_mul]
    _ ≤ ∫ x, Real.exp (lam * X x) * BY ∂(κ a) := by
      apply integral_mono_ae hleft (haX.mul_const BY)
      filter_upwards [haYbound] with x hx
      exact mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
    _ = mgf X (κ a) lam * BY := by rw [mgf, integral_mul_const]
    _ ≤ B * BY := mul_le_mul_of_nonneg_right hXbound hY.nonneg_B

/-- Transport a conditional bound through the kernel which ignores the old history. -/
lemma prodMkLeft_compProd {η : Kernel Ω Ω''} (h : BoundedKernelMGF Y lam BY η (κ ∘ₘ ν)) :
    BoundedKernelMGF Y lam BY (Kernel.prodMkLeft Ω' η) (ν ⊗ₘ κ) := by
  by_cases hκ : IsSFiniteKernel κ
  swap; · exact {
    measurable_X := h.measurable_X
    nonneg_B := h.nonneg_B
    integrable_exp_mul := by simp [hκ]
    mgf_le := by simp [hκ] }
  refine {
    measurable_X := h.measurable_X
    nonneg_B := h.nonneg_B
    integrable_exp_mul := by simpa using h.integrable_exp_mul
    mgf_le := ?_ }
  have h2 := h.mgf_le
  rw [← Measure.snd_compProd, Measure.snd] at h2
  exact ae_of_ae_map (by fun_prop) h2

/-- Fixed-tilt multiplication for a second kernel depending only on the current state. -/
lemma add_comp {η : Kernel Ω Ω''} [IsZeroOrMarkovKernel η]
    (hX : BoundedKernelMGF X lam B κ ν)
    (hY : BoundedKernelMGF Y lam BY η (κ ∘ₘ ν)) :
    BoundedKernelMGF (fun p => X p.1 + Y p.2) lam (B * BY)
      (κ ⊗ₖ Kernel.prodMkLeft Ω' η) ν :=
  hX.add_compProd hY.prodMkLeft_compProd

end BoundedKernelMGF

/-- An ordinary fixed-tilt MGF bound for a measurable random variable. -/
structure HasMGFBound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : Ω → ℝ) (lam B : ℝ) (μ : Measure Ω) : Prop where
  measurable_X : Measurable X
  nonneg_B : 0 ≤ B
  integrable_exp_mul : Integrable (fun ω => Real.exp (lam * X ω)) μ
  mgf_le : mgf X μ lam ≤ B

lemma hasMGFBound_iff_kernel {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : Ω → ℝ} {lam B : ℝ} {μ : Measure Ω} :
    HasMGFBound X lam B μ ↔
      BoundedKernelMGF X lam B (Kernel.const Unit μ) (Measure.dirac ()) :=
  ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h0, h1, by simpa, by simpa⟩,
    fun ⟨h0, h1, h2, h3⟩ => ⟨h0, h1, by simpa using h2, by simpa using h3⟩⟩

namespace HasMGFBound

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {X : Ω → ℝ} {lam B : ℝ}

lemma of_map {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'}
    {Y : Ω' → Ω} {Z : Ω → ℝ} (hY : Measurable Y)
    (h : HasMGFBound Z lam B (ν.map Y)) : HasMGFBound (Z ∘ Y) lam B ν where
  measurable_X := h.measurable_X.comp hY
  nonneg_B := h.nonneg_B
  integrable_exp_mul := by
    have h1 := h.integrable_exp_mul
    rwa [integrable_map_measure h1.aestronglyMeasurable hY.aemeasurable] at h1
  mgf_le := by
    rw [← mgf_map hY.aemeasurable h.integrable_exp_mul.1]
    exact h.mgf_le

lemma trim {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hXm : Measurable[m] X)
    (h : HasMGFBound X lam B μ) : HasMGFBound X lam B (μ.trim hm) where
  measurable_X := hXm
  nonneg_B := h.nonneg_B
  integrable_exp_mul := by
    refine h.integrable_exp_mul.trim hm ?_
    exact Measurable.stronglyMeasurable <| by fun_prop
  mgf_le := by
    rw [mgf, ← integral_trim]
    · exact h.mgf_le
    · exact Measurable.stronglyMeasurable <| by fun_prop

lemma zero [IsProbabilityMeasure μ] : HasMGFBound (fun _ : Ω => (0 : ℝ)) lam 1 μ where
  measurable_X := measurable_const
  nonneg_B := zero_le_one
  integrable_exp_mul := by simp
  mgf_le := by simp [mgf]

end HasMGFBound


/-- A fixed-tilt MGF bound under the regular conditional law given `m`. -/
def HasCondMGFBound {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (X : Ω → ℝ) (lam B : ℝ)
    (μ : @Measure Ω mΩ) [IsFiniteMeasure μ] : Prop :=
  BoundedKernelMGF X lam B (condExpKernel (mΩ := mΩ) μ m) (μ.trim hm)

namespace HasMGFBound

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {X : Ω → ℝ} {lam B : ℝ}

/-- Add an `m`-measurable past and an `m`-conditionally bounded increment. -/
lemma add_of_hasCondMGFBound [StandardBorelSpace Ω] {m : MeasurableSpace Ω}
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {Y : Ω → ℝ} {BX BY : ℝ}
    (hX : HasMGFBound X lam BX (μ.trim hm))
    (hY : HasCondMGFBound m hm Y lam BY μ) :
    HasMGFBound (X + Y) lam (BX * BY) μ := by
  suffices HasMGFBound (fun p : Ω × Ω => X p.1 + Y p.2) lam (BX * BY)
      (@Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ) by
    have heq : X + Y = (fun p : Ω × Ω => X p.1 + Y p.2) ∘ Function.diag := rfl
    rw [heq]
    exact HasMGFBound.of_map
      (show @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag from
        (measurable_id'' hm).prodMk measurable_id) this
  rw [hasMGFBound_iff_kernel] at hX ⊢
  have hY' : BoundedKernelMGF Y lam BY (condExpKernel (mΩ := mΩ) μ m)
      (Kernel.const Unit (μ.trim hm) ∘ₘ Measure.dirac ()) := by
    simpa [HasCondMGFBound] using hY
  have hadd := hX.add_comp hY'
  have heq : (Kernel.const Unit (μ.trim hm) ⊗ₖ
      Kernel.prodMkLeft Unit (condExpKernel (mΩ := mΩ) μ m)) =
      Kernel.const Unit (@Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ) := by
    ext
    rw [Kernel.const_apply, ← Measure.compProd,
      compProd_trim_condExpKernel (μ := μ) (mΩ := mΩ) hm]
  exact heq ▸ hadd

variable {Y : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {b : ℕ → ℝ}

/-- Conditional one-tilt MGF bounds telescope over any adapted finite sum. -/
lemma sum_of_hasCondMGFBound [StandardBorelSpace Ω] [IsProbabilityMeasure μ]
    (h_adapted : StronglyAdapted ℱ Y) (h0 : HasMGFBound (Y 0) lam (b 0) μ) (n : ℕ)
    (hcond : ∀ i < n - 1, HasCondMGFBound (ℱ i) (ℱ.le i) (Y (i + 1)) lam (b (i + 1)) μ) :
    HasMGFBound (fun ω => ∑ i ∈ Finset.range n, Y i ω) lam
      (∏ i ∈ Finset.range n, b i) μ := by
  induction n with
  | zero => simpa using (HasMGFBound.zero (μ := μ) (lam := lam))
  | succ n hn =>
    induction n with
    | zero => simpa using h0
    | succ n =>
      specialize hn fun i hi => hcond i (by omega)
      simp_rw [Finset.sum_range_succ _ (n + 1), Finset.prod_range_succ _ (n + 1)]
      refine add_of_hasCondMGFBound (ℱ.le n) ?_ (hcond n (by omega))
      refine HasMGFBound.trim (ℱ.le n) ?_ hn
      refine Finset.measurable_fun_sum (Finset.range (n + 1)) fun j hj => ?_
      exact ((h_adapted j).mono (ℱ.mono (by
        simp only [Finset.mem_range] at hj
        omega))).measurable

/-- Chernoff's inequality for an adapted finite sum, using only the conditional
one-step MGF bounds. -/
lemma measureReal_sum_ge_le_of_hasCondMGFBound [StandardBorelSpace Ω]
    [IsProbabilityMeasure μ] (h_adapted : StronglyAdapted ℱ Y)
    (h0 : HasMGFBound (Y 0) lam (b 0) μ) (n : ℕ)
    (hcond : ∀ i < n - 1, HasCondMGFBound (ℱ i) (ℱ.le i) (Y (i + 1)) lam (b (i + 1)) μ)
    (ε : ℝ) (hlam : 0 < lam) :
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
      Real.exp (-lam * ε) * ∏ i ∈ Finset.range n, b i := by
  have hsum := HasMGFBound.sum_of_hasCondMGFBound h_adapted h0 n hcond
  calc
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
        Real.exp (-lam * ε) * mgf (fun ω => ∑ i ∈ Finset.range n, Y i ω) μ lam :=
      measure_ge_le_exp_mul_mgf ε hlam.le hsum.integrable_exp_mul
    _ ≤ Real.exp (-lam * ε) * ∏ i ∈ Finset.range n, b i :=
      mul_le_mul_of_nonneg_left hsum.mgf_le (Real.exp_pos _).le

end HasMGFBound

end

end SquareIce.RaySpinka.Equation47M5
