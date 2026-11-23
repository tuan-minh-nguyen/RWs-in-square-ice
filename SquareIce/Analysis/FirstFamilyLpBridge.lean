import Carleson.ToMathlib.RealInterpolation.Main
import SquareIce.Analysis.MassiveB1A2Transference
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Count

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace SquareIce.MassiveMultiplier

noncomputable section

/-- Raw convolution on `ℤ²`, with the same displacement convention as the
Fourier matrix coefficients. -/
def kernelConvolution (K f : TwoIndex → ℂ) (n : TwoIndex) : ℂ :=
  ∑' m, K (n - m) * f m

/-- The Fourier-defined `L²` operator is literal raw kernel convolution on
every `ℓ²` vector, not just on finite-support vectors. -/
theorem kernelConvolution_massiveB1A2_eq {μ : ℝ} (hμ : 0 < μ)
    (a : lp (fun _ : TwoIndex => ℂ) 2) (n : TwoIndex) :
    kernelConvolution (massiveB1A2Kernel μ) (fun m => a m) n =
      massiveMultiplierOperator μ hμ a n := by
  let T := massiveMultiplierOperator μ hμ
  have ha : HasSum (fun m => lp.single 2 m (a m)) a :=
    lp.hasSum_single (by norm_num) a
  have hT : HasSum (fun m => T (lp.single 2 m (a m))) (T a) := by
    exact ha.map T T.continuous
  have hEval : HasSum
      (fun m => lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n
        (T (lp.single 2 m (a m))))
      (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T a)) := by
    exact hT.map (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n)
      (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n).continuous
  calc
    kernelConvolution (massiveB1A2Kernel μ) (fun m => a m) n =
        ∑' m, lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n
          (T (lp.single 2 m (a m))) := by
      apply tsum_congr
      intro m
      change massiveB1A2Kernel μ (n - m) * a m =
        lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T (lp.single 2 m (a m)))
      let E := lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n
      have hs : lp.single (E := fun _ : TwoIndex => ℂ) 2 m (a m) =
          a m • lp.single (E := fun _ : TwoIndex => ℂ) 2 m (1 : ℂ) := by
        simpa using (lp.single_smul (E := fun _ : TwoIndex => ℂ) 2 m (a m) (1 : ℂ))
      symm
      calc
        E (T (lp.single 2 m (a m))) = E (T (a m • lp.single 2 m (1 : ℂ))) :=
          congrArg (fun v : lp (fun _ : TwoIndex => ℂ) 2 => E (T v)) hs
        _ = a m * E (T (lp.single 2 m (1 : ℂ))) := by simp [E]
        _ = a m * massiveB1A2Kernel μ (n - m) := by
          rw [show E (T (lp.single 2 m (1 : ℂ))) =
            massiveMultiplierOperator μ hμ (lp.single 2 m (1 : ℂ)) n from rfl,
            massiveMultiplierOperator_single hμ]
        _ = massiveB1A2Kernel μ (n - m) * a m := mul_comm _ _
    _ = lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T a) := hEval.tsum_eq
    _ = massiveMultiplierOperator μ hμ a n := rfl

/-- Include a counting-measure `L²` function in `lp`, with no change of
representative (the counting measure has no nontrivial null sets). -/
def memLpTwoToLp {f : TwoIndex → ℂ} (hf : MemLp f 2 Measure.count) :
    lp (fun _ : TwoIndex => ℂ) 2 := by
  refine ⟨f, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 ?_⟩
  have hi : Integrable (fun n => ‖f n‖ ^ 2) Measure.count :=
    (memLp_two_iff_integrable_sq_norm hf.1).1 hf
  have hs := integrable_count_iff.1 hi
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f _‖)] using hs

@[simp] lemma coe_memLpTwoToLp {f : TwoIndex → ℂ}
    (hf : MemLp f 2 Measure.count) : (memLpTwoToLp hf : TwoIndex → ℂ) = f := rfl

/-- Exact square-law relation between counting-measure `eLpNorm` and the
native `lp` norm. -/
lemma eLpNorm_two_count_eq_ofReal_norm_sq (v : lp (fun _ : TwoIndex => ℂ) 2) :
    eLpNorm (⇑v) 2 Measure.count ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
  have hs : Summable (fun n : TwoIndex => ‖v n‖ ^ 2) := by
    simpa using (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hnorm : ‖v‖ ^ 2 = ∑' n : TwoIndex, ‖v n‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) v
  rw [sq_eLpNorm_two, MeasureTheory.lintegral_count, hnorm,
    ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg ‖v n‖) hs]
  apply tsum_congr
  intro n
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]

/-- **Mass-uniform strong type `(2,2)` of the literal raw `b₁A₂`
convolution.**  The constant is independent of `μ`. -/
theorem hasStrongType_two_kernelConvolution_massiveB1A2 {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) 2 2
      Measure.count Measure.count ((2 : ℝ≥0) : ℝ≥0∞) := by
  intro f hf
  let v := memLpTwoToLp hf
  let T := massiveMultiplierOperator μ hμ
  have hconv : kernelConvolution (massiveB1A2Kernel μ) f =
      (T v : TwoIndex → ℂ) := by
    funext n
    exact kernelConvolution_massiveB1A2_eq hμ v n
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hnorm_out : eLpNorm (kernelConvolution (massiveB1A2Kernel μ) f) 2
      Measure.count ^ 2 = ENNReal.ofReal (‖T v‖ ^ 2) := by
    rw [hconv, eLpNorm_two_count_eq_ofReal_norm_sq]
  have hnorm_in : eLpNorm f 2 Measure.count ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [← coe_memLpTwoToLp hf, eLpNorm_two_count_eq_ofReal_norm_sq]
  apply ENNReal.le_of_rpow_le (by norm_num : (0 : ℝ) < 2)
  simp only [ENNReal.rpow_ofNat]
  have hTC : ‖T v‖ ≤ (2 : ℝ) * ‖v‖ :=
    norm_massiveMultiplierOperator_apply_le hμ v
  have hreal : ‖T v‖ ^ 2 ≤ (2 : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [norm_nonneg v, norm_nonneg (T v)]
  have he := ENNReal.ofReal_le_ofReal hreal
  calc
    eLpNorm (kernelConvolution (massiveB1A2Kernel μ) f) 2 Measure.count ^ 2 =
        ENNReal.ofReal (‖T v‖ ^ 2) := hnorm_out
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 2 * ‖v‖ ^ 2) := he
    _ = (((2 : ℝ≥0) : ℝ≥0∞) * eLpNorm f 2 Measure.count) ^ 2 := by
      rw [mul_pow, hnorm_in]
      calc
        ENNReal.ofReal ((2 : ℝ) ^ 2 * ‖v‖ ^ 2) =
            ENNReal.ofReal ((2 : ℝ) ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) :=
          ENNReal.ofReal_mul (sq_nonneg 2)
        _ = ((2 : ℝ≥0) : ℝ≥0∞) ^ 2 * ENNReal.ofReal (‖v‖ ^ 2) := by
          norm_num

/-- The weak form of the proved `L²` endpoint, in the exact form consumed by
Marcinkiewicz interpolation. -/
theorem hasWeakType_two_kernelConvolution_massiveB1A2 {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (massiveB1A2Kernel μ)) 2 2
      Measure.count Measure.count ((2 : ℝ≥0) : ℝ≥0∞) :=
  (hasStrongType_two_kernelConvolution_massiveB1A2 hμ).hasWeakType (by norm_num)

/-- A finite counting-measure `Lᵖ` norm dominates every pointwise norm. -/
lemma norm_le_toReal_eLpNorm_count {p : ℝ≥0∞} (hp : p ≠ 0)
    {f : TwoIndex → ℂ} (hf : MemLp f p Measure.count) (n : TwoIndex) :
    ‖f n‖ ≤ (eLpNorm f p Measure.count).toReal := by
  have h := ENNReal.toReal_mono hf.2.ne (enorm_le_eLpNorm_count f n hp)
  simpa using h

/-- Absolute summability of one row of a convolution with a bounded input. -/
lemma summable_kernelConvolution_terms_of_bound {K f : TwoIndex → ℂ}
    (hK : Summable K) {B : ℝ} (hf : ∀ m, ‖f m‖ ≤ B) (n : TwoIndex) :
    Summable (fun m => K (n - m) * f m) := by
  have hi : Function.Injective (fun m : TwoIndex => n - m) := by
    intro a b hab
    have h := congrArg (fun z : TwoIndex => n - z) hab
    simpa using h
  apply Summable.of_norm_bounded ((hK.norm.comp_injective hi).mul_right B)
  intro m
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hf m) (norm_nonneg _)

/-- The same summability statement for an input in either interpolation
endpoint. -/
lemma summable_kernelConvolution_terms_of_memLp_or {p₀ p₁ : ℝ≥0∞}
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) {K f : TwoIndex → ℂ}
    (hK : Summable K)
    (hf : MemLp f p₀ Measure.count ∨ MemLp f p₁ Measure.count) (n : TwoIndex) :
    Summable (fun m => K (n - m) * f m) := by
  rcases hf with hf | hf
  · exact summable_kernelConvolution_terms_of_bound hK
      (norm_le_toReal_eLpNorm_count hp₀ hf) n
  · exact summable_kernelConvolution_terms_of_bound hK
      (norm_le_toReal_eLpNorm_count hp₁ hf) n

lemma kernelConvolution_add {K f g : TwoIndex → ℂ} (n : TwoIndex)
    (hf : Summable (fun m => K (n - m) * f m))
    (hg : Summable (fun m => K (n - m) * g m)) :
    kernelConvolution K (f + g) n = kernelConvolution K f n +
      kernelConvolution K g n := by
  unfold kernelConvolution
  simp_rw [Pi.add_apply, mul_add]
  exact hf.tsum_add hg

/-- Exact subadditivity, with constant one, of a summable-kernel
convolution on the union of two `Lᵖ` endpoint classes. -/
theorem subadditiveOn_kernelConvolution {p₀ p₁ : ℝ≥0∞}
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) {K : TwoIndex → ℂ} (hK : Summable K) :
    SubadditiveOn (kernelConvolution K)
      (fun f => MemLp f p₀ Measure.count ∨ MemLp f p₁ Measure.count) 1 := by
  intro f g hf hg n
  have hsf := summable_kernelConvolution_terms_of_memLp_or hp₀ hp₁ hK hf n
  have hsg := summable_kernelConvolution_terms_of_memLp_or hp₀ hp₁ hK hg n
  rw [kernelConvolution_add n hsf hsg]
  simpa only [one_mul] using
    (enorm_add_le (kernelConvolution K f n) (kernelConvolution K g n))

/-- **Concrete Marcinkiewicz bridge for the literal `b₁A₂` multiplier.**
The strong `(2,2)` endpoint is proved above with mass-independent constant
`2`; only a global weak `(1,1)` endpoint is an input.  In particular, no
`64 / μ` or finite-mass `ℓ¹` bound is used. -/
theorem hasStrongType_kernelConvolution_massiveB1A2_of_weak_one_one
    {μ : ℝ} (hμ : 0 < μ) {C₁ : ℝ≥0} (hC₁ : 0 < C₁)
    (p t : ℝ≥0∞) (ht : t ∈ Set.Ioo 0 1)
    (hp : p⁻¹ = (1 - t) / 1 + t / 2)
    (hweak : HasWeakType (kernelConvolution (massiveB1A2Kernel μ)) 1 1
      Measure.count Measure.count (C₁ : ℝ≥0∞)) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 p C₁ 2 1 t : ℝ≥0) : ℝ≥0∞) := by
  refine exists_hasStrongType_real_interpolation
    (T := kernelConvolution (massiveB1A2Kernel μ))
    (p₀ := 1) (p₁ := 2) (q₀ := 1) (q₁ := 2) (p := p) (q := p)
    (A := 1) (t := t)
    ⟨zero_lt_one, le_rfl⟩ ⟨by norm_num, le_rfl⟩ (by norm_num) le_rfl ht hC₁
    (by norm_num) hp hp (fun f _ => (measurable_of_countable _).aestronglyMeasurable)
    (subadditiveOn_kernelConvolution (p₀ := 1) (p₁ := 2)
      (by norm_num) (by norm_num) (summable_massiveB1A2Kernel hμ)).aeSubadditiveOn
    hweak (hasWeakType_two_kernelConvolution_massiveB1A2 hμ)

/-- The explicit Marcinkiewicz parameter between exponents `1` and `2`. -/
def interpolationParameterOneTwo (p : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (1 - p.toReal⁻¹))

lemma interpolationParameterOneTwo_mem_Ioo {p : ℝ≥0∞}
    (hp : p ∈ Set.Ioo 1 2) : interpolationParameterOneTwo p ∈ Set.Ioo 0 1 := by
  have hpTop : p ≠ ∞ := (hp.2.trans (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  have hp0 : 0 < p.toReal := by
    exact ENNReal.toReal_pos (zero_lt_one.trans hp.1).ne' hpTop
  have hp1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpTop).2 hp.1
  have hp2 : p.toReal < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hpTop (by norm_num)).2 hp.2
  have hi₁ : p.toReal⁻¹ < 1 := (inv_lt_one₀ hp0).2 hp1
  have hi₂ : (2 : ℝ)⁻¹ < p.toReal⁻¹ :=
    (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) hp0).2 hp2
  constructor
  · rw [interpolationParameterOneTwo, ENNReal.ofReal_pos]
    linarith
  · rw [interpolationParameterOneTwo, ENNReal.ofReal_lt_one]
    linarith

lemma interpolationParameterOneTwo_spec {p : ℝ≥0∞}
    (hp : p ∈ Set.Ioo 1 2) :
    p⁻¹ = (1 - interpolationParameterOneTwo p) / 1 +
      interpolationParameterOneTwo p / 2 := by
  have hpTop : p ≠ ∞ := (hp.2.trans (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp.1).ne'
  have ht := interpolationParameterOneTwo_mem_Ioo hp
  have hu : 0 < 2 * (1 - p.toReal⁻¹) := by
    have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
    have hq1 : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpTop).2 hp.1
    have hi : p.toReal⁻¹ < 1 := (inv_lt_one₀ hq0).2 hq1
    positivity
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.inv_ne_top.mpr hp0) (by finiteness)]
  rw [ENNReal.toReal_inv, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_sub_of_le ht.2.le (by finiteness),
    interpolationParameterOneTwo, ENNReal.toReal_ofReal hu.le]
  norm_num only [ENNReal.toReal_one]
  field_simp
  <;> ring

/-- All intermediate exponents below `2`, with the explicit interpolation
constant.  The sole unproved input is precisely global weak `(1,1)` of the
literal multiplier convolution. -/
theorem hasStrongType_kernelConvolution_massiveB1A2_of_weak_one_one'
    {μ : ℝ} (hμ : 0 < μ) {C₁ : ℝ≥0} (hC₁ : 0 < C₁)
    {p : ℝ≥0∞} (hp : p ∈ Set.Ioo 1 2)
    (hweak : HasWeakType (kernelConvolution (massiveB1A2Kernel μ)) 1 1
      Measure.count Measure.count (C₁ : ℝ≥0∞)) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 p C₁ 2 1
        (interpolationParameterOneTwo p) : ℝ≥0) : ℝ≥0∞) :=
  hasStrongType_kernelConvolution_massiveB1A2_of_weak_one_one hμ hC₁ p
    (interpolationParameterOneTwo p) (interpolationParameterOneTwo_mem_Ioo hp)
    (interpolationParameterOneTwo_spec hp) hweak

end
end SquareIce.MassiveMultiplier
