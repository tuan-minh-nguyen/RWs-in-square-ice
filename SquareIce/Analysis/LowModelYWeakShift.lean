import SquareIce.Analysis.LowModelEndpoints
import SquareIce.Analysis.MassiveB2A1SecondDifference

/-!
# Weak-(1,1) transport from LowModelZero to LowModelY

The literal Y symbol is `(i*sin(y)/2)` times the zero symbol.  Its Fourier
kernel is therefore a quarter difference of two vertical translates.  Unlike
coordinate transposition, this identity preserves the numerator of the local
Riesz factor.  Shifted convolution is exactly convolution against a translated
input.  Counting-measure weak type is invariant under that translation, and the
quarter-difference/sum rule costs no final factor.

This file does not claim a two-sided CZ instance for Y.  Its final theorems take
an actual weak-(1,1) estimate for the zero model, or equivalently the existing
zero-model CZ/lattice-doubling inputs, as explicit hypotheses.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Euler's formula for the character factor used below. -/
lemma unitExp_sub_neg_eq_two_I_sin_y (θ : ℝ) :
    Transverse.unitExp θ - Transverse.unitExp (-θ) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  rw [Transverse.unitExp_eq_cos_add_sin, Transverse.unitExp_eq_cos_add_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Exact symbol identity; no exchange of the local Riesz variables occurs. -/
lemma b1A2LowModelY_eq_quarter_character_zero_y (μ x y : ℝ) :
    b1A2LowModelY μ x y = (4 : ℂ)⁻¹ *
      ((Transverse.unitExp (2 * Real.pi * y) -
        Transverse.unitExp (-(2 * Real.pi * y))) * b1A2LowModelZero μ x y) := by
  rw [unitExp_sub_neg_eq_two_I_sin_y]
  unfold b1A2LowModelY b1A2LowModelZero b1A2LocalSine
  ring

/-- Multiplication by the negative vertical character raises the Fourier index. -/
lemma periodicKernel2_negUnitExpY_mul_y (m : ℝ → ℝ → ℂ) (n : TwoIndex) :
    periodicKernel2 (fun x y => Transverse.unitExp (-(2 * Real.pi * y)) * m x y) n =
      periodicKernel2 m (n + ![0, 1]) := by
  rw [periodicKernel2_eq_iterated, periodicKernel2_eq_iterated]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
  have hy : periodicPhase (n 1) y * Transverse.unitExp (-(2 * Real.pi * y)) =
      periodicPhase (n 1 + 1) y := by
    unfold periodicPhase Transverse.unitExp
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    periodicPhase (n 0) x * (periodicPhase (n 1) y *
        (Transverse.unitExp (-(2 * Real.pi * y)) * m x y)) =
      periodicPhase (n 0) x *
        ((periodicPhase (n 1) y * Transverse.unitExp (-(2 * Real.pi * y))) * m x y) := by
      ring
    _ = periodicPhase (n 0) x * (periodicPhase (n 1 + 1) y * m x y) := by rw [hy]

/-- Exact two-coefficient formula for the literal low Y kernel. -/
theorem periodicKernel2_b1A2LowModelY_eq_quarter_shifts_y {μ : ℝ} (hμ : 0 < μ)
    (n : TwoIndex) :
    periodicKernel2 (b1A2LowModelY μ) n = (4 : ℂ)⁻¹ *
      (periodicKernel2 (b1A2LowModelZero μ) (n - ![0, 1]) -
       periodicKernel2 (b1A2LowModelZero μ) (n + ![0, 1])) := by
  let m := b1A2LowModelZero μ
  let ep (x y : ℝ) : ℂ := Transverse.unitExp (2 * Real.pi * y) * m x y
  let en (x y : ℝ) : ℂ := Transverse.unitExp (-(2 * Real.pi * y)) * m x y
  have hm : Continuous (Function.uncurry m) :=
    (smoothPeriodicLow_b1A2LowModelZero hμ).smooth.continuous
  have hpcont : Continuous (Function.uncurry ep) := by
    apply Continuous.mul _ hm
    exact (contDiff_unitExp.comp (by fun_prop :
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => 2 * Real.pi * p.2))).continuous
  have hncont : Continuous (Function.uncurry en) := by
    apply Continuous.mul _ hm
    exact (contDiff_unitExp.comp (by fun_prop :
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => -(2 * Real.pi * p.2)))).continuous
  rw [show b1A2LowModelY μ = fun x y => (4 : ℂ)⁻¹ * (ep x y - en x y) by
    funext x y
    rw [b1A2LowModelY_eq_quarter_character_zero_y]
    dsimp only [ep, en, m]
    ring]
  rw [show (fun x y => (4 : ℂ)⁻¹ * (ep x y - en x y)) =
      (fun x y => (4 : ℂ)⁻¹ * (fun x y => ep x y - en x y) x y) by rfl,
    periodicKernel2_const_mul, periodicKernel2_sub hpcont hncont,
    periodicKernel2_unitExpY_mul, periodicKernel2_negUnitExpY_mul_y]

/-- Translation of a lattice function before applying an operator. -/
def lowYTranslateInput (e : TwoIndex) (f : TwoIndex → ℂ) : TwoIndex → ℂ :=
  fun n => f (n - e)

/-- Translation by `e` as an equivalence of Fourier/physical lattice indices. -/
def lowYTranslateEquiv (e : TwoIndex) : TwoIndex ≃ TwoIndex where
  toFun n := n + e
  invFun n := n - e
  left_inv n := by simp
  right_inv n := by simp

/-- Raw convolution by a shifted kernel is raw convolution against the
corresponding translated input.  No summability hypothesis is needed for this
reindexing identity. -/
theorem kernelConvolution_shift_eq_translateInput_y (K : TwoIndex → ℂ)
    (e : TwoIndex) (f : TwoIndex → ℂ) (x : TwoIndex) :
    kernelConvolution (fun n => K (n - e)) f x =
      kernelConvolution K (lowYTranslateInput e f) x := by
  unfold kernelConvolution lowYTranslateInput
  calc
    (∑' y, K (x - y - e) * f y) =
        ∑' y, (fun z => K (x - z) * f (z - e)) (lowYTranslateEquiv e y) := by
      apply tsum_congr
      intro y
      simp only [lowYTranslateEquiv, Equiv.coe_fn_mk, add_sub_cancel_right]
      congr 2
      abel
    _ = ∑' z, K (x - z) * f (z - e) :=
      (lowYTranslateEquiv e).tsum_eq (fun z : TwoIndex => K (x - z) * f (z - e))

/-- The same identity with the opposite sign convention. -/
theorem kernelConvolution_add_eq_translateInput_y (K : TwoIndex → ℂ)
    (e : TwoIndex) (f : TwoIndex → ℂ) (x : TwoIndex) :
    kernelConvolution (fun n => K (n + e)) f x =
      kernelConvolution K (lowYTranslateInput (-e) f) x := by
  have h := kernelConvolution_shift_eq_translateInput_y K (-e) f x
  change kernelConvolution (fun n => K (n - (-e))) f x =
    kernelConvolution K (lowYTranslateInput (-e) f) x at h
  simpa only [sub_neg_eq_add] using h

lemma lowYSubRightInjective (e : TwoIndex) :
    Function.Injective (fun n : TwoIndex => n - e) := by
  intro a b hab
  have h := congrArg (fun z : TwoIndex => z + e) hab
  simpa using h

/-- Counting measure is preserved by every lattice translation. -/
lemma measurePreserving_lowYTranslate (e : TwoIndex) :
    MeasurePreserving (fun n : TwoIndex => n - e) Measure.count Measure.count := by
  have hb : Function.Bijective (fun n : TwoIndex => n - e) := by
    refine ⟨lowYSubRightInjective e, ?_⟩
    intro b
    exact ⟨b + e, by simp⟩
  refine ⟨measurable_of_countable _, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs,
    Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply hs]
  exact_mod_cast Set.encard_preimage_of_bijective hb s

/-- Weak type is invariant under translation of the input, with the same
constant. -/
theorem hasWeakType_one_one_translateInput_y
    {T : (TwoIndex → ℂ) → (TwoIndex → ℂ)} {c : ℝ≥0∞}
    (hT : HasWeakType T 1 1 Measure.count Measure.count c) (e : TwoIndex) :
    HasWeakType (fun f => T (lowYTranslateInput e f)) 1 1
      Measure.count Measure.count c := by
  intro f hf
  have hfe : MemLp (lowYTranslateInput e f) 1 Measure.count := by
    exact hf.comp_measurePreserving (measurePreserving_lowYTranslate e)
  have hout := hT (lowYTranslateInput e f) hfe
  refine ⟨hout.1, ?_⟩
  have he : eLpNorm (lowYTranslateInput e f) 1 Measure.count =
      eLpNorm f 1 Measure.count :=
    eLpNorm_comp_measurePreserving hf.1 (measurePreserving_lowYTranslate e)
  calc
    wnorm (T (lowYTranslateInput e f)) 1 Measure.count ≤
        c * eLpNorm (lowYTranslateInput e f) 1 Measure.count := hout.2
    _ = c * eLpNorm f 1 Measure.count := by rw [he]

/-- Weak type passes to a shifted convolution kernel with unchanged constant. -/
theorem hasWeakType_one_one_shiftedKernel_y {K : TwoIndex → ℂ} {c : ℝ≥0∞}
    (hK : HasWeakType (kernelConvolution K) 1 1 Measure.count Measure.count c)
    (e : TwoIndex) :
    HasWeakType (kernelConvolution (fun n => K (n - e))) 1 1
      Measure.count Measure.count c := by
  have h := hasWeakType_one_one_translateInput_y hK e
  intro f hf
  have heq : kernelConvolution (fun n => K (n - e)) f =
      kernelConvolution K (lowYTranslateInput e f) := by
    funext x
    exact kernelConvolution_shift_eq_translateInput_y K e f x
  rw [heq]
  exact h f hf

/-- Exact action of the Y convolution on any `ℓ¹` input. -/
theorem kernelConvolution_b1A2LowModelY_eq_quarter_translate_y
    {μ : ℝ} (hμ : 0 < μ) {f : TwoIndex → ℂ}
    (hf : MemLp f 1 Measure.count) (x : TwoIndex) :
    kernelConvolution (periodicKernel2 (b1A2LowModelY μ)) f x =
      (4 : ℂ)⁻¹ *
        (kernelConvolution (periodicKernel2 (b1A2LowModelZero μ))
            (lowYTranslateInput ![0, 1] f) x -
         kernelConvolution (periodicKernel2 (b1A2LowModelZero μ))
            (lowYTranslateInput (-![0, 1]) f) x) := by
  let K := periodicKernel2 (b1A2LowModelZero μ)
  have hKs : Summable K := (summable_b1A2LowPieces hμ).2.1
  have hm : Summable (fun n => K (n - ![0, 1])) :=
    hKs.comp_injective (lowYSubRightInjective ![0, 1])
  have hpi : Function.Injective (fun n : TwoIndex => n + ![0, 1]) := by
    intro a b hab
    have h := congrArg (fun z : TwoIndex => z - ![0, 1]) hab
    simpa only [add_sub_cancel_right] using h
  have hp : Summable (fun n => K (n + ![0, 1])) :=
    hKs.comp_injective hpi
  have hmf : Summable (fun y => K (x - y - ![0, 1]) * f y) :=
    summable_kernelConvolution_terms_of_memLp_or (p₀ := 1) (p₁ := 1)
      (by norm_num) (by norm_num) hm (Or.inl hf) x
  have hpf : Summable (fun y => K (x - y + ![0, 1]) * f y) := by
    apply summable_kernelConvolution_terms_of_memLp_or (p₀ := 1) (p₁ := 1)
      (by norm_num) (by norm_num) hp (Or.inl hf) x
  rw [show periodicKernel2 (b1A2LowModelY μ) = fun n => (4 : ℂ)⁻¹ *
      (K (n - ![0, 1]) - K (n + ![0, 1])) by
    funext n
    exact periodicKernel2_b1A2LowModelY_eq_quarter_shifts_y hμ n]
  change (∑' y, (4 : ℂ)⁻¹ *
    (K (x - y - ![0, 1]) - K (x - y + ![0, 1])) * f y) = _
  calc
    (∑' y, (4 : ℂ)⁻¹ *
        (K (x - y - ![0, 1]) - K (x - y + ![0, 1])) * f y) =
      ∑' y, (4 : ℂ)⁻¹ * (K (x - y - ![0, 1]) * f y -
        K (x - y + ![0, 1]) * f y) := by
      apply tsum_congr
      intro y
      ring
    _ = (4 : ℂ)⁻¹ * ((∑' y, K (x - y - ![0, 1]) * f y) -
        ∑' y, K (x - y + ![0, 1]) * f y) := by
      rw [tsum_mul_left, hmf.tsum_sub hpf]
    _ = _ := by
      have hpos : (∑' y, K (x - y - ![0, 1]) * f y) =
          kernelConvolution K (lowYTranslateInput ![0, 1] f) x :=
        kernelConvolution_shift_eq_translateInput_y K ![0, 1] f x
      have hneg : ∑' y, K (x - y + ![0, 1]) * f y =
          kernelConvolution K (lowYTranslateInput (-![0, 1]) f) x := by
        calc
          (∑' y, K (x - y + ![0, 1]) * f y) =
              kernelConvolution (fun n => K (n + ![0, 1])) f x := rfl
          _ = _ := kernelConvolution_add_eq_translateInput_y K ![0, 1] f x
      rw [hpos, hneg]

/-- **Main shift transport.**  An actual weak-(1,1) bound for the zero model
gives one for Y with exactly the same constant. -/
theorem hasWeakType_one_one_b1A2LowModelY_of_zero_y
    {μ : ℝ} (hμ : 0 < μ) {c : ℝ≥0∞}
    (hzero : HasWeakType
      (kernelConvolution (periodicKernel2 (b1A2LowModelZero μ))) 1 1
      Measure.count Measure.count c) :
    HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelY μ))) 1 1
      Measure.count Measure.count c := by
  let T := kernelConvolution (periodicKernel2 (b1A2LowModelZero μ))
  let Tp : (TwoIndex → ℂ) → (TwoIndex → ℂ) := fun f => T (lowYTranslateInput ![0, 1] f)
  let Tn : (TwoIndex → ℂ) → (TwoIndex → ℂ) := fun f => T (lowYTranslateInput (-![0, 1]) f)
  have hp0 : HasWeakType Tp 1 1 Measure.count Measure.count c :=
    hasWeakType_one_one_translateInput_y hzero ![0, 1]
  have hn0 : HasWeakType Tn 1 1 Measure.count Measure.count c :=
    hasWeakType_one_one_translateInput_y hzero (-![0, 1])
  have hp := hp0.const_smul' (by norm_num : (1 : ℝ≥0∞) ≠ 0) (4 : ℂ)⁻¹
  have hn := hn0.const_smul' (by norm_num : (1 : ℝ≥0∞) ≠ 0) (-(4 : ℂ)⁻¹)
  have hadd := hasWeakType_one_one_add_low hp hn
  have haddc : HasWeakType (fun f x => (((4 : ℂ)⁻¹) • Tp) f x +
      ((-(4 : ℂ)⁻¹) • Tn) f x) 1 1 Measure.count Measure.count c := by
    apply hasWeakType_twoIndex_mono_const hadd
    norm_num only [enorm_inv, enorm_neg]
    rw [← two_mul, ← mul_assoc]
    norm_num only []
    rw [show ‖(1 / 4 : ℂ)‖ₑ = (4 : ℝ≥0∞)⁻¹ by
      rw [enorm_eq_nnnorm]
      norm_num [ENNReal.coe_inv]]
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  intro f hf
  have heq : kernelConvolution (periodicKernel2 (b1A2LowModelY μ)) f =
      fun x => (((4 : ℂ)⁻¹) • Tp) f x + ((-(4 : ℂ)⁻¹) • Tn) f x := by
    funext x
    rw [kernelConvolution_b1A2LowModelY_eq_quarter_translate_y hμ hf x]
    simp only [Pi.smul_apply, smul_eq_mul, Tp, Tn]
    ring
  rw [heq]
  exact haddc f hf

/-- The existing zero-model CZ reduction supplies the only analytic input to
the preceding theorem. -/
theorem hasWeakType_one_one_b1A2LowModelY_of_zero_cz_y {μ : ℝ} (hμ : 0 < μ)
    [Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4)]
    [IsTwoSidedKernel 4 (convolutionCZKernel
      (periodicKernel2 (b1A2LowModelZero μ)))] :
    HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelY μ))) 1 1
      Measure.count Measure.count (2 * ((C10_0_3 4 : ℝ≥0∞) + 2)) :=
  hasWeakType_one_one_b1A2LowModelY_of_zero_y hμ
    (hasWeakType_one_one_b1A2LowModelZero_of_cz hμ)

#print axioms b1A2LowModelY_eq_quarter_character_zero_y
#print axioms periodicKernel2_b1A2LowModelY_eq_quarter_shifts_y
#print axioms kernelConvolution_shift_eq_translateInput_y
#print axioms measurePreserving_lowYTranslate
#print axioms hasWeakType_one_one_translateInput_y
#print axioms kernelConvolution_b1A2LowModelY_eq_quarter_translate_y
#print axioms hasWeakType_one_one_b1A2LowModelY_of_zero_y
#print axioms hasWeakType_one_one_b1A2LowModelY_of_zero_cz_y

end
end SquareIce.MassiveMultiplier
