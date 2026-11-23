import SquareIce.Analysis.FirstFamilyLpBridge
import SquareIce.Analysis.MassiveFirstFamilyCoefficientRepresentations

/-!
# Mass-uniform raw `L²` bound for the literal `b₂A₂` channel

The symbol here is exactly `(exp(iθ₂)-1) * A₂/(μ+Λ)`, in the period-one
normalization `periodicB2A2Coefficient`.  The improved pointwise bound is
`1`, rather than only the Mikhlin rectangle budget.  It follows from
`2ab ≤ a²+b²`, with `a = |exp(iθ₁)-1|` and `b = |exp(iθ₂)-1|`.

We construct the Fourier multiplier on all of `ℓ²(TwoIndex)`, identify its
matrix coefficients with the literal periodic kernel, and prove that raw
`kernelConvolution` has strong type `(2,2)` with constant one on counting
measure.  This is a raw-space result only: it is not transference to a
stationary action, a full finite-`p` theorem, or completion of `eq:mul1`.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal
open Filter MeasureTheory Set Complex AddCircle

noncomputable local instance b2A2RawL2MeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance b2A2RawL2Haar : Measure.IsAddHaarMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance b2A2RawL2Probability : IsProbabilityMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin

set_option maxHeartbeats 800000

/-- The literal `b₂A₂` symbol has mass-uniform pointwise norm at most one.
The estimate holds at every frequency, including the zero mode. -/
theorem norm_firstFamilyB2A2_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖firstFamilyB2A2 μ x y‖ ≤ 1 := by
  rw [firstFamilyB2A2, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (massiveDenominator_pos (x := x) (y := y) hμ)]
  rw [div_le_one (massiveDenominator_pos (x := x) (y := y) hμ)]
  simp only [Transverse.A2, norm_mul, norm_neg]
  have hplus := norm_unitExp_add_one_le y
  have hx := Complex.normSq_nonneg (unitExp x - 1)
  have hy := Complex.normSq_nonneg (unitExp y - 1)
  have hab := sq_nonneg (‖unitExp x - 1‖ - ‖unitExp y - 1‖)
  have hxnorm : Complex.normSq (unitExp x - 1) = ‖unitExp x - 1‖ ^ 2 :=
    Complex.normSq_eq_norm_sq _
  have hynorm : Complex.normSq (unitExp y - 1) = ‖unitExp y - 1‖ ^ 2 :=
    Complex.normSq_eq_norm_sq _
  unfold massiveDenominator
  rw [massiveLambda_eq_complexGradientSymbol]
  unfold complexGradientSymbol
  rw [hxnorm, hynorm]
  calc
    ‖unitExp y - 1‖ * (‖unitExp x - 1‖ * ‖unitExp y + 1‖) ≤
        ‖unitExp y - 1‖ * (‖unitExp x - 1‖ * 2) := by
      gcongr
    _ ≤ μ + (‖unitExp x - 1‖ ^ 2 + ‖unitExp y - 1‖ ^ 2) := by
      nlinarith [norm_nonneg (unitExp x - 1), norm_nonneg (unitExp y - 1)]

/-- The same bound in the period-one normalization used for raw Fourier
coefficients. -/
theorem norm_periodicB2A2Coefficient_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖periodicB2A2Coefficient μ x y‖ ≤ 1 :=
  norm_firstFamilyB2A2_le_one hμ _ _

/-- On a massless diagonal, away from the denominator zero, the literal
symbol has an elementary exact closed form. -/
theorem firstFamilyB2A2_massless_diagonal {t : ℝ}
    (ht : (2 - 2 * Real.cos t : ℝ) ≠ 0) :
    firstFamilyB2A2 0 t t = unitExp t * (unitExp t + 1) / 2 := by
  have hden : (massiveDenominator 0 t t : ℂ) =
      2 * ((2 - 2 * Real.cos t : ℝ) : ℂ) := by
    unfold massiveDenominator massiveLambda
    push_cast
    ring
  have hnum : (unitExp t - 1) * Transverse.A2 t t =
      -(unitExp t - 1) ^ 2 * (unitExp t + 1) := by
    unfold Transverse.A2
    ring
  rw [firstFamilyB2A2, hden, hnum, ← unitExp_mul_two_sub_two_cos]
  have htC : (((2 - 2 * Real.cos t : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast ht
  have htR : (2 * (1 - Real.cos t) : ℝ) ≠ 0 := by
    intro h
    apply ht
    linarith
  have htC' : (((2 * (1 - Real.cos t) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast htR
  field_simp [htC, htC']

/-- The massless symbol vanishes identically on the coordinate axis. -/
theorem firstFamilyB2A2_massless_axis (y : ℝ) :
    firstFamilyB2A2 0 0 y = 0 := by
  simp [firstFamilyB2A2, Transverse.A2, Transverse.unitExp]

/-- Along the diagonal, the massless low-frequency limit is therefore one.
Together with `firstFamilyB2A2_massless_axis`, this identifies a genuinely
direction-dependent low model, not a single bounded limit at the origin. -/
theorem tendsto_firstFamilyB2A2_massless_diagonal :
    Tendsto (fun t => firstFamilyB2A2 0 t t) (𝓝[>] 0) (𝓝 1) := by
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 2 * Real.pi :=
    (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      (Iio_mem_nhds (by positivity : (0 : ℝ) < 2 * Real.pi))
  have heq : (fun t => firstFamilyB2A2 0 t t) =ᶠ[𝓝[>] 0]
      (fun t => unitExp t * (unitExp t + 1) / 2) := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with t ht0 ht2
    change 0 < t at ht0
    have hcos : Real.cos t ≠ 1 := by
      intro hc
      have hz := (Real.cos_eq_one_iff_of_lt_of_lt
        (by linarith [Real.pi_pos]) ht2).mp hc
      exact ht0.ne' hz
    apply firstFamilyB2A2_massless_diagonal
    intro hz
    apply hcos
    linarith
  have hu : Tendsto unitExp (𝓝[>] 0) (𝓝 1) := by
    have h := (contDiff_unitExp.continuous.tendsto 0).mono_left
      (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa [Transverse.unitExp] using h
  have hh : Tendsto (fun t : ℝ => unitExp t * (unitExp t + 1) / 2)
      (𝓝[>] 0) (𝓝 (1 * (1 + 1) / 2 : ℂ)) :=
    (hu.mul (hu.add tendsto_const_nhds)).div_const 2
  have hh' : Tendsto (fun t : ℝ => unitExp t * (unitExp t + 1) / 2)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using hh
  exact hh'.congr' heq.symm

/-- The literal B2A2 symbol on the normalized two-torus. -/
def b2A2SymbolTorus (μ : ℝ) (z : TwoTorus) : ℂ :=
  periodicB2A2Coefficient μ (representative z 0) (representative z 1)

lemma measurable_b2A2SymbolTorus (μ : ℝ) (hμ : 0 < μ) :
    Measurable (b2A2SymbolTorus μ) := by
  have hp : Measurable (fun z : TwoTorus =>
      (representative z 0, representative z 1)) :=
    (measurable_representative 0).prodMk (measurable_representative 1)
  have h := (contDiff_periodicB2A2Coefficient hμ).continuous.measurable.comp hp
  exact h

lemma norm_b2A2SymbolTorus_le_one {μ : ℝ} (hμ : 0 < μ) (z : TwoTorus) :
    ‖b2A2SymbolTorus μ z‖ ≤ 1 :=
  norm_periodicB2A2Coefficient_le_one hμ _ _

lemma memLp_b2A2SymbolTorus_top {μ : ℝ} (hμ : 0 < μ) :
    MemLp (b2A2SymbolTorus μ) ∞ (volume : Measure TwoTorus) :=
  memLp_top_of_bound (measurable_b2A2SymbolTorus μ hμ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_b2A2SymbolTorus_le_one hμ))

/-- The B2A2 symbol as an `L∞` vector. -/
def b2A2SymbolLp (μ : ℝ) (hμ : 0 < μ) : Lp ℂ ∞ (volume : Measure TwoTorus) :=
  (memLp_b2A2SymbolTorus_top hμ).toLp (b2A2SymbolTorus μ)

lemma norm_b2A2SymbolLp_le_one {μ : ℝ} (hμ : 0 < μ) :
    ‖b2A2SymbolLp μ hμ‖ ≤ 1 := by
  have hbound : ∀ᵐ z ∂(volume : Measure TwoTorus),
      ‖b2A2SymbolLp μ hμ z‖ ≤ 1 := by
    filter_upwards [(memLp_b2A2SymbolTorus_top hμ).coeFn_toLp] with z hz
    calc
      ‖b2A2SymbolLp μ hμ z‖ = ‖b2A2SymbolTorus μ z‖ := congrArg norm hz
      _ ≤ 1 := norm_b2A2SymbolTorus_le_one hμ z
  simpa using Lp.norm_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 1) hbound

/-- Multiplication by the literal B2A2 symbol on torus `L²`. -/
def b2A2TorusMultiplication (μ : ℝ) (hμ : 0 < μ) : TwoL2 →L[ℂ] TwoL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (b2A2SymbolLp μ hμ)

lemma coeFn_b2A2TorusMultiplication {μ : ℝ} (hμ : 0 < μ) (f : TwoL2) :
    ⇑(b2A2TorusMultiplication μ hμ f) =ᵐ[volume]
      fun z => b2A2SymbolTorus μ z * f z := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
      (r := (2 : ℝ≥0∞)) (b2A2SymbolLp μ hμ) f,
    (memLp_b2A2SymbolTorus_top hμ).coeFn_toLp] with z h hz
  calc
    b2A2TorusMultiplication μ hμ f z = b2A2SymbolLp μ hμ z * f z := by
      simpa [b2A2TorusMultiplication, ContinuousLinearMap.holderL_apply_apply] using h
    _ = b2A2SymbolTorus μ z * f z := congrArg (fun w => w * f z) hz

lemma norm_b2A2TorusMultiplication_apply_le {μ : ℝ} (hμ : 0 < μ) (f : TwoL2) :
    ‖b2A2TorusMultiplication μ hμ f‖ ≤ ‖f‖ := by
  rw [b2A2TorusMultiplication, ContinuousLinearMap.holderL_apply_apply]
  calc
    ‖ContinuousLinearMap.holder 2 (ContinuousLinearMap.mul ℂ ℂ)
        (b2A2SymbolLp μ hμ) f‖ ≤
        ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖b2A2SymbolLp μ hμ‖ * ‖f‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * ‖b2A2SymbolLp μ hμ‖ * ‖f‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le _ _
    _ = ‖b2A2SymbolLp μ hμ‖ * ‖f‖ := by ring
    _ ≤ 1 * ‖f‖ :=
      mul_le_mul_of_nonneg_right (norm_b2A2SymbolLp_le_one hμ) (norm_nonneg _)
    _ = ‖f‖ := one_mul _

local notation "ℱ" => (HilbertBasis.repr unitTwoFourierBasis)

/-- The genuine literal B2A2 Fourier multiplier on all of `ℓ²(ℤ²)`. -/
def b2A2MultiplierOperator (μ : ℝ) (hμ : 0 < μ) :
    lp (fun _ : TwoIndex => ℂ) 2 →L[ℂ] lp (fun _ : TwoIndex => ℂ) 2 :=
  (ℱ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((b2A2TorusMultiplication μ hμ).comp
      (ℱ).symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma b2A2MultiplierOperator_apply {μ : ℝ} (hμ : 0 < μ)
    (a : lp (fun _ : TwoIndex => ℂ) 2) :
    b2A2MultiplierOperator μ hμ a =
      (ℱ) (b2A2TorusMultiplication μ hμ ((ℱ).symm a)) := rfl

lemma norm_b2A2MultiplierOperator_apply_le {μ : ℝ} (hμ : 0 < μ)
    (a : lp (fun _ : TwoIndex => ℂ) 2) :
    ‖b2A2MultiplierOperator μ hμ a‖ ≤ ‖a‖ := by
  rw [b2A2MultiplierOperator_apply, (ℱ).norm_map]
  calc
    ‖b2A2TorusMultiplication μ hμ ((ℱ).symm a)‖ ≤ ‖(ℱ).symm a‖ :=
      norm_b2A2TorusMultiplication_apply_le hμ _
    _ = ‖a‖ := (ℱ).symm.norm_map a

/-- Mass-uniform `L²` operator-norm bound, with constant one. -/
theorem norm_b2A2MultiplierOperator_le_one {μ : ℝ} (hμ : 0 < μ) :
    ‖b2A2MultiplierOperator μ hμ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  simpa using norm_b2A2MultiplierOperator_apply_le hμ a

/-- The raw Fourier kernel of the literal B2A2 symbol. -/
def periodicB2A2Kernel (μ : ℝ) (k : TwoIndex) : ℂ :=
  UnitAddTorus.mFourierCoeff (b2A2SymbolTorus μ) k

/-- Every matrix coefficient has the literal displacement `n-m`. -/
theorem b2A2MultiplierOperator_single {μ : ℝ} (hμ : 0 < μ) (n m : TwoIndex) :
    b2A2MultiplierOperator μ hμ (lp.single 2 m (1 : ℂ)) n =
      periodicB2A2Kernel μ (n - m) := by
  rw [b2A2MultiplierOperator_apply]
  change unitTwoFourierBasis.repr (b2A2TorusMultiplication μ hμ
    (unitTwoFourierBasis.repr.symm (lp.single 2 m (1 : ℂ)))) n = _
  rw [unitTwoFourierBasis.repr_symm_single, unitTwoFourierBasis_apply,
    unitTwoFourierBasis_repr_apply]
  unfold UnitAddTorus.mFourierCoeff periodicB2A2Kernel
  apply integral_congr_ae
  filter_upwards [coeFn_b2A2TorusMultiplication hμ (UnitAddTorus.mFourierLp 2 m),
    UnitAddTorus.coeFn_mFourierLp 2 m] with z hmul hm
  rw [hmul, hm]
  simp only [smul_eq_mul]
  rw [show -(n - m) = -n + m by abel, UnitAddTorus.mFourier_add]
  ring

/-- Identification with the regular period-one kernel, including Fourier
signs and the `2π` normalization. -/
theorem periodicB2A2Kernel_eq_periodicKernel2 {μ : ℝ} (hμ : 0 < μ)
    (k : TwoIndex) :
    periodicB2A2Kernel μ k = periodicKernel2 (periodicB2A2Coefficient μ) k := by
  symm
  exact periodicKernel2_eq_mFourierCoeff_lift
    (contDiff_periodicB2A2Coefficient hμ).continuous k

theorem summable_periodicB2A2Kernel {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicB2A2Kernel μ) := by
  apply (summable_periodicKernel2_periodicB2A2Coefficient hμ).congr
  intro k
  exact (periodicB2A2Kernel_eq_periodicKernel2 hμ k).symm

/-- The Fourier `L²` operator is literally raw kernel convolution, on every
`ℓ²` vector and not only on finite-support inputs. -/
theorem kernelConvolution_periodicB2A2_eq {μ : ℝ} (hμ : 0 < μ)
    (a : lp (fun _ : TwoIndex => ℂ) 2) (n : TwoIndex) :
    kernelConvolution (periodicB2A2Kernel μ) (fun m => a m) n =
      b2A2MultiplierOperator μ hμ a n := by
  let T := b2A2MultiplierOperator μ hμ
  have ha : HasSum (fun m => lp.single 2 m (a m)) a :=
    lp.hasSum_single (by norm_num) a
  have hT : HasSum (fun m => T (lp.single 2 m (a m))) (T a) :=
    ha.map T T.continuous
  have hEval : HasSum
      (fun m => lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n
        (T (lp.single 2 m (a m))))
      (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T a)) :=
    hT.map (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n)
      (lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n).continuous
  calc
    kernelConvolution (periodicB2A2Kernel μ) (fun m => a m) n =
        ∑' m, lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n
          (T (lp.single 2 m (a m))) := by
      apply tsum_congr
      intro m
      change periodicB2A2Kernel μ (n - m) * a m =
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
        _ = a m * periodicB2A2Kernel μ (n - m) := by
          rw [show E (T (lp.single 2 m (1 : ℂ))) =
            b2A2MultiplierOperator μ hμ (lp.single 2 m (1 : ℂ)) n from rfl,
            b2A2MultiplierOperator_single hμ]
        _ = periodicB2A2Kernel μ (n - m) * a m := mul_comm _ _
    _ = lp.evalCLM ℂ (fun _ : TwoIndex => ℂ) 2 n (T a) := hEval.tsum_eq
    _ = b2A2MultiplierOperator μ hμ a n := rfl

/-- **Unconditional mass-uniform strong type `(2,2)` of the literal raw B2A2
convolution**, with constant one on `TwoIndex` counting measure. -/
theorem hasStrongType_two_kernelConvolution_periodicB2A2 {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) 2 2
      Measure.count Measure.count 1 := by
  intro f hf
  let v := memLpTwoToLp hf
  let T := b2A2MultiplierOperator μ hμ
  have hconv : kernelConvolution (periodicB2A2Kernel μ) f =
      (T v : TwoIndex → ℂ) := by
    funext n
    exact kernelConvolution_periodicB2A2_eq hμ v n
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hnorm_out : eLpNorm (kernelConvolution (periodicB2A2Kernel μ) f) 2
      Measure.count ^ 2 = ENNReal.ofReal (‖T v‖ ^ 2) := by
    rw [hconv, eLpNorm_two_count_eq_ofReal_norm_sq]
  have hnorm_in : eLpNorm f 2 Measure.count ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [← coe_memLpTwoToLp hf, eLpNorm_two_count_eq_ofReal_norm_sq]
  apply ENNReal.le_of_rpow_le (by norm_num : (0 : ℝ) < 2)
  simp only [ENNReal.rpow_ofNat]
  have hTC : ‖T v‖ ≤ ‖v‖ := norm_b2A2MultiplierOperator_apply_le hμ v
  have hreal : ‖T v‖ ^ 2 ≤ (1 : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [norm_nonneg v, norm_nonneg (T v)]
  have he := ENNReal.ofReal_le_ofReal hreal
  calc
    eLpNorm (kernelConvolution (periodicB2A2Kernel μ) f) 2 Measure.count ^ 2 =
        ENNReal.ofReal (‖T v‖ ^ 2) := hnorm_out
    _ ≤ ENNReal.ofReal ((1 : ℝ) ^ 2 * ‖v‖ ^ 2) := he
    _ = (((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm f 2 Measure.count) ^ 2 := by
      rw [mul_pow, hnorm_in]
      calc
        ENNReal.ofReal ((1 : ℝ) ^ 2 * ‖v‖ ^ 2) =
            ENNReal.ofReal ((1 : ℝ) ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) :=
          ENNReal.ofReal_mul (sq_nonneg 1)
        _ = ((1 : ℝ≥0) : ℝ≥0∞) ^ 2 * ENNReal.ofReal (‖v‖ ^ 2) := by
          norm_num

end
end SquareIce.MassiveMultiplier
