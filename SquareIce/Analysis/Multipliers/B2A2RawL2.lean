import SquareIce.Analysis.Multipliers.LowFrequency.LowModelL2
import SquareIce.Analysis.Multipliers.MassiveFirstFamilyCoefficientRepresentations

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
    Measurable (b2A2SymbolTorus μ) :=
  measurable_secondOrderTorusLift (contDiff_periodicB2A2Coefficient hμ).continuous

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

private lemma periodicB2A2Coefficient_bound_on_cell {μ : ℝ} (hμ : 0 < μ) :
    ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖periodicB2A2Coefficient μ x y‖ ≤ 1 :=
  fun _ _ _ _ => norm_periodicB2A2Coefficient_le_one hμ _ _

lemma norm_b2A2SymbolLp_le_one {μ : ℝ} (hμ : 0 < μ) :
    ‖b2A2SymbolLp μ hμ‖ ≤ 1 :=
  norm_lowModelSymbolLp_le (periodicB2A2Coefficient μ)
    (contDiff_periodicB2A2Coefficient hμ).continuous 1 (periodicB2A2Coefficient_bound_on_cell hμ)

/-- Multiplication by the literal B2A2 symbol on torus `L²`. -/
def b2A2TorusMultiplication (μ : ℝ) (hμ : 0 < μ) : TwoL2 →L[ℂ] TwoL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (b2A2SymbolLp μ hμ)

lemma coeFn_b2A2TorusMultiplication {μ : ℝ} (hμ : 0 < μ) (f : TwoL2) :
    ⇑(b2A2TorusMultiplication μ hμ f) =ᵐ[volume]
      fun z => b2A2SymbolTorus μ z * f z :=
  coeFn_lowModelTorusMultiplication (periodicB2A2Coefficient μ)
    (contDiff_periodicB2A2Coefficient hμ).continuous 1 (periodicB2A2Coefficient_bound_on_cell hμ) f

lemma norm_b2A2TorusMultiplication_apply_le {μ : ℝ} (hμ : 0 < μ) (f : TwoL2) :
    ‖b2A2TorusMultiplication μ hμ f‖ ≤ ‖f‖ := by
  have h := norm_lowModelTorusMultiplication_apply_le (periodicB2A2Coefficient μ)
    (contDiff_periodicB2A2Coefficient hμ).continuous 1 (periodicB2A2Coefficient_bound_on_cell hμ) f
  rw [NNReal.coe_one, one_mul] at h
  exact h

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
  have h := norm_lowModelMultiplierOperator_apply_le (periodicB2A2Coefficient μ)
    (contDiff_periodicB2A2Coefficient hμ).continuous 1 (periodicB2A2Coefficient_bound_on_cell hμ) a
  rw [NNReal.coe_one, one_mul] at h
  exact h

/-- Mass-uniform `L²` operator-norm bound, with constant one. -/
theorem norm_b2A2MultiplierOperator_le_one {μ : ℝ} (hμ : 0 < μ) :
    ‖b2A2MultiplierOperator μ hμ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  simpa using norm_b2A2MultiplierOperator_apply_le hμ a

/-- The raw Fourier kernel of the literal B2A2 symbol. -/
def periodicB2A2Kernel (μ : ℝ) (k : TwoIndex) : ℂ :=
  UnitAddTorus.mFourierCoeff (b2A2SymbolTorus μ) k

/-- Identification with the regular period-one kernel, including Fourier
signs and the `2π` normalization. -/
theorem periodicB2A2Kernel_eq_periodicKernel2 {μ : ℝ} (hμ : 0 < μ)
    (k : TwoIndex) :
    periodicB2A2Kernel μ k = periodicKernel2 (periodicB2A2Coefficient μ) k := by
  symm
  exact periodicKernel2_eq_mFourierCoeff_lift
    (contDiff_periodicB2A2Coefficient hμ).continuous k

/-- Every matrix coefficient has the literal displacement `n-m`. -/
theorem b2A2MultiplierOperator_single {μ : ℝ} (hμ : 0 < μ) (n m : TwoIndex) :
    b2A2MultiplierOperator μ hμ (lp.single 2 m (1 : ℂ)) n =
      periodicB2A2Kernel μ (n - m) := by
  rw [periodicB2A2Kernel_eq_periodicKernel2 hμ]
  exact lowModelMultiplierOperator_single (periodicB2A2Coefficient μ)
    (contDiff_periodicB2A2Coefficient hμ).continuous 1 (periodicB2A2Coefficient_bound_on_cell hμ) n m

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
  rw [funext (periodicB2A2Kernel_eq_periodicKernel2 hμ)]
  exact kernelConvolution_periodicKernel2_eq_lowModelMultiplierOperator (periodicB2A2Coefficient μ)
    (contDiff_periodicB2A2Coefficient hμ).continuous 1 (periodicB2A2Coefficient_bound_on_cell hμ) a n

/-- **Unconditional mass-uniform strong type `(2,2)` of the literal raw B2A2
convolution**, with constant one on `TwoIndex` counting measure. -/
theorem hasStrongType_two_kernelConvolution_periodicB2A2 {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) 2 2
      Measure.count Measure.count 1 := by
  rw [funext (periodicB2A2Kernel_eq_periodicKernel2 hμ)]
  exact hasStrongType_two_kernelConvolution_periodicKernel2 (periodicB2A2Coefficient μ)
    (contDiff_periodicB2A2Coefficient hμ).continuous 1 (periodicB2A2Coefficient_bound_on_cell hμ)

end
end SquareIce.MassiveMultiplier
