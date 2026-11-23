import SquareIce.Analysis.FirstFamilyB1A2Bounds
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.Holder

/-!
# The massive `b₁A₂` multiplier on `ℓ²(ℤ²)`

This file constructs the operator associated to the literal symbol
`(exp(iθ₁)-1) A₂(θ)/(μ+Λ(θ))` from
`eq:massive.multiplier.symbols`.  It is multiplication by that symbol on the
two-torus, conjugated by the multivariate Fourier Hilbert basis.  Thus the
operator is defined on all of `ℓ²(Fin 2 → ℤ, ℂ)`, not merely on finite-support
vectors.  We prove a mass-uniform operator-norm bound and identify every
matrix coefficient with the corresponding Fourier coefficient of the symbol.

The source correspondence is `lem:mult`, especially `eq:mul1`, in
`attachments/autoformalise-the-lean-code-rnuv/main.tex`, lines 1688--1720.
This is the `L²` statement only.  No discrete Mikhlin theorem for `p ≠ 2`,
Coifman--Weiss transference, or estimate on the augmented height space is
claimed here.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal
open Filter MeasureTheory Set Complex AddCircle

/-- Use the same normalized probability Haar measure as `AddCircleMulti`. -/
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace SquareIce.MassiveMultiplier

noncomputable section

set_option maxHeartbeats 800000

/-- The two-dimensional unit torus used by Mathlib's multivariate Fourier
basis.  Its real coordinates are normalized to have period one. -/
abbrev TwoTorus := UnitAddTorus (Fin 2)

/-- Fourier frequencies on `ℤ²`, implemented as functions on the two-element
coordinate type. -/
abbrev TwoIndex := Fin 2 → ℤ

/-- Complex `L²` on the two-torus with normalized product Haar measure. -/
abbrev TwoL2 := Lp ℂ 2 (volume : Measure TwoTorus)

@[continuity] private lemma continuous_unitExp : Continuous Transverse.unitExp := by
  unfold Transverse.unitExp
  fun_prop

/-- Joint continuity of the literal massive symbol. -/
lemma continuous_firstFamilyB1A2 (μ : ℝ) (hμ : 0 < μ) :
    Continuous (fun p : ℝ × ℝ => firstFamilyB1A2 μ p.1 p.2) := by
  unfold firstFamilyB1A2 Transverse.A2 massiveDenominator massiveLambda
  have hx : Continuous (fun p : ℝ × ℝ => Transverse.unitExp p.1) :=
    continuous_unitExp.comp continuous_fst
  have hy : Continuous (fun p : ℝ × ℝ => Transverse.unitExp p.2) :=
    continuous_unitExp.comp continuous_snd
  apply Continuous.div
  · exact (hx.sub continuous_const).mul
      (((hx.sub continuous_const).neg).mul (hy.add continuous_const))
  · fun_prop
  · intro p
    exact_mod_cast (massiveDenominator_pos (x := p.1) (y := p.2) hμ).ne'

/-- The representative of a circle coordinate in `(0,1]`. -/
def representative (z : TwoTorus) (i : Fin 2) : ℝ :=
  ((AddCircle.equivIoc 1 0 (z i)) : ℝ)

lemma measurable_representative (i : Fin 2) :
    Measurable (fun z : TwoTorus => representative z i) := by
  exact (AddCircle.measurableEquivIoc 1 0).measurable.subtype_coe.comp
    (measurable_pi_apply i)

private lemma continuous_scaledFirstFamily (μ : ℝ) (hμ : 0 < μ) :
    Continuous (fun p : ℝ × ℝ =>
      firstFamilyB1A2 μ (2 * Real.pi * p.1) (2 * Real.pi * p.2)) := by
  have hp : Continuous (fun p : ℝ × ℝ =>
      (2 * Real.pi * p.1, 2 * Real.pi * p.2)) := by fun_prop
  have h := (continuous_firstFamilyB1A2 μ hμ).comp hp
  exact h

/-- The literal `b₁A₂` symbol in angular coordinates `θᵢ = 2πzᵢ`.
The choice of fundamental square is measure-theoretically immaterial; using
`representative` makes the matrix-coefficient formula completely explicit. -/
def massiveSymbolTorus (μ : ℝ) (z : TwoTorus) : ℂ :=
  firstFamilyB1A2 μ (2 * Real.pi * representative z 0)
    (2 * Real.pi * representative z 1)

lemma measurable_massiveSymbolTorus (μ : ℝ) (hμ : 0 < μ) :
    Measurable (massiveSymbolTorus μ) := by
  have hp : Measurable (fun z : TwoTorus =>
      (representative z 0, representative z 1)) :=
    (measurable_representative 0).prodMk (measurable_representative 1)
  have h := (continuous_scaledFirstFamily μ hμ).measurable.comp hp
  exact h

lemma norm_massiveSymbolTorus_le {μ : ℝ} (hμ : 0 < μ) (z : TwoTorus) :
    ‖massiveSymbolTorus μ z‖ ≤ 2 := by
  exact norm_firstFamilyB1A2_le_two hμ _ _

lemma memLp_massiveSymbolTorus_top {μ : ℝ} (hμ : 0 < μ) :
    MemLp (massiveSymbolTorus μ) ∞ (volume : Measure TwoTorus) := by
  apply memLp_top_of_bound (measurable_massiveSymbolTorus μ hμ).aestronglyMeasurable 2
  exact Filter.Eventually.of_forall (norm_massiveSymbolTorus_le hμ)

/-- The massive symbol as an `L∞` vector. -/
def massiveSymbolLp (μ : ℝ) (hμ : 0 < μ) :
    Lp ℂ ∞ (volume : Measure TwoTorus) :=
  (memLp_massiveSymbolTorus_top hμ).toLp (massiveSymbolTorus μ)

lemma norm_massiveSymbolLp_le {μ : ℝ} (hμ : 0 < μ) :
    ‖massiveSymbolLp μ hμ‖ ≤ 2 := by
  have hbound : ∀ᵐ z ∂(volume : Measure TwoTorus),
      ‖massiveSymbolLp μ hμ z‖ ≤ 2 := by
    filter_upwards [(memLp_massiveSymbolTorus_top hμ).coeFn_toLp] with z hz
    calc
      ‖massiveSymbolLp μ hμ z‖ = ‖massiveSymbolTorus μ z‖ := congrArg norm hz
      _ ≤ 2 := norm_massiveSymbolTorus_le hμ z
  simpa using Lp.norm_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 2) hbound

/-- Multiplication by the actual massive symbol on torus `L²`. -/
def massiveTorusMultiplication (μ : ℝ) (hμ : 0 < μ) : TwoL2 →L[ℂ] TwoL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (massiveSymbolLp μ hμ)

lemma norm_massiveTorusMultiplication_apply_le {μ : ℝ} (hμ : 0 < μ)
    (f : TwoL2) : ‖massiveTorusMultiplication μ hμ f‖ ≤ 2 * ‖f‖ := by
  rw [massiveTorusMultiplication, ContinuousLinearMap.holderL_apply_apply]
  calc
    ‖ContinuousLinearMap.holder 2 (ContinuousLinearMap.mul ℂ ℂ)
        (massiveSymbolLp μ hμ) f‖ ≤
        ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖massiveSymbolLp μ hμ‖ * ‖f‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * ‖massiveSymbolLp μ hμ‖ * ‖f‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le _ _
    _ = ‖massiveSymbolLp μ hμ‖ * ‖f‖ := by ring
    _ ≤ 2 * ‖f‖ :=
      mul_le_mul_of_nonneg_right (norm_massiveSymbolLp_le hμ) (norm_nonneg _)

/-- The exact two-variable Fourier Hilbert basis. -/
def unitTwoFourierBasis : HilbertBasis TwoIndex ℂ TwoL2 :=
  UnitAddTorus.mFourierBasis

/-- The Fourier unitary, with inverse suppressed in the formulas below. -/
local notation "ℱ" => (HilbertBasis.repr unitTwoFourierBasis)

/-- The genuine massive Fourier multiplier on all of `ℓ²(ℤ²)`. -/
def massiveMultiplierOperator (μ : ℝ) (hμ : 0 < μ) :
    lp (fun _ : TwoIndex => ℂ) 2 →L[ℂ] lp (fun _ : TwoIndex => ℂ) 2 :=
  (ℱ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((massiveTorusMultiplication μ hμ).comp
      (ℱ).symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma massiveMultiplierOperator_apply {μ : ℝ} (hμ : 0 < μ)
    (a : lp (fun _ : TwoIndex => ℂ) 2) :
    massiveMultiplierOperator μ hμ a =
      (ℱ) (massiveTorusMultiplication μ hμ ((ℱ).symm a)) := rfl

lemma norm_massiveMultiplierOperator_apply_le {μ : ℝ} (hμ : 0 < μ)
    (a : lp (fun _ : TwoIndex => ℂ) 2) :
    ‖massiveMultiplierOperator μ hμ a‖ ≤ 2 * ‖a‖ := by
  rw [massiveMultiplierOperator_apply, (ℱ).norm_map]
  calc
    ‖massiveTorusMultiplication μ hμ ((ℱ).symm a)‖ ≤ 2 * ‖(ℱ).symm a‖ :=
      norm_massiveTorusMultiplication_apply_le hμ _
    _ = 2 * ‖a‖ := by rw [(ℱ).symm.norm_map]

/-- **Mass-uniform `L²` boundedness of the literal massive multiplier.** -/
theorem norm_massiveMultiplierOperator_le {μ : ℝ} (hμ : 0 < μ) :
    ‖massiveMultiplierOperator μ hμ‖ ≤ 2 := by
  exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (norm_massiveMultiplierOperator_apply_le hμ)

lemma coeFn_massiveTorusMultiplication {μ : ℝ} (hμ : 0 < μ) (f : TwoL2) :
    ⇑(massiveTorusMultiplication μ hμ f) =ᵐ[volume]
      fun z => massiveSymbolTorus μ z * f z := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
      (r := (2 : ℝ≥0∞)) (massiveSymbolLp μ hμ) f,
    (memLp_massiveSymbolTorus_top hμ).coeFn_toLp] with z h hz
  calc
    massiveTorusMultiplication μ hμ f z = massiveSymbolLp μ hμ z * f z := by
      simpa [massiveTorusMultiplication, ContinuousLinearMap.holderL_apply_apply] using h
    _ = massiveSymbolTorus μ z * f z := congrArg (fun w => w * f z) hz

lemma unitTwoFourierBasis_apply (m : TwoIndex) :
    unitTwoFourierBasis m = UnitAddTorus.mFourierLp 2 m := by
  exact congrFun UnitAddTorus.coe_mFourierBasis m

lemma unitTwoFourierBasis_repr_apply (f : TwoL2) (n : TwoIndex) :
    unitTwoFourierBasis.repr f n = UnitAddTorus.mFourierCoeff (⇑f) n := by
  exact UnitAddTorus.mFourierBasis_repr f n

/-- The convolution coefficient attached to the literal massive symbol. -/
def massiveB1A2Kernel (μ : ℝ) (k : TwoIndex) : ℂ :=
  UnitAddTorus.mFourierCoeff (massiveSymbolTorus μ) k

/-- Every matrix coefficient is the intended Fourier coefficient, with the
translation-invariant displacement `n - m`. -/
theorem massiveMultiplierOperator_single {μ : ℝ} (hμ : 0 < μ) (n m : TwoIndex) :
    massiveMultiplierOperator μ hμ (lp.single 2 m (1 : ℂ)) n =
      massiveB1A2Kernel μ (n - m) := by
  rw [massiveMultiplierOperator_apply]
  change unitTwoFourierBasis.repr (massiveTorusMultiplication μ hμ
    (unitTwoFourierBasis.repr.symm (lp.single 2 m (1 : ℂ)))) n = _
  rw [unitTwoFourierBasis.repr_symm_single, unitTwoFourierBasis_apply,
    unitTwoFourierBasis_repr_apply]
  unfold UnitAddTorus.mFourierCoeff massiveB1A2Kernel
  apply integral_congr_ae
  filter_upwards [coeFn_massiveTorusMultiplication hμ (UnitAddTorus.mFourierLp 2 m),
    UnitAddTorus.coeFn_mFourierLp 2 m] with z hmul hm
  rw [hmul, hm]
  simp only [smul_eq_mul]
  rw [show -(n - m) = -n + m by abel, UnitAddTorus.mFourier_add]
  ring

/-- The torus symbol is literally the paper's quotient, including its sign and
non-cancelling numerator. -/
theorem massiveSymbolTorus_eq_paper (μ : ℝ) (z : TwoTorus) :
    massiveSymbolTorus μ z =
      (Transverse.unitExp (2 * Real.pi * representative z 0) - 1) *
        Transverse.A2 (2 * Real.pi * representative z 0)
          (2 * Real.pi * representative z 1) /
        ((μ + Transverse.complexGradientSymbol
          (2 * Real.pi * representative z 0)
          (2 * Real.pi * representative z 1) : ℝ) : ℂ) := by
  exact firstFamilyB1A2_eq_paper _ _ _

/-- Fundamental-square integral formula for the convolution coefficients.
The exponentials use the same sign convention as `mFourierCoeff`. -/
theorem massiveB1A2Kernel_eq_integral (μ : ℝ) (k : TwoIndex) :
    massiveB1A2Kernel μ k =
      ∫ x in {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
        UnitAddTorus.mFourier (-k) (fun i => (x i : UnitAddCircle)) •
          firstFamilyB1A2 μ (2 * Real.pi * x 0) (2 * Real.pi * x 1) := by
  rw [massiveB1A2Kernel,
    UnitAddTorus.mFourierCoeff_eq_integral (massiveSymbolTorus μ) k (fun _ => (0 : ℝ))]
  simp only [zero_add]
  have hs : MeasurableSet {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
    rw [show {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin 2 => Set.Ioc (0 : ℝ) 1) by ext x; simp]
    rw [measurableSet_pi Set.countable_univ]
    exact Or.inl (fun _ _ => measurableSet_Ioc)
  apply setIntegral_congr_fun hs
  intro x hx
  have hx0 : x 0 ∈ Set.Ioc (0 : ℝ) (0 + 1) := by simpa using hx 0
  have hx1 : x 1 ∈ Set.Ioc (0 : ℝ) (0 + 1) := by simpa using hx 1
  have hr0 : representative (fun i => (x i : UnitAddCircle)) 0 = x 0 := by
    unfold representative
    rw [AddCircle.equivIoc_coe_eq hx0]
  have hr1 : representative (fun i => (x i : UnitAddCircle)) 1 = x 1 := by
    unfold representative
    rw [AddCircle.equivIoc_coe_eq hx1]
  simp only [massiveSymbolTorus, hr0, hr1]

#print axioms norm_massiveMultiplierOperator_le
#print axioms massiveMultiplierOperator_single
#print axioms massiveSymbolTorus_eq_paper
#print axioms massiveB1A2Kernel_eq_integral

end
end SquareIce.MassiveMultiplier
