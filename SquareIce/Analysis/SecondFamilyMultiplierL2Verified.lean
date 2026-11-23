import SquareIce.Analysis.MassiveSecondFamilyB2A1Transference

/-!
Independent m3 verification note.  The upstream companion file failed to
compile and was not verified.  This copy changes proofs only: it exposes the
measurable-composition term separately, splits the two norm monotonicity steps
(and their trailing `1 * ‖f‖` normalizations), and unfolds `secondSymbolTorus`
in the pointwise multiplication hypothesis before the coefficient calculation.
The definitions and theorem statements are unchanged from the upstream file.
-/

/-!
# The literal second-family multiplier on `ℓ²(ℤ²)`, with a mass-uniform bound

`eq:mul2` of `lem:mult` in `main.tex` needs `μ^{1/2}u_i` bounded *uniformly in
`μ`*.  The `ℓ¹`/transference route of `MassiveSecondFamilyB2A1Transference`
proves the all-`Lp` statement with the exact kernel constant (finite for each
`μ`, with the exact `√μ` factor), and the mass-uniform bound on the symbol
itself.  This file supplies the operator-level `p = 2` form: the actual
`ℓ²(Fin 2 → ℤ, ℂ)` multiplier attached to the literal symbol `√μ A₁/(μ+Λ)`,
with

* the mass-uniform operator-norm bound `‖T‖ ≤ 1` for every `μ > 0`, and
* every matrix coefficient identified with the Fourier coefficient of the
  symbol, i.e. with `periodicSecondSymbol1Kernel`.

It mirrors the accepted `massiveMultiplierOperator` for literal `b₁A₂`,
including the `L∞`-multiplication construction and the `L²` Fourier conjugation.
No `p ≠ 2` mass-uniform statement is claimed.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal
open Filter MeasureTheory Set Complex AddCircle

/-- Use the same normalized probability Haar measure as `AddCircleMulti`. -/
noncomputable local instance secondFamilyMultiplierL2UnitAddCircleMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance secondFamilyMultiplierL2UnitAddCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance secondFamilyMultiplierL2UnitAddCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace SquareIce
namespace MassiveMultiplier

noncomputable section

set_option maxHeartbeats 800000

open Transverse DiscreteMikhlin InfiniteVolume InfiniteVolume.PhaseAugmented

/-- The literal `√μ A₁/(μ+Λ)` symbol on the two-torus, in angular coordinates
`θᵢ = 2π zᵢ`. -/
def secondSymbolTorus (μ : ℝ) (z : TwoTorus) : ℂ :=
  periodicSecondSymbol1 μ (representative z 0) (representative z 1)

lemma continuous_secondSymbolTorus' {μ : ℝ} (hμ : 0 < μ) :
    Continuous (fun p : ℝ × ℝ =>
      periodicSecondSymbol1 μ p.1 p.2) :=
  (contDiff_periodicSecondSymbol1 hμ).continuous

lemma measurable_secondSymbolTorus (μ : ℝ) (hμ : 0 < μ) :
    Measurable (secondSymbolTorus μ) := by
  have hp : Measurable (fun z : TwoTorus =>
      (representative z 0, representative z 1)) :=
    (measurable_representative 0).prodMk (measurable_representative 1)
  have h := (continuous_secondSymbolTorus' hμ).measurable.comp hp
  exact h

/-- **Mass-uniform bound of the literal symbol on the torus**:
`√μ‖A₁‖/(μ+Λ) ≤ 1` for every `μ > 0` and every frequency. -/
lemma norm_secondSymbolTorus_le {μ : ℝ} (hμ : 0 < μ) (z : TwoTorus) :
    ‖secondSymbolTorus μ z‖ ≤ 1 :=
  norm_periodicSecondSymbol1_le hμ _ _

lemma memLp_secondSymbolTorus_top {μ : ℝ} (hμ : 0 < μ) :
    MemLp (secondSymbolTorus μ) ∞ (volume : Measure TwoTorus) :=
  memLp_top_of_bound (measurable_secondSymbolTorus μ hμ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_secondSymbolTorus_le hμ))

/-- The symbol as an `L∞` vector. -/
def secondSymbolLp (μ : ℝ) (hμ : 0 < μ) : Lp ℂ ∞ (volume : Measure TwoTorus) :=
  (memLp_secondSymbolTorus_top hμ).toLp (secondSymbolTorus μ)

lemma norm_secondSymbolLp_le {μ : ℝ} (hμ : 0 < μ) :
    ‖secondSymbolLp μ hμ‖ ≤ 1 := by
  have hbound : ∀ᵐ z ∂(volume : Measure TwoTorus), ‖secondSymbolLp μ hμ z‖ ≤ 1 := by
    filter_upwards [(memLp_secondSymbolTorus_top hμ).coeFn_toLp] with z hz
    calc ‖secondSymbolLp μ hμ z‖ = ‖secondSymbolTorus μ z‖ := congrArg norm hz
      _ ≤ 1 := norm_secondSymbolTorus_le hμ z
  simpa using Lp.norm_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 1) hbound

/-- Multiplication by the literal second-family symbol on torus `L²`. -/
def secondTorusMultiplication (μ : ℝ) (hμ : 0 < μ) : TwoL2 →L[ℂ] TwoL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (secondSymbolLp μ hμ)

lemma coeFn_secondTorusMultiplication {μ : ℝ} (hμ : 0 < μ) (f : TwoL2) :
    ⇑(secondTorusMultiplication μ hμ f) =ᵐ[volume]
      fun z => secondSymbolTorus μ z * f z := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
      (r := (2 : ℝ≥0∞)) (secondSymbolLp μ hμ) f,
    (memLp_secondSymbolTorus_top hμ).coeFn_toLp] with z h hz
  calc secondTorusMultiplication μ hμ f z = secondSymbolLp μ hμ z * f z := by
        simpa [secondTorusMultiplication, ContinuousLinearMap.holderL_apply_apply] using h
    _ = secondSymbolTorus μ z * f z := congrArg (fun w => w * f z) hz

lemma norm_secondTorusMultiplication_apply_le {μ : ℝ} (hμ : 0 < μ) (f : TwoL2) :
    ‖secondTorusMultiplication μ hμ f‖ ≤ ‖f‖ := by
  rw [secondTorusMultiplication, ContinuousLinearMap.holderL_apply_apply]
  calc
    ‖ContinuousLinearMap.holder 2 (ContinuousLinearMap.mul ℂ ℂ)
        (secondSymbolLp μ hμ) f‖ ≤
        ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖secondSymbolLp μ hμ‖ * ‖f‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * ‖secondSymbolLp μ hμ‖ * ‖f‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le _ _
    _ = ‖secondSymbolLp μ hμ‖ * ‖f‖ := by ring
    _ ≤ 1 * ‖f‖ :=
      mul_le_mul_of_nonneg_right (norm_secondSymbolLp_le hμ) (norm_nonneg _)
    _ = ‖f‖ := one_mul _

/-- The Fourier unitary, with inverse suppressed in the formulas below. -/
local notation "ℱ" => (HilbertBasis.repr unitTwoFourierBasis)

/-- The genuine literal second-family Fourier multiplier on all of
`ℓ²(ℤ²)`. -/
def secondFamilyMultiplierOperator (μ : ℝ) (hμ : 0 < μ) :
    lp (fun _ : TwoIndex => ℂ) 2 →L[ℂ] lp (fun _ : TwoIndex => ℂ) 2 :=
  (ℱ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((secondTorusMultiplication μ hμ).comp
      (ℱ).symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma secondFamilyMultiplierOperator_apply {μ : ℝ} (hμ : 0 < μ)
    (a : lp (fun _ : TwoIndex => ℂ) 2) :
    secondFamilyMultiplierOperator μ hμ a =
      (ℱ) (secondTorusMultiplication μ hμ ((ℱ).symm a)) := rfl

/-- **Mass-uniform `L²` boundedness of the literal `√μA₁/(μ+Λ)` multiplier**:
the operator norm is at most `1`, uniformly in `μ > 0`. -/
theorem norm_secondFamilyMultiplierOperator_le {μ : ℝ} (hμ : 0 < μ) :
    ‖secondFamilyMultiplierOperator μ hμ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  rw [secondFamilyMultiplierOperator_apply, (ℱ).norm_map]
  calc ‖secondTorusMultiplication μ hμ ((ℱ).symm a)‖ ≤ ‖(ℱ).symm a‖ :=
        norm_secondTorusMultiplication_apply_le hμ _
    _ = ‖a‖ := (ℱ).symm.norm_map a
    _ = 1 * ‖a‖ := by ring

/-- Every matrix coefficient of the literal `ℓ²` multiplier is the Fourier
coefficient of the literal symbol, with displacement `n - m`. -/
theorem secondFamilyMultiplierOperator_single {μ : ℝ} (hμ : 0 < μ)
    (n m : TwoIndex) :
    secondFamilyMultiplierOperator μ hμ (lp.single 2 m (1 : ℂ)) n =
      periodicSecondSymbol1Kernel μ (n - m) := by
  rw [secondFamilyMultiplierOperator_apply]
  change unitTwoFourierBasis.repr (secondTorusMultiplication μ hμ
    (unitTwoFourierBasis.repr.symm (lp.single 2 m (1 : ℂ)))) n = _
  rw [unitTwoFourierBasis.repr_symm_single, unitTwoFourierBasis_apply,
    unitTwoFourierBasis_repr_apply]
  unfold UnitAddTorus.mFourierCoeff periodicSecondSymbol1Kernel
  apply integral_congr_ae
  filter_upwards [coeFn_secondTorusMultiplication hμ (UnitAddTorus.mFourierLp 2 m),
    UnitAddTorus.coeFn_mFourierLp 2 m] with z hmul hm
  unfold secondSymbolTorus at hmul
  rw [hmul, hm]
  simp only [smul_eq_mul]
  rw [show -(n - m) = -n + m by abel, UnitAddTorus.mFourier_add]
  ring

#print axioms norm_secondSymbolLp_le
#print axioms norm_secondTorusMultiplication_apply_le
#print axioms norm_secondFamilyMultiplierOperator_le
#print axioms secondFamilyMultiplierOperator_single

end

end MassiveMultiplier
end SquareIce
