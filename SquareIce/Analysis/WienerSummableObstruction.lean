import SquareIce.Analysis.SingularSheetRawNormObstruction
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Algebra.Group.Quotient

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Wiener summable kernels cannot approximate the singular reciprocal multiplier

An absolutely summable one-dimensional kernel has a continuous Fourier symbol.
This file constructs its genuine Fourier-conjugated convolution operator on
`ℓ²(ℤ)` and proves a sharp lower bound for its distance from the native
reciprocal operator. The bound comes from the two sides of the sawtooth jump,
not from `L²` approximation of the symbol.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.WienerSummableObstruction

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation

noncomputable section

set_option maxHeartbeats 800000

private abbrev circleMeasure : Measure (AddCircle (1 : ℝ)) :=
  @haarAddCircle 1 (Fact.mk (by norm_num))

/-- The absolutely convergent Fourier series of a summable integer kernel. -/
def wienerSymbol (K : ℤ → ℂ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑' n : ℤ, K n * fourier n x

private lemma wienerSymbol_bound {K : ℤ → ℂ} (hK : Summable K) (x : AddCircle (1 : ℝ)) :
    ‖wienerSymbol K x‖ ≤ ∑' n : ℤ, ‖K n‖ := by
  calc
    ‖wienerSymbol K x‖ ≤ ∑' n : ℤ, ‖K n * fourier n x‖ :=
      norm_tsum_le_tsum_norm (by
        apply hK.norm.congr
        intro n
        rw [norm_mul, show ‖fourier n x‖ = 1 from Circle.norm_coe _, mul_one])
    _ = ∑' n : ℤ, ‖K n‖ := by
      apply tsum_congr
      intro n
      rw [norm_mul, show ‖fourier n x‖ = 1 from Circle.norm_coe _, mul_one]

/-- Absolute summability gives continuity of the literal Fourier series. -/
theorem continuous_wienerSymbol {K : ℤ → ℂ} (hK : Summable K) :
    Continuous (wienerSymbol K) := by
  apply continuous_tsum (u := fun n => ‖K n‖)
  · intro n
    exact (map_continuous (fourier n)).const_mul (K n)
  · exact hK.norm
  · intro n x
    rw [norm_mul, show ‖fourier n x‖ = 1 from Circle.norm_coe _, mul_one]

private lemma memLp_wienerSymbol {K : ℤ → ℂ} (hK : Summable K) :
    MemLp (wienerSymbol K) ∞ circleMeasure := by
  apply memLp_top_of_bound (continuous_wienerSymbol hK).aestronglyMeasurable
  exact ae_of_all _ (wienerSymbol_bound hK)

/-- The summable symbol as an `L∞` vector on the unit additive circle. -/
def wienerSymbolLp (K : ℤ → ℂ) (hK : Summable K) :
    Lp ℂ ∞ circleMeasure :=
  (memLp_wienerSymbol hK).toLp (wienerSymbol K)

private def circleMultiplication (g : Lp ℂ ∞ circleMeasure) :
    Lp ℂ 2 circleMeasure →L[ℂ] Lp ℂ 2 circleMeasure :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL circleMeasure ∞ 2 2 g

private lemma coeFn_circleMultiplication (g : Lp ℂ ∞ circleMeasure)
    (f : Lp ℂ 2 circleMeasure) :
    ⇑(circleMultiplication g f) =ᵐ[circleMeasure] fun x => g x * f x := by
  simpa [circleMultiplication, ContinuousLinearMap.holderL_apply_apply] using
    (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := (2 : ℝ≥0∞)) g f

/-- An open-neighbourhood threshold test for multiplication on circle `L²`.
Only continuity at the sampled point is needed; global measurability or global
continuity of the symbol is deliberately not assumed. -/
private lemma le_norm_circleMultiplication_of_lt
    {h : AddCircle (1 : ℝ) → ℂ} (hh : MemLp h ∞ circleMeasure)
    {x : AddCircle (1 : ℝ)} (hx : ContinuousAt h x)
    {c : ℝ} (hc : c < ‖h x‖) : c ≤ ‖circleMultiplication (hh.toLp h)‖ := by
  by_cases hc0 : 0 ≤ c
  · have hev : ∀ᶠ y in 𝓝 x, c < ‖h y‖ := hx.norm.eventually (Ioi_mem_nhds hc)
    rcases mem_nhds_iff.mp hev with ⟨U, hUsub, hUopen, hxU⟩
    have hUmeas : MeasurableSet U := hUopen.measurableSet
    have hUpos : 0 < circleMeasure U := hUopen.measure_pos circleMeasure ⟨x, hxU⟩
    have hUne : circleMeasure U ≠ 0 := hUpos.ne'
    let f : Lp ℂ 2 circleMeasure := indicatorConstLp 2 hUmeas (measure_ne_top _ _) (1 : ℂ)
    have hreal : 0 < circleMeasure.real U := ENNReal.toReal_pos hUne (measure_ne_top _ _)
    have hfpos : 0 < ‖f‖ := by
      rw [show ‖f‖ = ‖(1 : ℂ)‖ * circleMeasure.real U ^ (1 / (2 : ℝ≥0∞).toReal) from
        norm_indicatorConstLp' (by norm_num) hUne]
      simpa using Real.rpow_pos_of_pos hreal (1 / (2 : ℝ≥0∞).toReal)
    have hpoint : ∀ᵐ y ∂circleMeasure,
        ‖((c : ℂ) • f) y‖ ≤ ‖circleMultiplication (hh.toLp h) f y‖ := by
      filter_upwards [coeFn_circleMultiplication (hh.toLp h) f,
        hh.coeFn_toLp, indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (s := U)
          (c := (1 : ℂ)) (hs := hUmeas) (hμs := measure_ne_top _ _), Lp.coeFn_smul (c : ℂ) f]
        with y hmlt hhy hfy hsy
      dsimp [f] at hsy hmlt hfy ⊢
      rw [hsy, hmlt, hhy, hfy]
      by_cases hyU : y ∈ U
      · rw [Set.indicator_of_mem hyU]
        simp only [mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hc0]
        exact (hUsub hyU).le
      · simp [Set.indicator_of_notMem hyU]
    have hnorm : c * ‖f‖ ≤ ‖circleMultiplication (hh.toLp h)‖ * ‖f‖ := by
      calc
        c * ‖f‖ = ‖(c : ℂ) • f‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
        _ ≤ ‖circleMultiplication (hh.toLp h) f‖ := Lp.norm_le_norm_of_ae_le hpoint
        _ ≤ ‖circleMultiplication (hh.toLp h)‖ * ‖f‖ := (circleMultiplication (hh.toLp h)).le_opNorm f
    exact le_of_mul_le_mul_right hnorm hfpos
  · exact (le_of_not_ge hc0).trans (norm_nonneg _)

/-- Pointwise control of a symbol by its multiplication-operator norm,
at every point where the literal representative is continuous. -/
private lemma norm_apply_le_norm_circleMultiplication
    {h : AddCircle (1 : ℝ) → ℂ} (hh : MemLp h ∞ circleMeasure)
    {x : AddCircle (1 : ℝ)} (hx : ContinuousAt h x) :
    ‖h x‖ ≤ ‖circleMultiplication (hh.toLp h)‖ := by
  exact le_of_forall_lt_imp_le_of_dense
    (fun c hc => le_norm_circleMultiplication_of_lt hh hx hc)

private lemma continuousAt_singularMultiplierCircle_coe {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt singularMultiplierCircle (r : AddCircle (1 : ℝ)) := by
  have hr0 : (r : AddCircle (1 : ℝ)) ≠ 0 := by
    intro hzero
    exact hr.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico
      (show r ∈ Set.Ico (0 : ℝ) 1 from ⟨hr.1.le, hr.2⟩)).mp hzero)
  have he := AddCircle.continuousAt_equivIoc (1 : ℝ) 0 hr0
  change ContinuousAt (fun y : AddCircle (1 : ℝ) =>
    sawtoothBase ((AddCircle.equivIoc 1 0 y : ℝ))) (r : AddCircle (1 : ℝ))
  exact continuous_sawtoothBase.continuousAt.comp (continuousAt_subtype_val.comp he)

/-- The symbol whose multiplication operator is the Wiener-minus-singular defect. -/
def wienerDefectSymbol (K : ℤ → ℂ) : AddCircle (1 : ℝ) → ℂ :=
  wienerSymbol K - singularMultiplierCircle

private lemma memLp_wienerDefectSymbol {K : ℤ → ℂ} (hK : Summable K) :
    MemLp (wienerDefectSymbol K) ∞ circleMeasure := by
  exact (memLp_wienerSymbol hK).sub memLp_singularMultiplierCircle_top

/-- The Wiener-minus-singular symbol as an `L∞` vector. -/
def wienerDefectSymbolLp (K : ℤ → ℂ) (hK : Summable K) :
    Lp ℂ ∞ circleMeasure :=
  (memLp_wienerDefectSymbol hK).toLp (wienerDefectSymbol K)

private lemma norm_wienerDefectSymbol_coe_le {K : ℤ → ℂ} (hK : Summable K)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ‖wienerSymbol K (r : AddCircle (1 : ℝ)) - sawtoothBase r‖ ≤
      ‖circleMultiplication (wienerDefectSymbolLp K hK)‖ := by
  have hcont : ContinuousAt (wienerDefectSymbol K) (r : AddCircle (1 : ℝ)) :=
    (continuous_wienerSymbol hK).continuousAt.sub (continuousAt_singularMultiplierCircle_coe hr)
  have hbound := norm_apply_le_norm_circleMultiplication (memLp_wienerDefectSymbol hK) hcont
  change ‖wienerDefectSymbol K (r : AddCircle (1 : ℝ))‖ ≤ _ at hbound
  simpa only [wienerDefectSymbolLp, wienerDefectSymbol, Pi.sub_apply, singularMultiplierCircle,
    AddCircle.liftIoc_zero_coe_apply (show r ∈ Set.Ioc (0 : ℝ) 1 from ⟨hr.1, hr.2.le⟩)] using hbound

/-- Conjugation by the native Fourier Hilbert-basis unitary. -/
private def fourierConjugate
    (T : Lp ℂ 2 circleMeasure →L[ℂ] Lp ℂ 2 circleMeasure) :
    lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2 :=
  (HilbertBasis.repr unitFourierBasis).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp (HilbertBasis.repr unitFourierBasis).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The genuine Fourier-conjugated convolution operator of a summable kernel. -/
def wienerConvolutionOperator (K : ℤ → ℂ) (hK : Summable K) :
    lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2 :=
  fourierConjugate (circleMultiplication (wienerSymbolLp K hK))

private lemma fourierConjugate_apply
    (T : Lp ℂ 2 circleMeasure →L[ℂ] Lp ℂ 2 circleMeasure)
    (a : lp (fun _ : ℤ => ℂ) 2) :
    fourierConjugate T a = (HilbertBasis.repr unitFourierBasis)
      (T ((HilbertBasis.repr unitFourierBasis).symm a)) := rfl

private lemma norm_fourierConjugate (T : Lp ℂ 2 circleMeasure →L[ℂ] Lp ℂ 2 circleMeasure) :
    ‖fourierConjugate T‖ = ‖T‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro a
    rw [fourierConjugate_apply, (HilbertBasis.repr unitFourierBasis).norm_map]
    calc
      ‖T ((HilbertBasis.repr unitFourierBasis).symm a)‖ ≤
          ‖T‖ * ‖(HilbertBasis.repr unitFourierBasis).symm a‖ := T.le_opNorm _
      _ = ‖T‖ * ‖a‖ := by rw [(HilbertBasis.repr unitFourierBasis).symm.norm_map]
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    let a := (HilbertBasis.repr unitFourierBasis) f
    have ha : (HilbertBasis.repr unitFourierBasis).symm a = f :=
      (HilbertBasis.repr unitFourierBasis).symm_apply_apply f
    calc
      ‖T f‖ = ‖fourierConjugate T a‖ := by
        rw [fourierConjugate_apply, ha, (HilbertBasis.repr unitFourierBasis).norm_map]
      _ ≤ ‖fourierConjugate T‖ * ‖a‖ := (fourierConjugate T).le_opNorm a
      _ = ‖fourierConjugate T‖ * ‖f‖ := by
        rw [show ‖a‖ = ‖f‖ from (HilbertBasis.repr unitFourierBasis).norm_map f]

/-- The distance from any absolutely summable convolution to the native
reciprocal multiplier is at least `π`, exactly half its sawtooth jump. -/
theorem pi_le_norm_fourierConjugate_wienerDefect {K : ℤ → ℂ} (hK : Summable K) :
    Real.pi ≤ ‖fourierConjugate (circleMultiplication (wienerDefectSymbolLp K hK))‖ := by
  rw [norm_fourierConjugate]
  let C := ‖circleMultiplication (wienerDefectSymbolLp K hK)‖
  let x : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let y : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hxlim : Tendsto x atTop (𝓝 0) := by
    convert (tendsto_add_atTop_iff_nat 1).2
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1 ;
      norm_num [x, Nat.cast_add, Nat.cast_one, add_assoc]
  have hylim : Tendsto y atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hxlim
    simpa [y, x] using h
  have hxmem (n : ℕ) : x n ∈ Set.Ioo (0 : ℝ) 1 := by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    constructor
    · simp [x, hn]
    · rw [show x n = 1 / ((n : ℝ) + 2) from rfl, div_lt_one hn]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  have hymem (n : ℕ) : y n ∈ Set.Ioo (0 : ℝ) 1 := by
    have hx := hxmem n
    simp only [y]
    constructor <;> linarith [hx.1, hx.2]
  have hcoe_x : Tendsto (fun n => (x n : AddCircle (1 : ℝ))) atTop (𝓝 0) := by
    have h := (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp hxlim
    rw [show (0 : AddCircle (1 : ℝ)) = (0 : ℝ) from (AddCircle.coe_zero 1).symm]
    change Tendsto (fun n => (x n : AddCircle (1 : ℝ))) atTop
      (𝓝 ((0 : ℝ) : AddCircle (1 : ℝ)))
    exact h
  have hcoe_y : Tendsto (fun n => (y n : AddCircle (1 : ℝ))) atTop (𝓝 0) := by
    have h := (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp hylim
    rw [show (0 : AddCircle (1 : ℝ)) = (1 : ℝ) from (AddCircle.coe_period 1).symm]
    change Tendsto (fun n => (y n : AddCircle (1 : ℝ))) atTop
      (𝓝 ((1 : ℝ) : AddCircle (1 : ℝ)))
    exact h
  have hright : Tendsto (fun n =>
      ‖wienerSymbol K (x n : AddCircle (1 : ℝ)) - sawtoothBase (x n)‖) atTop
      (𝓝 ‖wienerSymbol K 0 - sawtoothBase 0‖) := by
    exact (((continuous_wienerSymbol hK).continuousAt.tendsto.comp hcoe_x).sub
      (continuous_sawtoothBase.continuousAt.tendsto.comp hxlim)).norm
  have hleft : Tendsto (fun n =>
      ‖wienerSymbol K (y n : AddCircle (1 : ℝ)) - sawtoothBase (y n)‖) atTop
      (𝓝 ‖wienerSymbol K 0 - sawtoothBase 1‖) := by
    exact (((continuous_wienerSymbol hK).continuousAt.tendsto.comp hcoe_y).sub
      (continuous_sawtoothBase.continuousAt.tendsto.comp hylim)).norm
  have hright_le : ‖wienerSymbol K 0 - sawtoothBase 0‖ ≤ C := by
    apply le_of_tendsto hright
    exact Eventually.of_forall (fun n => norm_wienerDefectSymbol_coe_le hK (hxmem n))
  have hleft_le : ‖wienerSymbol K 0 - sawtoothBase 1‖ ≤ C := by
    apply le_of_tendsto hleft
    exact Eventually.of_forall (fun n => norm_wienerDefectSymbol_coe_le hK (hymem n))
  have htriangle : ‖sawtoothBase 0 - sawtoothBase 1‖ ≤ 2 * C := by
    calc
      ‖sawtoothBase 0 - sawtoothBase 1‖ =
          ‖(wienerSymbol K 0 - sawtoothBase 1) - (wienerSymbol K 0 - sawtoothBase 0)‖ := by
            congr 1
            abel
      _ ≤ ‖wienerSymbol K 0 - sawtoothBase 1‖ + ‖wienerSymbol K 0 - sawtoothBase 0‖ := norm_sub_le _ _
      _ ≤ 2 * C := by dsimp [C] at hleft_le hright_le ⊢; linarith
  have hjump : ‖sawtoothBase 0 - sawtoothBase 1‖ = 2 * Real.pi := by
    calc
      ‖sawtoothBase 0 - sawtoothBase 1‖ = ‖((2 * Real.pi : ℝ) : ℂ) * Complex.I‖ := by
        congr 1
        simp [sawtoothBase]
        ring
      _ = 2 * Real.pi := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [hjump] at htriangle
  dsimp [C] at htriangle ⊢
  linarith [Real.pi_pos]

private lemma wienerDefectSymbolLp_eq_sub (K : ℤ → ℂ) (hK : Summable K) :
    wienerDefectSymbolLp K hK = wienerSymbolLp K hK - singularMultiplierLp := by
  simpa only [wienerDefectSymbolLp, wienerDefectSymbol, wienerSymbolLp,
    singularMultiplierLp] using
      (memLp_wienerSymbol hK).toLp_sub memLp_singularMultiplierCircle_top

private lemma circleMultiplication_sub (g h : Lp ℂ ∞ circleMeasure) :
    circleMultiplication (g - h) = circleMultiplication g - circleMultiplication h := by
  exact map_sub ((ContinuousLinearMap.mul ℂ ℂ).holderL circleMeasure ∞ 2 2) g h

private lemma fourierConjugate_sub
    (T S : Lp ℂ 2 circleMeasure →L[ℂ] Lp ℂ 2 circleMeasure) :
    fourierConjugate (T - S) = fourierConjugate T - fourierConjugate S := by
  ext a
  simp only [fourierConjugate_apply, sub_apply, map_sub]

/-- The Fourier-side defect is literally the subtraction of the summable
convolution and the existing reciprocal operator. -/
theorem wienerConvolutionOperator_sub_reciprocalOperator
    (K : ℤ → ℂ) (hK : Summable K) :
    wienerConvolutionOperator K hK - reciprocalOperator =
      fourierConjugate (circleMultiplication (wienerDefectSymbolLp K hK)) := by
  change wienerConvolutionOperator K hK -
    fourierConjugate (circleMultiplication singularMultiplierLp) = _
  rw [wienerConvolutionOperator, ← fourierConjugate_sub,
    ← circleMultiplication_sub, wienerDefectSymbolLp_eq_sub]

/-- Every absolutely summable convolution operator remains at least `π` away
from the singular reciprocal operator in the genuine `ℓ²` operator norm. -/
theorem pi_le_norm_wienerConvolutionOperator_sub_reciprocalOperator
    {K : ℤ → ℂ} (hK : Summable K) :
    Real.pi ≤ ‖wienerConvolutionOperator K hK - reciprocalOperator‖ := by
  rw [wienerConvolutionOperator_sub_reciprocalOperator]
  exact pi_le_norm_fourierConjugate_wienerDefect hK

private lemma wienerSymbolLp_zero (hK : Summable (0 : ℤ → ℂ)) :
    wienerSymbolLp 0 hK = 0 := by
  apply Lp.ext
  filter_upwards [(memLp_wienerSymbol hK).coeFn_toLp,
    Lp.coeFn_zero ℂ ∞ circleMeasure] with x hx hzero
  rw [hzero]
  simpa only [wienerSymbolLp, wienerSymbol, Pi.zero_apply, zero_mul,
    tsum_zero] using hx

private lemma wienerConvolutionOperator_zero (hK : Summable (0 : ℤ → ℂ)) :
    wienerConvolutionOperator 0 hK = 0 := by
  rw [wienerConvolutionOperator, wienerSymbolLp_zero]
  have hc : circleMultiplication (0 : Lp ℂ ∞ circleMeasure) = 0 :=
    map_zero ((ContinuousLinearMap.mul ℂ ℂ).holderL circleMeasure ∞ 2 2)
  rw [hc]
  ext a
  simp [fourierConjugate_apply]

/-- The exact lower half of the sharp reciprocal norm computation, obtained by
using zero as a summable approximant. -/
theorem pi_le_norm_reciprocalOperator : Real.pi ≤ ‖reciprocalOperator‖ := by
  have h := pi_le_norm_wienerConvolutionOperator_sub_reciprocalOperator
    (K := (0 : ℤ → ℂ)) summable_zero
  rw [wienerConvolutionOperator_zero] at h
  simpa using h

/-- The native singular reciprocal Fourier multiplier has operator norm exactly
`π`; the upper bound is the existing sawtooth-amplitude bound. -/
theorem norm_reciprocalOperator : ‖reciprocalOperator‖ = Real.pi := by
  exact le_antisymm norm_reciprocalOperator_le pi_le_norm_reciprocalOperator

/-- No sequence of absolutely summable kernels can converge in operator norm to
the singular reciprocal multiplier. -/
theorem not_tendsto_wienerConvolutionOperator
    (K : ℕ → ℤ → ℂ) (hK : ∀ n, Summable (K n)) :
    ¬ Tendsto (fun n => wienerConvolutionOperator (K n) (hK n)) atTop
      (𝓝 reciprocalOperator) := by
  intro ht
  have hdiff : Tendsto (fun n =>
      wienerConvolutionOperator (K n) (hK n) - reciprocalOperator) atTop (𝓝 0) := by
    simpa using ht.sub_const reciprocalOperator
  have hnorm : Tendsto (fun n =>
      ‖wienerConvolutionOperator (K n) (hK n) - reciprocalOperator‖) atTop (𝓝 0) := by
    simpa using hdiff.norm
  have hle : Real.pi ≤ 0 := by
    apply ge_of_tendsto hnorm
    exact Eventually.of_forall
      (fun n => pi_le_norm_wienerConvolutionOperator_sub_reciprocalOperator (hK n))
  linarith [Real.pi_pos]

/-- The absolutely convergent symbol has its defining kernel as Fourier
coefficients; termwise integration is justified by summable absolute mass. -/
theorem fourierCoeff_wienerSymbol {K : ℤ → ℂ} (hK : Summable K) (n : ℤ) :
    fourierCoeff (wienerSymbol K) n = K n := by
  let F : ℤ → AddCircle (1 : ℝ) → ℂ := fun k x =>
    fourier (-n) x * (K k * fourier k x)
  have hFint (k : ℤ) : Integrable (F k) circleMeasure := by
    have hc : Continuous (F k) := by
      exact (map_continuous (fourier (-n))).mul
        ((map_continuous (fourier k)).const_mul (K k))
    rw [← integrableOn_univ]
    exact hc.locallyIntegrable.integrableOn_isCompact isCompact_univ
  have hnorm (k : ℤ) : (∫ x, ‖F k x‖ ∂circleMeasure) = ‖K k‖ := by
    have heq (x : AddCircle (1 : ℝ)) : ‖F k x‖ = ‖K k‖ := by
      simp [F, Circle.norm_coe]
    simp_rw [heq]
    simp
  have hsum : Summable (fun k => ∫ x, ‖F k x‖ ∂circleMeasure) := by
    apply hK.norm.congr
    intro k
    exact (hnorm k).symm
  have hswap := integral_tsum_of_summable_integral_norm hFint hsum
  have hexpand : fourierCoeff (wienerSymbol K) n = ∫ x, ∑' k, F k x ∂circleMeasure := by
    unfold fourierCoeff wienerSymbol
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [smul_eq_mul, F]
    rw [tsum_mul_left]
  rw [hexpand, ← hswap]
  have hFval (k : ℤ) : (∫ x, F k x ∂circleMeasure) =
      K k * (Pi.single n (1 : ℂ) : ℤ → ℂ) k := by
    calc
      (∫ x, F k x ∂circleMeasure) =
          ∫ x, K k * (fourier (-n) x * fourier k x) ∂circleMeasure := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [F]
        ring
      _ = K k * fourierCoeff (fourier k) n := by
        rw [integral_const_mul]
        rfl
      _ = K k * (Pi.single n (1 : ℂ) : ℤ → ℂ) k := by
        rw [fourierCoeff_fourier]
        by_cases hk : k = n
        · subst k
          simp
        · simp [hk, Ne.symm hk]
  calc
    (∑' k, ∫ x, F k x ∂circleMeasure) = ∑' k, K k * (Pi.single n (1 : ℂ) : ℤ → ℂ) k :=
      tsum_congr hFval
    _ = K n := by
      rw [show (fun k => K k * (Pi.single n (1 : ℂ) : ℤ → ℂ) k) = Pi.single n (K n) from by
        funext k
        by_cases hk : k = n
        · subst k
          simp
        · simp [hk]]
      exact tsum_pi_single n (K n)

/-- In the standard `ℓ²` basis, the summable operator has exactly the kernel
`K (n - m)` as its matrix entries. -/
theorem wienerConvolutionOperator_single (K : ℤ → ℂ) (hK : Summable K) (n m : ℤ) :
    wienerConvolutionOperator K hK (lp.single 2 m (1 : ℂ)) n = K (n - m) := by
  rw [wienerConvolutionOperator, fourierConjugate_apply]
  change unitFourierBasis.repr (circleMultiplication (wienerSymbolLp K hK)
    (unitFourierBasis.repr.symm (lp.single 2 m (1 : ℂ)))) n = _
  rw [unitFourierBasis.repr_symm_single, unitFourierBasis_apply,
    unitFourierBasis_repr_apply]
  have hfun : ⇑(circleMultiplication (wienerSymbolLp K hK) (fourierLp 2 m)) =ᵐ[circleMeasure]
      fun x => wienerSymbol K x * fourier m x := by
    filter_upwards [coeFn_circleMultiplication (wienerSymbolLp K hK) (fourierLp 2 m),
      (memLp_wienerSymbol hK).coeFn_toLp, coeFn_fourierLp 2 m] with x hmul hKx hfour
    change (wienerSymbolLp K hK : AddCircle (1 : ℝ) → ℂ) x = wienerSymbol K x at hKx
    rw [hmul, hKx, hfour]
  calc
    fourierCoeff (⇑(circleMultiplication (wienerSymbolLp K hK) (fourierLp 2 m))) n =
        fourierCoeff (fun x => wienerSymbol K x * fourier m x) n :=
      congrFun (fourierCoeff_congr_ae hfun) n
    _ = fourierCoeff (wienerSymbol K) (n - m) := by
      unfold fourierCoeff
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [smul_eq_mul]
      rw [show -(n - m) = -n + m by omega, fourier_add]
      ring
    _ = K (n - m) := fourierCoeff_wienerSymbol hK (n - m)

/-- On every finitely supported input, the Fourier-defined operator is the
literal finite convolution with its summable kernel. -/
theorem wienerConvolutionOperator_finiteSupportVector
    (K : ℤ → ℂ) (hK : Summable K) (s : Finset ℤ) (a : ℤ → ℂ) (n : ℤ) :
    wienerConvolutionOperator K hK (finiteSupportVector s a) n =
      ∑ m ∈ s, K (n - m) * a m := by
  classical
  change lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n
    (wienerConvolutionOperator K hK (finiteSupportVector s a)) = _
  unfold finiteSupportVector
  simp [map_sum, lp.evalCLM, wienerConvolutionOperator_single K hK, mul_comm]

end

end DiscreteMikhlin.WienerSummableObstruction
