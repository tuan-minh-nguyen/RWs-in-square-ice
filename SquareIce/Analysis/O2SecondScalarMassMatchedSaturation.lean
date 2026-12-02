import SquareIce.Analysis.SecondFamilyMassZeroScalarStrong
import SquareIce.Analysis.SecondFamilyMultiplierL2Verified

set_option warningAsError true
set_option maxHeartbeats 800000

/-!
# Moving low-frequency saturation of the scaled scalar multiplier

The pointwise mass-zero limit of the literal symbol `sqrt μ * A₁/(μ+Λ)` is
zero. This module proves the complementary uniform statement: for every
`0 < μ ≤ 4`, the genuine torus Fourier multiplier has norm exactly one. The
witness moves with the mass and satisfies `Λ = μ`, so strong convergence to
zero on a fixed nonperiodic action cannot be upgraded to operator-norm
convergence on the raw lattice.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal
open Filter MeasureTheory Set Complex AddCircle

/-- The same normalized Haar measure used by the literal Fourier multiplier. -/
noncomputable local instance massMatchedUnitAddCircleMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance massMatchedUnitAddCircleHaar :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance massMatchedUnitAddCircleProbability :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace SquareIce.MassiveMultiplier.SecondScalarMassMatchedSaturation

open SquareIce MassiveMultiplier Transverse DiscreteMikhlin
open MassiveMultiplier.MassZeroSecondScalarStrong

noncomputable section

/-- In period-one coordinates, this frequency has angular second coordinate
`2*arcsin(sqrt μ/2)`. Thus `4*sin²(θ₂/2) = μ` whenever `0 < μ ≤ 4`. -/
def massMatchedFrequency (μ : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt μ / 2) / Real.pi

lemma sqrt_mass_div_two_pos {μ : ℝ} (hμ : 0 < μ) : 0 < Real.sqrt μ / 2 := by
  positivity

lemma sqrt_mass_div_two_le_one {μ : ℝ} (_hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    Real.sqrt μ / 2 ≤ 1 := by
  have hs := Real.sqrt_le_sqrt hμ4
  have hs4 : Real.sqrt (4 : ℝ) = 2 := by norm_num
  rw [hs4] at hs
  linarith

lemma massMatchedFrequency_pos {μ : ℝ} (hμ : 0 < μ) :
    0 < massMatchedFrequency μ := by
  unfold massMatchedFrequency
  exact div_pos (Real.arcsin_pos.2 (sqrt_mass_div_two_pos hμ)) Real.pi_pos

lemma massMatchedFrequency_le_one {μ : ℝ} (_hμ : 0 < μ) (_hμ4 : μ ≤ 4) :
    massMatchedFrequency μ ≤ 1 := by
  unfold massMatchedFrequency
  apply (div_le_one Real.pi_pos).2
  calc
    Real.arcsin (Real.sqrt μ / 2) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    _ ≤ Real.pi := by linarith [Real.pi_pos]

lemma sin_arcsin_sqrt_mass_div_two {μ : ℝ} (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    Real.sin (Real.arcsin (Real.sqrt μ / 2)) = Real.sqrt μ / 2 := by
  apply Real.sin_arcsin
  · linarith [sqrt_mass_div_two_pos hμ]
  · exact sqrt_mass_div_two_le_one hμ hμ4

lemma massiveLambda_massMatched {μ : ℝ} (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    massiveLambda (2 * Real.pi * 1)
      (2 * Real.pi * massMatchedFrequency μ) = μ := by
  have hangle : 2 * Real.pi * massMatchedFrequency μ =
      2 * Real.arcsin (Real.sqrt μ / 2) := by
    unfold massMatchedFrequency
    field_simp [Real.pi_ne_zero]
  rw [massiveLambda_eq_sin_sq, hangle]
  have hs := sin_arcsin_sqrt_mass_div_two hμ hμ4
  have hsquare := Real.sq_sqrt hμ.le
  rw [show (2 * Real.pi * 1) / 2 = Real.pi by ring,
    show (2 * Real.arcsin (Real.sqrt μ / 2)) / 2 =
      Real.arcsin (Real.sqrt μ / 2) by ring, hs]
  norm_num [Real.sin_pi]
  nlinarith

lemma norm_transverseA1_massMatched {μ : ℝ} (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    ‖Transverse.A1 (2 * Real.pi * 1)
      (2 * Real.pi * massMatchedFrequency μ)‖ = 2 * Real.sqrt μ := by
  have hangle : 2 * Real.pi * massMatchedFrequency μ =
      2 * Real.arcsin (Real.sqrt μ / 2) := by
    unfold massMatchedFrequency
    field_simp [Real.pi_ne_zero]
  have hsq : ‖Transverse.A1 (2 * Real.pi * 1)
      (2 * Real.pi * massMatchedFrequency μ)‖ ^ 2 = (2 * Real.sqrt μ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_A1_eq, hangle]
    have hs := sin_arcsin_sqrt_mass_div_two hμ hμ4
    have hsquare := Real.sq_sqrt hμ.le
    rw [show (2 * Real.pi * 1) / 2 = Real.pi by ring,
      show (2 * Real.arcsin (Real.sqrt μ / 2)) / 2 =
        Real.arcsin (Real.sqrt μ / 2) by ring, hs]
    norm_num [Real.cos_pi]
    nlinarith
  nlinarith [norm_nonneg (Transverse.A1 (2 * Real.pi * 1)
    (2 * Real.pi * massMatchedFrequency μ)), Real.sqrt_nonneg μ]

/-- The existing uniform symbol bound is sharp at the moving frequency
`Λ = μ`. -/
theorem norm_periodicSecondSymbol1_massMatched {μ : ℝ}
    (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    ‖periodicSecondSymbol1 μ 1 (massMatchedFrequency μ)‖ = 1 := by
  have hΛ := massiveLambda_massMatched hμ hμ4
  have hA := norm_transverseA1_massMatched hμ hμ4
  rw [periodicSecondSymbol1_eq_paper]
  have hden : ((μ + complexGradientSymbol (2 * Real.pi * 1)
      (2 * Real.pi * massMatchedFrequency μ) : ℝ) : ℂ) = ((2 * μ : ℝ) : ℂ) := by
    rw [← massiveLambda_eq_complexGradientSymbol, hΛ]
    norm_cast
    ring
  rw [hden, norm_div, norm_mul, hA, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg μ),
    abs_of_pos (by positivity : 0 < 2 * μ)]
  field_simp [ne_of_gt hμ, Real.sqrt_ne_zero'.2 hμ]
  nlinarith [Real.sq_sqrt hμ.le]

/-- The corresponding point of the two-torus. The first real representative
is one (the zero circle point); this keeps both representatives in `(0,1]`. -/
def massMatchedTorus (μ : ℝ) : TwoTorus :=
  ![((1 : ℝ) : UnitAddCircle), ((massMatchedFrequency μ : ℝ) : UnitAddCircle)]

lemma representative_massMatchedTorus_zero (μ : ℝ) :
    representative (massMatchedTorus μ) 0 = 1 := by
  unfold representative massMatchedTorus
  simp only [Matrix.cons_val_zero]
  rw [AddCircle.equivIoc_coe_eq (by norm_num : (1 : ℝ) ∈ Set.Ioc 0 (0 + 1))]

lemma representative_massMatchedTorus_one {μ : ℝ}
    (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    representative (massMatchedTorus μ) 1 = massMatchedFrequency μ := by
  have hy : massMatchedFrequency μ ∈ Set.Ioc (0 : ℝ) (0 + 1) := by
    exact ⟨massMatchedFrequency_pos hμ, by simpa using massMatchedFrequency_le_one hμ hμ4⟩
  unfold representative massMatchedTorus
  simp only [Matrix.cons_val_one]
  change (((AddCircle.equivIoc (1 : ℝ) 0
    ((massMatchedFrequency μ : ℝ) : UnitAddCircle)) : Set.Ioc (0 : ℝ) (0 + 1)) : ℝ) =
      massMatchedFrequency μ
  rw [AddCircle.equivIoc_coe_eq hy]

lemma continuous_secondSymbolTorus {μ : ℝ} (hμ : 0 < μ) :
    Continuous (secondSymbolTorus μ) := by
  let F := secondScalarContinuousSymbol1 μ hμ
  have heq : secondSymbolTorus μ = fun z => F z := by
    funext z
    rw [secondScalarContinuousSymbol1_apply]
    rfl
  rw [heq]
  exact F.continuous

theorem norm_secondSymbolTorus_massMatched {μ : ℝ}
    (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    ‖secondSymbolTorus μ (massMatchedTorus μ)‖ = 1 := by
  unfold secondSymbolTorus
  rw [representative_massMatchedTorus_zero,
    representative_massMatchedTorus_one hμ hμ4]
  exact norm_periodicSecondSymbol1_massMatched hμ hμ4

/-- Positive-measure neighbourhood test for multiplication by the literal
symbol. Only continuity at the sampled frequency is used. -/
private lemma le_norm_secondTorusMultiplication_of_lt {μ : ℝ} (hμ : 0 < μ)
    {z : TwoTorus} {c : ℝ} (hc : c < ‖secondSymbolTorus μ z‖) :
    c ≤ ‖secondTorusMultiplication μ hμ‖ := by
  by_cases hc0 : 0 ≤ c
  · have hev : ∀ᶠ y in 𝓝 z, c < ‖secondSymbolTorus μ y‖ :=
      (continuous_secondSymbolTorus hμ).continuousAt.norm.eventually (Ioi_mem_nhds hc)
    rcases mem_nhds_iff.mp hev with ⟨U, hUsub, hUopen, hzU⟩
    have hUmeas : MeasurableSet U := hUopen.measurableSet
    have hUpos : 0 < (volume : Measure TwoTorus) U :=
      hUopen.measure_pos volume ⟨z, hzU⟩
    have hUne : (volume : Measure TwoTorus) U ≠ 0 := hUpos.ne'
    let f : TwoL2 := indicatorConstLp 2 hUmeas (measure_ne_top _ _) (1 : ℂ)
    have hreal : 0 < (volume : Measure TwoTorus).real U :=
      ENNReal.toReal_pos hUne (measure_ne_top _ _)
    have hfpos : 0 < ‖f‖ := by
      rw [show ‖f‖ = ‖(1 : ℂ)‖ * (volume : Measure TwoTorus).real U ^
        (1 / (2 : ℝ≥0∞).toReal) from norm_indicatorConstLp' (by norm_num) hUne]
      simpa using Real.rpow_pos_of_pos hreal (1 / (2 : ℝ≥0∞).toReal)
    have hpoint : ∀ᵐ y ∂(volume : Measure TwoTorus),
        ‖((c : ℂ) • f) y‖ ≤ ‖secondTorusMultiplication μ hμ f y‖ := by
      filter_upwards [coeFn_secondTorusMultiplication hμ f,
        indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (s := U)
          (c := (1 : ℂ)) (hs := hUmeas) (hμs := measure_ne_top _ _), Lp.coeFn_smul (c : ℂ) f]
        with y hmlt hfy hsy
      dsimp [f] at hsy hfy ⊢
      rw [hsy, hmlt, hfy]
      by_cases hyU : y ∈ U
      · rw [Set.indicator_of_mem hyU]
        simp only [mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
        exact (hUsub hyU).le
      · simp [Set.indicator_of_notMem hyU]
    have hnorm : c * ‖f‖ ≤ ‖secondTorusMultiplication μ hμ‖ * ‖f‖ := by
      calc
        c * ‖f‖ = ‖(c : ℂ) • f‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
        _ ≤ ‖secondTorusMultiplication μ hμ f‖ := Lp.norm_le_norm_of_ae_le hpoint
        _ ≤ ‖secondTorusMultiplication μ hμ‖ * ‖f‖ :=
          (secondTorusMultiplication μ hμ).le_opNorm f
    exact le_of_mul_le_mul_right hnorm hfpos
  · exact (le_of_not_ge hc0).trans (norm_nonneg _)

lemma one_le_norm_secondTorusMultiplication {μ : ℝ}
    (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    1 ≤ ‖secondTorusMultiplication μ hμ‖ := by
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  apply le_norm_secondTorusMultiplication_of_lt hμ (z := massMatchedTorus μ)
  rw [norm_secondSymbolTorus_massMatched hμ hμ4]
  exact hc

/-- The torus multiplication operator has the same sharp norm as its symbol. -/
theorem norm_secondTorusMultiplication {μ : ℝ}
    (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    ‖secondTorusMultiplication μ hμ‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro f
    simpa using norm_secondTorusMultiplication_apply_le hμ f
  · exact one_le_norm_secondTorusMultiplication hμ hμ4

/-- Fourier conjugation preserves the lower norm bound. -/
lemma norm_secondTorusMultiplication_le_multiplierOperator {μ : ℝ} (hμ : 0 < μ) :
    ‖secondTorusMultiplication μ hμ‖ ≤ ‖secondFamilyMultiplierOperator μ hμ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  let a := HilbertBasis.repr unitTwoFourierBasis f
  have hnorm := (secondFamilyMultiplierOperator μ hμ).le_opNorm a
  rw [secondFamilyMultiplierOperator_apply] at hnorm
  change ‖unitTwoFourierBasis.repr (secondTorusMultiplication μ hμ
    (unitTwoFourierBasis.repr.symm a))‖ ≤ _ at hnorm
  simp only [a, LinearIsometryEquiv.symm_apply_apply,
    (HilbertBasis.repr unitTwoFourierBasis).norm_map] at hnorm
  exact hnorm

theorem one_le_norm_secondFamilyMultiplierOperator {μ : ℝ}
    (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    1 ≤ ‖secondFamilyMultiplierOperator μ hμ‖ :=
  (one_le_norm_secondTorusMultiplication hμ hμ4).trans
    (norm_secondTorusMultiplication_le_multiplierOperator hμ)

/-- **Sharp raw `ℓ²` norm.** For every `0 < μ ≤ 4`, the literal scaled
scalar multiplier has operator norm exactly one, not merely norm at most one. -/
theorem norm_secondFamilyMultiplierOperator {μ : ℝ}
    (hμ : 0 < μ) (hμ4 : μ ≤ 4) :
    ‖secondFamilyMultiplierOperator μ hμ‖ = 1 :=
  le_antisymm (norm_secondFamilyMultiplierOperator_le hμ)
    (one_le_norm_secondFamilyMultiplierOperator hμ hμ4)

/-- No positive-mass sequence tending to zero gives operator-norm convergence
of the literal scaled scalar multipliers to the zero operator. -/
theorem not_tendsto_secondFamilyMultiplierOperator_zero
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    ¬ Tendsto (fun n => secondFamilyMultiplierOperator (μ n) (hμpos n)) atTop (𝓝 0) := by
  intro ht
  have hnorm : Tendsto (fun n => ‖secondFamilyMultiplierOperator (μ n) (hμpos n)‖)
      atTop (𝓝 0) := by simpa using ht.norm
  have hsmall : ∀ᶠ n in atTop, μ n < 4 := hμ.eventually (Iio_mem_nhds (by norm_num))
  have hone : ∀ᶠ n in atTop,
      1 ≤ ‖secondFamilyMultiplierOperator (μ n) (hμpos n)‖ := by
    filter_upwards [hsmall] with n hn
    exact one_le_norm_secondFamilyMultiplierOperator (hμpos n) hn.le
  have : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm hone
  norm_num at this

end

end SquareIce.MassiveMultiplier.SecondScalarMassMatchedSaturation
