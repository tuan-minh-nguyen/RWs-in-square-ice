import SquareIce.Analysis.NonperiodicEvenLiftResponse
import SquareIce.TorusLimit.HeightVariance
import SquareIce.Probability.FullPlaneWalk
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Logarithmic consequences of the reversible geometric-time identity

This file contains the probabilistic and real-analytic part of Appendix B.
The geometric-time identity and its correction bounds are hypotheses of the
final transport theorem, so no height-variance or full-plane limit theorem is
inserted as a proved fact here.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

open SquareIce.InfiniteVolume SquareIce.FullPlaneWalk

namespace SquareIce.Analysis.ReversibleGeometricLog

noncomputable section

/-- The `1/18` second-moment tail window, after normalizing the second
moment to two and bounding the fourth moment by eighteen. -/
theorem one_div_eighteen_le_measureReal_one_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hYnonneg : ∀ ω, 0 ≤ Y ω)
    (hYint : Integrable Y μ) (hYsqint : Integrable (fun ω => Y ω ^ 2) μ)
    (hsecond : ∫ ω, Y ω ∂μ = 2)
    (hfourth : ∫ ω, Y ω ^ 2 ∂μ ≤ 18) :
    1 / 18 ≤ μ.real {ω | 1 ≤ Y ω} := by
  let E : Set Ω := {ω | 1 ≤ Y ω}
  have hE : MeasurableSet E := measurableSet_le measurable_const hY
  let Z : Ω → ℝ := E.indicator Y
  have hZint : Integrable Z μ := hYint.indicator hE
  have hZsqint : Integrable (fun ω => Z ω ^ 2) μ := by
    apply (hYsqint.indicator hE).congr
    filter_upwards [] with ω
    by_cases hω : ω ∈ E <;> simp [Z, hω]
  have hYle : ∀ ω, Y ω ≤ Z ω + 1 := by
    intro ω
    by_cases hω : ω ∈ E
    · simp [Z, hω]
    · have hlt : Y ω < 1 := by simpa [E] using hω
      simp [Z, hω, hlt.le]
  have htail_lower : 1 ≤ ∫ ω, Z ω ∂μ := by
    have hle := integral_mono hYint (hZint.add (integrable_const 1)) hYle
    simp only [Pi.add_apply] at hle
    rw [integral_add hZint (integrable_const 1), hsecond] at hle
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul] at hle
    linarith
  let χ : Ω → ℝ := E.indicator 1
  have hχnonneg : 0 ≤ᵐ[μ] χ := by
    filter_upwards [] with ω
    simp only [χ, Set.indicator_apply]
    split_ifs <;> norm_num
  have hZnonneg : 0 ≤ᵐ[μ] Z := by
    filter_upwards [] with ω
    simp only [Z, Set.indicator_apply]
    split_ifs
    · exact hYnonneg ω
    · exact le_rfl
  have hZmem : MemLp Z 2 μ :=
    (memLp_two_iff_integrable_sq hZint.aestronglyMeasurable).2 hZsqint
  have hχmem : MemLp χ 2 μ := by
    exact memLp_indicator_const 2 hE 1 (Or.inr (measure_ne_top μ E))
  have hproduct : (fun ω => Z ω * χ ω) = Z := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [Z, χ, hω]
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := 2) (q := 2) ⟨by norm_num, by norm_num, by norm_num⟩
    hZnonneg hχnonneg (by simpa using hZmem) (by simpa using hχmem)
  rw [hproduct] at hcs
  have hχsq : (fun ω => χ ω ^ (2 : ℝ)) = χ := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [χ, hω]
  have hZsq : (∫ ω, Z ω ^ (2 : ℝ) ∂μ) = ∫ ω, Z ω ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with ω
    exact Real.rpow_two (Z ω)
  rw [hZsq, hχsq, show (1 / (2 : ℝ)) = 1 / 2 by rfl,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    show (∫ ω, χ ω ∂μ) = μ.real E by exact integral_indicator_one hE] at hcs
  have hZsq_le : (∫ ω, Z ω ^ 2 ∂μ) ≤ 18 := by
    apply le_trans _ hfourth
    apply integral_mono hZsqint hYsqint
    intro ω
    by_cases hω : ω ∈ E
    · simp [Z, hω]
    · simp [Z, hω, sq_nonneg]
  have hZsq_nonneg : 0 ≤ ∫ ω, Z ω ^ 2 ∂μ :=
    integral_nonneg (fun ω => sq_nonneg (Z ω))
  have hprob_nonneg : 0 ≤ μ.real E := measureReal_nonneg
  have hcs' : 1 ≤ Real.sqrt (∫ ω, Z ω ^ 2 ∂μ) * Real.sqrt (μ.real E) :=
    htail_lower.trans hcs
  have hsquare := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 hcs'
  rw [mul_pow, Real.sq_sqrt hZsq_nonneg, Real.sq_sqrt hprob_nonneg] at hsquare
  have hmul : (∫ ω, Z ω ^ 2 ∂μ) * μ.real E ≤ 18 * μ.real E :=
    mul_le_mul_of_nonneg_right hZsq_le hprob_nonneg
  norm_num at hmul ⊢
  nlinarith

/-- Concavity of `x ↦ log (1 + x)` on the nonnegative half-line. -/
theorem concaveOn_log_one_add : ConcaveOn ℝ (Ici 0) (fun x => Real.log (1 + x)) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 1 + x ∈ Ioi (0 : ℝ) := by
    simp only [mem_Ioi]
    linarith [show 0 ≤ x from hx]
  have hy' : 1 + y ∈ Ioi (0 : ℝ) := by
    simp only [mem_Ioi]
    linarith [show 0 ≤ y from hy]
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at hlog ⊢
  have harg : a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) := by
    calc
      a * (1 + x) + b * (1 + y) = (a + b) + (a * x + b * y) := by ring
      _ = 1 + (a * x + b * y) := by rw [hab]
  rw [harg] at hlog
  exact hlog

/-- The first moment is bounded by the square root of the second moment. -/
theorem integral_le_sqrt_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hXnonneg : ∀ ω, 0 ≤ X ω)
    (hXint : Integrable X μ) (hXsqint : Integrable (fun ω => X ω ^ 2) μ) :
    (∫ ω, X ω ∂μ) ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ) := by
  have hsqrtint : Integrable ((fun x => Real.sqrt x) ∘ (fun ω => X ω ^ 2)) μ := by
    simpa only [Function.comp_def, Real.sqrt_sq (hXnonneg _)] using hXint
  have hj := Real.strictConcaveOn_sqrt.concaveOn.le_map_integral
    Real.continuous_sqrt.continuousOn isClosed_Ici
    (ae_of_all μ (fun ω => sq_nonneg (X ω))) hXsqint hsqrtint
  simpa only [Function.comp_def, Real.sqrt_sq (hXnonneg _)] using hj

/-- Integrability of `log (1 + X)` follows from that of a nonnegative `X`. -/
theorem integrable_log_one_add
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) (hXnonneg : ∀ ω, 0 ≤ X ω)
    (hXint : Integrable X μ) :
    Integrable (fun ω => Real.log (1 + X ω)) μ := by
  apply hXint.mono' (measurable_const.add hX).log.aestronglyMeasurable
  filter_upwards [] with ω
  change ‖Real.log (1 + X ω)‖ ≤ X ω
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [hXnonneg ω] : 1 ≤ 1 + X ω))]
  have hlog := Real.log_le_sub_one_of_pos (by linarith [hXnonneg ω] : 0 < 1 + X ω)
  linarith

/-- Jensen's logarithmic bound in the exact geometric second-moment scale. -/
theorem integral_log_one_add_le_log_one_add_sqrt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {lambda : ℝ}
    (hX : Measurable X) (hXnonneg : ∀ ω, 0 ≤ X ω)
    (hXint : Integrable X μ) (hXsqint : Integrable (fun ω => X ω ^ 2) μ)
    (hsecond : ∫ ω, X ω ^ 2 ∂μ = 2 / lambda) :
    (∫ ω, Real.log (1 + X ω) ∂μ) ≤
      Real.log (1 + Real.sqrt (2 / lambda)) := by
  have hlogint := integrable_log_one_add hX hXnonneg hXint
  have hcont : ContinuousOn (fun x => Real.log (1 + x)) (Ici 0) := by
    apply ContinuousOn.log (continuousOn_const.add continuousOn_id)
    intro x hx
    have hx0 : 0 ≤ x := hx
    exact ne_of_gt (by linarith : 0 < 1 + x)
  have hj := concaveOn_log_one_add.le_map_integral hcont isClosed_Ici
    (ae_of_all μ hXnonneg) hXint (by simpa only [Function.comp_def] using hlogint)
  have hfirst := integral_le_sqrt_integral_sq hXnonneg hXint hXsqint
  rw [hsecond] at hfirst
  have havg : 0 ≤ ∫ ω, X ω ∂μ := integral_nonneg hXnonneg
  exact hj.trans (Real.log_le_log (by linarith) (by linarith))

/-- The geometric-time event `lambda * X² ≥ 1` has mass at least `1/18`. -/
theorem one_div_eighteen_le_measureReal_scaled_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {lambda : ℝ} (hlambda : 0 < lambda)
    (hX : Measurable X)
    (hXsqint : Integrable (fun ω => X ω ^ 2) μ)
    (hXfourthint : Integrable (fun ω => X ω ^ 4) μ)
    (hsecond : ∫ ω, X ω ^ 2 ∂μ = 2 / lambda)
    (hfourth : ∫ ω, X ω ^ 4 ∂μ ≤ 18 / lambda ^ 2) :
    1 / 18 ≤ μ.real {ω | 1 ≤ lambda * X ω ^ 2} := by
  let Y : Ω → ℝ := fun ω => lambda * X ω ^ 2
  have hY : Measurable Y := measurable_const.mul (hX.pow_const 2)
  have hYnonneg : ∀ ω, 0 ≤ Y ω := fun ω => mul_nonneg hlambda.le (sq_nonneg _)
  have hYint : Integrable Y μ := hXsqint.const_mul lambda
  have hYsqint : Integrable (fun ω => Y ω ^ 2) μ := by
    apply (hXfourthint.const_mul (lambda ^ 2)).congr
    filter_upwards [] with ω
    dsimp [Y]
    ring
  have hsecondY : ∫ ω, Y ω ∂μ = 2 := by
    rw [show (∫ ω, Y ω ∂μ) = lambda * ∫ ω, X ω ^ 2 ∂μ by
      exact integral_const_mul lambda (fun ω => X ω ^ 2), hsecond]
    field_simp [ne_of_gt hlambda]
  have hfourthY : ∫ ω, Y ω ^ 2 ∂μ ≤ 18 := by
    rw [show (∫ ω, Y ω ^ 2 ∂μ) = lambda ^ 2 * ∫ ω, X ω ^ 4 ∂μ by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with ω
      dsimp [Y]
      ring]
    calc
      lambda ^ 2 * ∫ ω, X ω ^ 4 ∂μ ≤ lambda ^ 2 * (18 / lambda ^ 2) :=
        mul_le_mul_of_nonneg_left hfourth (sq_nonneg lambda)
      _ = 18 := by field_simp [ne_of_gt hlambda]
  exact one_div_eighteen_le_measureReal_one_le hY hYnonneg hYint hYsqint
    hsecondY hfourthY

/-- The two-sided logarithmic estimate for the geometric-time expected height.
The height bounds are pointwise statistical inputs; no torus or full-plane
limit identification is asserted by this theorem. -/
theorem log_height_expectation_bounds
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X V : Ω → ℝ} {lambda c C : ℝ} (hlambda : 0 < lambda)
    (hc : 0 < c) (hC : 0 < C)
    (hX : Measurable X) (hXnonneg : ∀ ω, 0 ≤ X ω)
    (hXint : Integrable X μ) (hXsqint : Integrable (fun ω => X ω ^ 2) μ)
    (hXfourthint : Integrable (fun ω => X ω ^ 4) μ)
    (hsecond : ∫ ω, X ω ^ 2 ∂μ = 2 / lambda)
    (hfourth : ∫ ω, X ω ^ 4 ∂μ ≤ 18 / lambda ^ 2)
    (hVint : Integrable V μ)
    (hVlower : ∀ ω, c * Real.log (1 + X ω) ≤ V ω)
    (hVupper : ∀ ω, V ω ≤ C * Real.log (1 + X ω)) :
    c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) ≤ ∫ ω, V ω ∂μ ∧
      (∫ ω, V ω ∂μ) ≤ C * Real.log (1 + Real.sqrt (2 / lambda)) := by
  let E : Set Ω := {ω | 1 ≤ lambda * X ω ^ 2}
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (measurable_const.mul (hX.pow_const 2))
  have hprob : 1 / 18 ≤ μ.real E :=
    one_div_eighteen_le_measureReal_scaled_sq hlambda hX hXsqint hXfourthint
      hsecond hfourth
  have hVnonneg : ∀ ω, 0 ≤ V ω := by
    intro ω
    apply le_trans _ (hVlower ω)
    exact mul_nonneg hc.le (Real.log_nonneg (by linarith [hXnonneg ω] : 1 ≤ 1 + X ω))
  have hpoint : ∀ ω ∈ E,
      c * Real.log (1 + Real.sqrt lambda⁻¹) ≤ V ω := by
    intro ω hω
    have hω' : 1 ≤ lambda * X ω ^ 2 := hω
    have hsq : lambda⁻¹ ≤ X ω ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hω' (inv_nonneg.mpr hlambda.le)
      calc
        lambda⁻¹ = lambda⁻¹ * 1 := by ring
        _ ≤ lambda⁻¹ * (lambda * X ω ^ 2) := hmul
        _ = X ω ^ 2 := by field_simp [ne_of_gt hlambda]
    have hsqrt : Real.sqrt lambda⁻¹ ≤ X ω := by
      calc
        Real.sqrt lambda⁻¹ ≤ Real.sqrt (X ω ^ 2) := Real.sqrt_le_sqrt hsq
        _ = X ω := Real.sqrt_sq (hXnonneg ω)
    have hlog : Real.log (1 + Real.sqrt lambda⁻¹) ≤ Real.log (1 + X ω) := by
      apply Real.log_le_log (by positivity)
      linarith
    exact (mul_le_mul_of_nonneg_left hlog hc.le).trans (hVlower ω)
  have hset : c * Real.log (1 + Real.sqrt lambda⁻¹) * μ.real E ≤
      ∫ ω in E, V ω ∂μ := by
    calc
      c * Real.log (1 + Real.sqrt lambda⁻¹) * μ.real E =
          ∫ _ω in E, c * Real.log (1 + Real.sqrt lambda⁻¹) ∂μ := by
        rw [setIntegral_const, smul_eq_mul]
        ring
      _ ≤ ∫ ω in E, V ω ∂μ := by
        apply integral_mono_ae (integrable_const _) hVint.integrableOn
        filter_upwards [ae_restrict_mem hE] with ω hω
        exact hpoint ω hω
  have hLnonneg : 0 ≤ c * Real.log (1 + Real.sqrt lambda⁻¹) := by
    apply mul_nonneg hc.le
    exact Real.log_nonneg (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hscaledprob : c * Real.log (1 + Real.sqrt lambda⁻¹) / 18 ≤
      c * Real.log (1 + Real.sqrt lambda⁻¹) * μ.real E := by
    have hmul := mul_le_mul_of_nonneg_left hprob hLnonneg
    calc
      c * Real.log (1 + Real.sqrt lambda⁻¹) / 18 =
          c * Real.log (1 + Real.sqrt lambda⁻¹) * (1 / 18) := by ring
      _ ≤ c * Real.log (1 + Real.sqrt lambda⁻¹) * μ.real E := hmul
  have hfulltail : (∫ ω in E, V ω ∂μ) ≤ ∫ ω, V ω ∂μ :=
    setIntegral_le_integral hVint (ae_of_all μ hVnonneg)
  have hlogint := integrable_log_one_add hX hXnonneg hXint
  constructor
  · calc
      c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) =
          c * Real.log (1 + Real.sqrt lambda⁻¹) / 18 := by ring
      _ ≤ ∫ ω, V ω ∂μ := hscaledprob.trans (hset.trans hfulltail)
  · calc
      (∫ ω, V ω ∂μ) ≤ ∫ ω, C * Real.log (1 + X ω) ∂μ :=
        integral_mono hVint (hlogint.const_mul C) hVupper
      _ = C * ∫ ω, Real.log (1 + X ω) ∂μ := integral_const_mul _ _
      _ ≤ C * Real.log (1 + Real.sqrt (2 / lambda)) :=
        mul_le_mul_of_nonneg_left
          (integral_log_one_add_le_log_one_add_sqrt hX hXnonneg hXint hXsqint hsecond)
          hC.le

/-- Logarithmic bounds for the sum of the two actual reversible drift
energies. The exact geometric-time identity is a transport premise here,
not a theorem asserted by this analytic module. -/
theorem stationaryModel_sum_hMinusEnergy_log_bounds_of_identity
    (D : StationaryModel)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X V : Ω → ℝ} {lambda c C q : ℝ} (hlambda : 0 < lambda)
    (hc : 0 < c) (hC : 0 < C) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hidentity :
      (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) =
        (∫ ω, V ω ∂μ) - q)
    (hX : Measurable X) (hXnonneg : ∀ ω, 0 ≤ X ω)
    (hXint : Integrable X μ) (hXsqint : Integrable (fun ω => X ω ^ 2) μ)
    (hXfourthint : Integrable (fun ω => X ω ^ 4) μ)
    (hsecond : ∫ ω, X ω ^ 2 ∂μ = 2 / lambda)
    (hfourth : ∫ ω, X ω ^ 4 ∂μ ≤ 18 / lambda ^ 2)
    (hVint : Integrable V μ)
    (hVlower : ∀ ω, c * Real.log (1 + X ω) ≤ V ω)
    (hVupper : ∀ ω, V ω ≤ C * Real.log (1 + X ω)) :
    c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1 ≤
        ∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) ∧
      (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) ≤
        C * Real.log (1 + Real.sqrt (2 / lambda)) := by
  have hb := log_height_expectation_bounds hlambda hc hC hX hXnonneg hXint
    hXsqint hXfourthint hsecond hfourth hVint hVlower hVupper
  rw [hidentity]
  constructor <;> linarith [hb.1, hb.2]

/-- Under the additional square-axis energy equality, both actual drift
components inherit explicit logarithmic upper and lower windows. The divisor
`2⁻¹` in the lower window is the one coming from the correction at most one. -/
theorem stationaryModel_components_hMinusEnergy_log_bounds_of_sum
    (D : StationaryModel) {lambda c C : ℝ} (hlambda : 0 < lambda)
    (haxis :
      D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) =
        D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 1))
    (hsum :
      c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1 ≤
          ∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) ∧
        (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) ≤
          C * Real.log (1 + Real.sqrt (2 / lambda))) :
    ((c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1) / 2 ≤
        D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) ∧
      D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) ≤
        C * Real.log (1 + Real.sqrt (2 / lambda)) / 2) ∧
      ((c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1) / 2 ≤
        D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 1) ∧
      D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 1) ≤
        C * Real.log (1 + Real.sqrt (2 / lambda)) / 2) := by
  have hs := hsum
  rw [Fin.sum_univ_two] at hs
  constructor <;> constructor <;> nlinarith [hs.1, hs.2, haxis]

/-- The shifted upper logarithm is at most twice `log (1/lambda)` for
`0 < lambda ≤ 1/2`. -/
theorem log_one_add_sqrt_two_div_le_two_log_inv
    {lambda : ℝ} (hlambda : 0 < lambda) (hlambdaHalf : lambda ≤ 1 / 2) :
    Real.log (1 + Real.sqrt (2 / lambda)) ≤ 2 * Real.log lambda⁻¹ := by
  have hx : 2 ≤ lambda⁻¹ := by
    have hi := (inv_le_inv₀ (show 0 < (1 / 2 : ℝ) by norm_num) hlambda).2 hlambdaHalf
    norm_num at hi ⊢
    exact hi
  have hx0 : 0 < lambda⁻¹ := inv_pos.mpr hlambda
  have hsquare : Real.sqrt (2 * lambda⁻¹) ^ 2 ≤ (lambda⁻¹) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  have hsqrt : Real.sqrt (2 * lambda⁻¹) ≤ lambda⁻¹ :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).1 hsquare
  have hbound : 1 + Real.sqrt (2 * lambda⁻¹) ≤ (lambda⁻¹) ^ 2 := by
    nlinarith
  rw [show 2 / lambda = 2 * lambda⁻¹ by ring]
  calc
    Real.log (1 + Real.sqrt (2 * lambda⁻¹)) ≤ Real.log ((lambda⁻¹) ^ 2) :=
      Real.log_le_log (by positivity) hbound
    _ = 2 * Real.log lambda⁻¹ := by rw [Real.log_pow]; norm_num

/-- The shifted lower logarithm is at least half `log (1/lambda)` for
`0 < lambda ≤ 1`. -/
theorem half_log_inv_le_log_one_add_sqrt_inv
    {lambda : ℝ} (hlambda : 0 < lambda) (hlambdaOne : lambda ≤ 1) :
    (1 / 2) * Real.log lambda⁻¹ ≤ Real.log (1 + Real.sqrt lambda⁻¹) := by
  have hx : 1 ≤ lambda⁻¹ := by
    exact (one_le_inv₀ hlambda).2 hlambdaOne
  have hx0 : 0 < lambda⁻¹ := inv_pos.mpr hlambda
  have hsqrt : 0 ≤ Real.sqrt lambda⁻¹ := Real.sqrt_nonneg _
  have hbound : lambda⁻¹ ≤ (1 + Real.sqrt lambda⁻¹) ^ 2 := by
    have hsquare := Real.sq_sqrt hx0.le
    nlinarith
  have hlog := Real.log_le_log hx0 hbound
  rw [Real.log_pow] at hlog
  norm_num at hlog ⊢
  linarith

/-- Explicit `log(1/lambda)` growth from the shifted component bounds.
The lower constant is exactly `c/144`; the extra hypothesis is a concrete
small-mass window ensuring that subtracting the correction is harmless. -/
theorem component_log_growth_of_explicit_bounds
    {a lambda c C : ℝ} (hlambda : 0 < lambda) (hlambdaHalf : lambda ≤ 1 / 2)
    (hc : 0 < c) (hC : 0 < C) (hlarge : 72 / c ≤ Real.log lambda⁻¹)
    (hlower : (c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1) / 2 ≤ a)
    (hupper : a ≤ C * Real.log (1 + Real.sqrt (2 / lambda)) / 2) :
    c / 144 * Real.log lambda⁻¹ ≤ a ∧ a ≤ C * Real.log lambda⁻¹ := by
  have hlambdaOne : lambda ≤ 1 := by linarith
  have hhalf := half_log_inv_le_log_one_add_sqrt_inv hlambda hlambdaOne
  have hscaled := mul_le_mul_of_nonneg_left hhalf
    (show 0 ≤ c / 18 by positivity)
  have hbig : 1 / 2 ≤ c / 144 * Real.log lambda⁻¹ := by
    have hm := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ c / 144 by positivity)
    calc
      (1 / 2 : ℝ) = c / 144 * (72 / c) := by field_simp [ne_of_gt hc]; ring
      _ ≤ c / 144 * Real.log lambda⁻¹ := hm
  constructor
  · nlinarith
  · calc
      a ≤ C * Real.log (1 + Real.sqrt (2 / lambda)) / 2 := hupper
      _ ≤ C * (2 * Real.log lambda⁻¹) / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_left
          (log_one_add_sqrt_two_div_le_two_log_inv hlambda hlambdaHalf) hC.le
      _ = C * Real.log lambda⁻¹ := by ring

/-- Both original drift energies have two-sided logarithmic growth whenever
the geometric identity transport and actual square-axis energy equality are
available at the stated small mass. -/
theorem stationaryModel_components_hMinusEnergy_log_growth_of_sum
    (D : StationaryModel) {lambda c C : ℝ} (hlambda : 0 < lambda)
    (hlambdaHalf : lambda ≤ 1 / 2) (hc : 0 < c) (hC : 0 < C)
    (hlarge : 72 / c ≤ Real.log lambda⁻¹)
    (haxis :
      D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) =
        D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 1))
    (hsum :
      c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1 ≤
          ∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) ∧
        (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) ≤
          C * Real.log (1 + Real.sqrt (2 / lambda))) :
    (c / 144 * Real.log lambda⁻¹ ≤
        D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) ∧
      D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) ≤
        C * Real.log lambda⁻¹) ∧
      (c / 144 * Real.log lambda⁻¹ ≤
        D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 1) ∧
      D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 1) ≤
        C * Real.log lambda⁻¹) := by
  have hb := stationaryModel_components_hMinusEnergy_log_bounds_of_sum
    D hlambda haxis hsum
  exact ⟨component_log_growth_of_explicit_bounds hlambda hlambdaHalf hc hC
      hlarge hb.1.1 hb.1.2,
    component_log_growth_of_explicit_bounds hlambda hlambdaHalf hc hC
      hlarge hb.2.1 hb.2.2⟩

/-- Probability weight of the geometric clock with failure ratio `r`. -/
noncomputable def geometricWeight (r : ℝ) (n : ℕ) : ℝ := (1 - r) * r ^ n

/-- The exact Appendix B ratio at reversible mass `lambda`. -/
noncomputable def reversibleGeometricRatio (lambda : ℝ) : ℝ := 2 / (lambda + 2)

/-- Exact second geometric series: the square is decomposed into the proved
binomial, first-moment, and zeroth-moment geometric sums. -/
theorem tsum_nat_sq_mul_pow {r : ℝ} (hr : ‖r‖ < 1) :
    (∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n) = r * (1 + r) / (1 - r) ^ 3 := by
  have hrlt : r < 1 := by
    have habs : |r| < 1 := by simpa only [Real.norm_eq_abs] using hr
    exact lt_of_le_of_lt (le_abs_self r) habs
  have hden : 0 < 1 - r := sub_pos.mpr hrlt
  have hchoose := summable_choose_mul_geometric_of_norm_lt_one 2 hr
  have hnat : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_norm_lt_one hr
  have hdecomp : (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) = fun n =>
      2 * ((((n + 2 : ℕ).choose 2 : ℕ) : ℝ) * r ^ n) -
        3 * ((n : ℝ) * r ^ n) - 2 * r ^ n := by
    funext n
    have hn : (n : ℝ) ^ 2 =
        2 * (((n + 2 : ℕ).choose 2 : ℕ) : ℝ) - 3 * n - 2 := by
      rw [Nat.cast_choose_two]
      push_cast
      ring
    rw [hn]
    ring
  rw [hdecomp]
  rw [(hchoose.mul_left 2).sub (hnat.mul_left 3) |>.tsum_sub (hgeom.mul_left 2),
    (hchoose.mul_left 2).tsum_sub (hnat.mul_left 3)]
  simp only [tsum_mul_left]
  rw [tsum_choose_mul_geometric_of_norm_lt_one 2 hr,
    tsum_coe_mul_geometric_of_norm_lt_one hr, tsum_geometric_of_norm_lt_one hr]
  field_simp [ne_of_gt hden]
  ring

/-- Geometric probabilities sum to one. -/
theorem tsum_geometricWeight {r : ℝ} (hr : ‖r‖ < 1) :
    (∑' n : ℕ, geometricWeight r n) = 1 := by
  simp only [geometricWeight, tsum_mul_left, tsum_geometric_of_norm_lt_one hr]
  have hrlt : r < 1 := by
    have habs : |r| < 1 := by simpa only [Real.norm_eq_abs] using hr
    exact lt_of_le_of_lt (le_abs_self r) habs
  exact mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hrlt))

/-- First moment of the geometric clock. -/
theorem tsum_geometricWeight_mul_nat {r : ℝ} (hr : ‖r‖ < 1) :
    (∑' n : ℕ, geometricWeight r n * (n : ℝ)) = r / (1 - r) := by
  calc
    (∑' n : ℕ, geometricWeight r n * (n : ℝ)) =
        ∑' n : ℕ, (1 - r) * ((n : ℝ) * r ^ n) := by
      apply tsum_congr
      intro n
      simp only [geometricWeight]
      ring
    _ = (1 - r) * ∑' n : ℕ, (n : ℝ) * r ^ n := tsum_mul_left
    _ = (1 - r) * (r / (1 - r) ^ 2) := by
      rw [tsum_coe_mul_geometric_of_norm_lt_one hr]
    _ = r / (1 - r) := by
      have hrlt : r < 1 := by
        have habs : |r| < 1 := by simpa only [Real.norm_eq_abs] using hr
        exact lt_of_le_of_lt (le_abs_self r) habs
      field_simp [ne_of_gt (sub_pos.mpr hrlt)]

/-- Second moment of the geometric clock. -/
theorem tsum_geometricWeight_mul_nat_sq {r : ℝ} (hr : ‖r‖ < 1) :
    (∑' n : ℕ, geometricWeight r n * (n : ℝ) ^ 2) = r * (1 + r) / (1 - r) ^ 2 := by
  calc
    (∑' n : ℕ, geometricWeight r n * (n : ℝ) ^ 2) =
        ∑' n : ℕ, (1 - r) * ((n : ℝ) ^ 2 * r ^ n) := by
      apply tsum_congr
      intro n
      simp only [geometricWeight]
      ring
    _ = (1 - r) * ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n := tsum_mul_left
    _ = (1 - r) * (r * (1 + r) / (1 - r) ^ 3) := by rw [tsum_nat_sq_mul_pow hr]
    _ = r * (1 + r) / (1 - r) ^ 2 := by
      have hrlt : r < 1 := by
        have habs : |r| < 1 := by simpa only [Real.norm_eq_abs] using hr
        exact lt_of_le_of_lt (le_abs_self r) habs
      field_simp [ne_of_gt (sub_pos.mpr hrlt)]

/-- The Appendix B ratio is nonnegative at positive mass. -/
theorem reversibleGeometricRatio_nonneg {lambda : ℝ} (hlambda : 0 < lambda) :
    0 ≤ reversibleGeometricRatio lambda := by
  unfold reversibleGeometricRatio
  positivity

/-- The Appendix B ratio is strictly below one at positive mass. -/
theorem reversibleGeometricRatio_lt_one {lambda : ℝ} (hlambda : 0 < lambda) :
    reversibleGeometricRatio lambda < 1 := by
  unfold reversibleGeometricRatio
  exact (div_lt_one (by positivity)).2 (by linarith)

/-- One minus the Appendix B ratio is the success probability. -/
theorem one_sub_reversibleGeometricRatio {lambda : ℝ} (hlambda : 0 < lambda) :
    1 - reversibleGeometricRatio lambda = lambda / (lambda + 2) := by
  unfold reversibleGeometricRatio
  field_simp [ne_of_gt hlambda]
  ring

/-- Exact mean `2/lambda` of the Appendix B geometric clock. -/
theorem tsum_reversibleGeometricWeight_mul_nat {lambda : ℝ} (hlambda : 0 < lambda) :
    (∑' n : ℕ, geometricWeight (reversibleGeometricRatio lambda) n * (n : ℝ)) =
      2 / lambda := by
  rw [tsum_geometricWeight_mul_nat
    (by simpa only [Real.norm_of_nonneg (reversibleGeometricRatio_nonneg hlambda)] using
      reversibleGeometricRatio_lt_one hlambda),
    one_sub_reversibleGeometricRatio hlambda, reversibleGeometricRatio]
  field_simp [ne_of_gt hlambda]

/-- Exact second moment `8/lambda² + 2/lambda` of the Appendix B clock. -/
theorem tsum_reversibleGeometricWeight_mul_nat_sq {lambda : ℝ} (hlambda : 0 < lambda) :
    (∑' n : ℕ, geometricWeight (reversibleGeometricRatio lambda) n * (n : ℝ) ^ 2) =
      8 / lambda ^ 2 + 2 / lambda := by
  rw [tsum_geometricWeight_mul_nat_sq
    (by simpa only [Real.norm_of_nonneg (reversibleGeometricRatio_nonneg hlambda)] using
      reversibleGeometricRatio_lt_one hlambda),
    one_sub_reversibleGeometricRatio hlambda, reversibleGeometricRatio]
  field_simp [ne_of_gt hlambda]
  ring

lemma toMeasure_bind_eq_sum {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (g : α → PMF β) :
    (p.bind g).toMeasure = Measure.sum (fun a => p a • (g a).toMeasure) := by
  ext A hA
  rw [PMF.toMeasure_bind_apply _ _ _ hA, Measure.sum_apply _ hA]
  apply tsum_congr
  intro a
  rfl

lemma hasSum_integral_pmf_bind {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (g : α → PMF β) (f : β → ℝ)
    (hf : Integrable f (p.bind g).toMeasure) :
    HasSum (fun a => (p a).toReal • ∫ z, f z ∂(g a).toMeasure)
      (∫ z, f z ∂(p.bind g).toMeasure) := by
  rw [toMeasure_bind_eq_sum p g] at hf ⊢
  have hsum := hasSum_integral_measure hf
  simp_rw [integral_smul_measure] at hsum
  exact hsum

lemma integrable_pmf_of_bound {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (p : PMF α) (f : α → ℝ) (C : ℝ)
    (hbound : ∀ a, p a ≠ 0 → ‖f a‖ ≤ C) : Integrable f p.toMeasure := by
  have hmeasure : p.toMeasure = Measure.sum (fun a => p a • Measure.dirac a) := by
    calc
      p.toMeasure = Measure.sum (fun a => p.toMeasure {a} • Measure.dirac a) :=
        (Measure.sum_smul_dirac p.toMeasure).symm
      _ = Measure.sum (fun a => p a • Measure.dirac a) := by
        congr 1
        funext a
        rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton a)]
  rw [hmeasure]
  apply integrable_sum_dirac (fun a => p.apply_ne_top a)
  have hp : Summable (fun a => (p a).toReal) :=
    ENNReal.summable_toReal p.tsum_coe_ne_top
  apply Summable.of_norm_bounded (hp.mul_right |C|)
  intro a
  by_cases ha : p a = 0
  · simp [ha]
  · calc
      ‖(p a).toReal * ‖f a‖‖ = (p a).toReal * ‖f a‖ := by
        rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ (p a).toReal * |C| :=
        mul_le_mul_of_nonneg_left ((hbound a ha).trans (le_abs_self C))
          ENNReal.toReal_nonneg

noncomputable def simpleStepPMF : PMF Choice := PMF.uniformOfFintype Choice

noncomputable def simpleWalkLaw : ℕ → PMF Lattice
  | 0 => PMF.pure 0
  | n + 1 => (simpleWalkLaw n).bind
      (fun s => simpleStepPMF.map (fun u => s + spatialJump u))

lemma sqNorm_support_simpleWalkLaw_le {n : ℕ} {z : Lattice}
    (hz : z ∈ (simpleWalkLaw n).support) : sqNorm z ≤ (n : ℝ) ^ 2 := by
  induction n generalizing z with
  | zero =>
      have hz0 : z = 0 := (PMF.mem_support_pure_iff _ _).mp hz
      simp [hz0, sqNorm]
  | succ n ih =>
      rw [simpleWalkLaw] at hz
      rw [PMF.mem_support_bind_iff] at hz
      rcases hz with ⟨s, hs, hzmap⟩
      rw [PMF.mem_support_map_iff] at hzmap
      rcases hzmap with ⟨u, _hu, hzu⟩
      have hsbound := ih hs
      have hnorms : ‖euclideanEmbed s‖ ≤ (n : ℝ) := by
        have hsquare : ‖euclideanEmbed s‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
          rw [euclideanEmbed_norm_sq]
          exact hsbound
        exact (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 hsquare
      have hjump : ‖euclideanEmbed (spatialJump u)‖ = 1 := by
        have hsquare : ‖euclideanEmbed (spatialJump u)‖ ^ 2 = 1 := by
          rw [euclideanEmbed_norm_sq, sqNorm_spatialJump]
        nlinarith [norm_nonneg (euclideanEmbed (spatialJump u))]
      have htri : ‖euclideanEmbed z‖ ≤ (n : ℝ) + 1 := by
        rw [← hzu, euclideanEmbed_add]
        exact (norm_add_le _ _).trans (add_le_add hnorms hjump.le)
      have hsquare : ‖euclideanEmbed z‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
        apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).2
        simpa only [Nat.cast_add, Nat.cast_one] using htri
      rw [euclideanEmbed_norm_sq] at hsquare
      exact hsquare

lemma hasSum_pmf_integral {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (p : PMF α) (f : α → ℝ) (hf : Integrable f p.toMeasure) :
    HasSum (fun a => (p a).toReal • f a) (∫ a, f a ∂p.toMeasure) := by
  have hmeasure : p.toMeasure = Measure.sum (fun a => p a • Measure.dirac a) := by
    calc
      p.toMeasure = Measure.sum (fun a => p.toMeasure {a} • Measure.dirac a) :=
        (Measure.sum_smul_dirac p.toMeasure).symm
      _ = Measure.sum (fun a => p a • Measure.dirac a) := by
        congr 1
        funext a
        rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton a)]
  rw [hmeasure] at hf ⊢
  have hsum := hasSum_integral_measure hf
  simpa only [integral_smul_measure, integral_dirac] using hsum

lemma integrable_simpleWalkLaw_sqNorm (n : ℕ) :
    Integrable sqNorm (simpleWalkLaw n).toMeasure := by
  apply integrable_pmf_of_bound (simpleWalkLaw n) sqNorm ((n : ℝ) ^ 2)
  intro z hz
  rw [Real.norm_of_nonneg (sqNorm_nonneg z)]
  exact sqNorm_support_simpleWalkLaw_le hz

lemma integrable_simpleWalkLaw_sqNorm_sq (n : ℕ) :
    Integrable (fun z => sqNorm z ^ 2) (simpleWalkLaw n).toMeasure := by
  apply integrable_pmf_of_bound (simpleWalkLaw n) (fun z => sqNorm z ^ 2) (((n : ℝ) ^ 2) ^ 2)
  intro z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (sqNorm_nonneg z) (sqNorm_support_simpleWalkLaw_le hz) 2

lemma simpleWalk_inner_second (s : Lattice) :
    (∫ z, sqNorm z ∂(simpleStepPMF.map (fun u => s + spatialJump u)).toMeasure) =
      sqNorm s + 1 := by
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [simpleStepPMF, PMF.integral_eq_sum]
  simp [PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    spatialJump, step, sqNorm]
  ring

lemma simpleWalk_inner_fourth (s : Lattice) :
    (∫ z, sqNorm z ^ 2 ∂(simpleStepPMF.map (fun u => s + spatialJump u)).toMeasure) =
      sqNorm s ^ 2 + 4 * sqNorm s + 1 := by
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [simpleStepPMF, PMF.integral_eq_sum]
  simp [PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    spatialJump, step, sqNorm]
  ring

lemma simpleWalk_second_moment (n : ℕ) :
    (∫ z, sqNorm z ∂(simpleWalkLaw n).toMeasure) = (n : ℝ) := by
  induction n with
  | zero =>
      rw [simpleWalkLaw, PMF.toMeasure_pure, integral_dirac]
      simp [sqNorm]
  | succ n ih =>
      have hbind := hasSum_integral_pmf_bind (simpleWalkLaw n)
        (fun s => simpleStepPMF.map (fun u => s + spatialJump u)) sqNorm
        (integrable_simpleWalkLaw_sqNorm (n + 1))
      simp_rw [simpleWalk_inner_second] at hbind
      have hsquare := hasSum_pmf_integral (simpleWalkLaw n) sqNorm
        (integrable_simpleWalkLaw_sqNorm n)
      have hone : HasSum (fun s => ((simpleWalkLaw n) s).toReal • (1 : ℝ)) 1 := by
        simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
          one_smul] using hasSum_pmf_integral (simpleWalkLaw n) (fun _ => (1 : ℝ))
          (integrable_const 1)
      have hcombined : HasSum
          (fun s => ((simpleWalkLaw n) s).toReal • (sqNorm s + 1))
          ((∫ z, sqNorm z ∂(simpleWalkLaw n).toMeasure) + 1) := by
        apply (hsquare.add hone).congr_fun
        intro s
        simp only [smul_eq_mul, mul_one]
        ring
      have heq := hbind.unique hcombined
      rw [simpleWalkLaw]
      calc
        (∫ z, sqNorm z ∂((simpleWalkLaw n).bind
            (fun s => simpleStepPMF.map (fun u => s + spatialJump u))).toMeasure) =
            (∫ z, sqNorm z ∂(simpleWalkLaw n).toMeasure) + 1 := heq
        _ = (n : ℝ) + 1 := by rw [ih]
        _ = ((n + 1 : ℕ) : ℝ) := by norm_num

lemma simpleWalk_fourth_moment (n : ℕ) :
    (∫ z, sqNorm z ^ 2 ∂(simpleWalkLaw n).toMeasure) =
      2 * (n : ℝ) ^ 2 - n := by
  induction n with
  | zero =>
      rw [simpleWalkLaw, PMF.toMeasure_pure, integral_dirac]
      norm_num [sqNorm]
  | succ n ih =>
      have hbind := hasSum_integral_pmf_bind (simpleWalkLaw n)
        (fun s => simpleStepPMF.map (fun u => s + spatialJump u))
        (fun z => sqNorm z ^ 2) (integrable_simpleWalkLaw_sqNorm_sq (n + 1))
      simp_rw [simpleWalk_inner_fourth] at hbind
      have hsquare2 := hasSum_pmf_integral (simpleWalkLaw n) (fun z => sqNorm z ^ 2)
        (integrable_simpleWalkLaw_sqNorm_sq n)
      have hsquare := hasSum_pmf_integral (simpleWalkLaw n) sqNorm
        (integrable_simpleWalkLaw_sqNorm n)
      have hone : HasSum (fun s => ((simpleWalkLaw n) s).toReal • (1 : ℝ)) 1 := by
        simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
          one_smul] using hasSum_pmf_integral (simpleWalkLaw n) (fun _ => (1 : ℝ))
          (integrable_const 1)
      have hcombined : HasSum
          (fun s => ((simpleWalkLaw n) s).toReal •
            (sqNorm s ^ 2 + 4 * sqNorm s + 1))
          ((∫ z, sqNorm z ^ 2 ∂(simpleWalkLaw n).toMeasure) +
            (4 * (∫ z, sqNorm z ∂(simpleWalkLaw n).toMeasure) + 1)) := by
        apply (hsquare2.add ((hsquare.mul_left 4).add hone)).congr_fun
        intro s
        simp only [smul_eq_mul]
        ring
      have heq := hbind.unique hcombined
      rw [simpleWalkLaw]
      calc
        (∫ z, sqNorm z ^ 2 ∂((simpleWalkLaw n).bind
            (fun s => simpleStepPMF.map (fun u => s + spatialJump u))).toMeasure) =
            (∫ z, sqNorm z ^ 2 ∂(simpleWalkLaw n).toMeasure) +
              (4 * (∫ z, sqNorm z ∂(simpleWalkLaw n).toMeasure) + 1) := heq
        _ = 2 * ((n + 1 : ℕ) : ℝ) ^ 2 - (n + 1 : ℕ) := by
          rw [ih, simpleWalk_second_moment n]
          push_cast
          ring

/-- Polynomial-zero geometric weights are summable for `‖r‖ < 1`. -/
theorem summable_geometricWeight {r : ℝ} (hr : ‖r‖ < 1) :
    Summable (geometricWeight r) := by
  exact (summable_geometric_of_norm_lt_one hr).mul_left (1 - r)

/-- First-moment geometric weights are summable for `‖r‖ < 1`. -/
theorem summable_geometricWeight_mul_nat {r : ℝ} (hr : ‖r‖ < 1) :
    Summable (fun n => geometricWeight r n * (n : ℝ)) := by
  apply ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left (1 - r)).congr
  intro n
  simp only [geometricWeight, pow_one]
  ring

/-- Second-moment geometric weights are summable for `‖r‖ < 1`. -/
theorem summable_geometricWeight_mul_nat_sq {r : ℝ} (hr : ‖r‖ < 1) :
    Summable (fun n => geometricWeight r n * (n : ℝ) ^ 2) := by
  apply ((summable_pow_mul_geometric_of_norm_lt_one 2 hr).mul_left (1 - r)).congr
  intro n
  simp only [geometricWeight]
  ring

/-- Geometric weights are nonnegative for `0 ≤ r ≤ 1`. -/
theorem geometricWeight_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    0 ≤ geometricWeight r n :=
  mul_nonneg (sub_nonneg.mpr hr1) (pow_nonneg hr0 n)

/-- Norm form of strict contraction of the Appendix B ratio. -/
theorem norm_reversibleGeometricRatio_lt_one {lambda : ℝ} (hlambda : 0 < lambda) :
    ‖reversibleGeometricRatio lambda‖ < 1 := by
  rw [Real.norm_of_nonneg (reversibleGeometricRatio_nonneg hlambda)]
  exact reversibleGeometricRatio_lt_one hlambda

/-- The marginal law of the simple walk at the independent Appendix B
geometric time, represented directly as a weighted sum of finite-time laws. -/
noncomputable def geometricStoppedWalkMeasure (lambda : ℝ) : Measure Lattice :=
  Measure.sum (fun n =>
    ENNReal.ofReal (geometricWeight (reversibleGeometricRatio lambda) n) •
      (simpleWalkLaw n).toMeasure)

/-- The stopped-walk mixture is a probability measure at positive mass. -/
theorem isProbabilityMeasure_geometricStoppedWalkMeasure
    {lambda : ℝ} (hlambda : 0 < lambda) :
    IsProbabilityMeasure (geometricStoppedWalkMeasure lambda) := by
  let r := reversibleGeometricRatio lambda
  have hr : ‖r‖ < 1 := norm_reversibleGeometricRatio_lt_one hlambda
  refine ⟨?_⟩
  rw [geometricStoppedWalkMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => geometricWeight_nonneg (reversibleGeometricRatio_nonneg hlambda)
      (reversibleGeometricRatio_lt_one hlambda).le n)
    (summable_geometricWeight hr), tsum_geometricWeight hr, ENNReal.ofReal_one]

/-- Integrability of squared displacement under the stopped-walk law. -/
theorem integrable_geometricStoppedWalkMeasure_sqNorm
    {lambda : ℝ} (hlambda : 0 < lambda) :
    Integrable sqNorm (geometricStoppedWalkMeasure lambda) := by
  let r := reversibleGeometricRatio lambda
  have hr : ‖r‖ < 1 := norm_reversibleGeometricRatio_lt_one hlambda
  rw [geometricStoppedWalkMeasure, integrable_sum_measure_iff]
  refine ⟨fun n => (integrable_simpleWalkLaw_sqNorm n).smul_measure (by simp), ?_⟩
  have heq : (fun n => ∫ z, ‖sqNorm z‖ ∂
      (ENNReal.ofReal (geometricWeight r n) • (simpleWalkLaw n).toMeasure)) =
      (fun n => geometricWeight r n * (n : ℝ)) := by
    funext n
    rw [integral_smul_measure]
    simp_rw [Real.norm_of_nonneg (sqNorm_nonneg _)]
    rw [simpleWalk_second_moment, ENNReal.toReal_ofReal
        (geometricWeight_nonneg (reversibleGeometricRatio_nonneg hlambda)
          (reversibleGeometricRatio_lt_one hlambda).le n), smul_eq_mul]
  rw [heq]
  exact summable_geometricWeight_mul_nat hr

/-- Exact second moment of the stopped simple walk. -/
theorem geometricStoppedWalkMeasure_second_moment
    {lambda : ℝ} (hlambda : 0 < lambda) :
    (∫ z, sqNorm z ∂geometricStoppedWalkMeasure lambda) = 2 / lambda := by
  let r := reversibleGeometricRatio lambda
  have hr : ‖r‖ < 1 := norm_reversibleGeometricRatio_lt_one hlambda
  have hint := integrable_geometricStoppedWalkMeasure_sqNorm hlambda
  rw [geometricStoppedWalkMeasure] at hint ⊢
  rw [integral_sum_measure hint]
  calc
    (∑' n, ∫ z, sqNorm z ∂
        (ENNReal.ofReal (geometricWeight r n) • (simpleWalkLaw n).toMeasure)) =
        ∑' n, geometricWeight r n * (n : ℝ) := by
      apply tsum_congr
      intro n
      rw [integral_smul_measure, simpleWalk_second_moment, ENNReal.toReal_ofReal
        (geometricWeight_nonneg (reversibleGeometricRatio_nonneg hlambda)
          (reversibleGeometricRatio_lt_one hlambda).le n), smul_eq_mul]
    _ = 2 / lambda := tsum_reversibleGeometricWeight_mul_nat hlambda

/-- Integrability of the fourth power of Euclidean displacement under the
stopped-walk law. -/
theorem integrable_geometricStoppedWalkMeasure_sqNorm_sq
    {lambda : ℝ} (hlambda : 0 < lambda) :
    Integrable (fun z => sqNorm z ^ 2) (geometricStoppedWalkMeasure lambda) := by
  let r := reversibleGeometricRatio lambda
  have hr : ‖r‖ < 1 := norm_reversibleGeometricRatio_lt_one hlambda
  rw [geometricStoppedWalkMeasure, integrable_sum_measure_iff]
  refine ⟨fun n => (integrable_simpleWalkLaw_sqNorm_sq n).smul_measure (by simp), ?_⟩
  have heq : (fun n => ∫ z, ‖sqNorm z ^ 2‖ ∂
      (ENNReal.ofReal (geometricWeight r n) • (simpleWalkLaw n).toMeasure)) =
      (fun n => geometricWeight r n * (2 * (n : ℝ) ^ 2 - n)) := by
    funext n
    rw [integral_smul_measure]
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [simpleWalk_fourth_moment, ENNReal.toReal_ofReal
        (geometricWeight_nonneg (reversibleGeometricRatio_nonneg hlambda)
          (reversibleGeometricRatio_lt_one hlambda).le n), smul_eq_mul]
  rw [heq]
  apply ((summable_geometricWeight_mul_nat_sq hr).mul_left 2 |>.sub
    (summable_geometricWeight_mul_nat hr)).congr
  intro n
  ring

/-- Exact fourth moment `16/lambda² + 2/lambda` of the stopped walk. -/
theorem geometricStoppedWalkMeasure_fourth_moment
    {lambda : ℝ} (hlambda : 0 < lambda) :
    (∫ z, sqNorm z ^ 2 ∂geometricStoppedWalkMeasure lambda) =
      16 / lambda ^ 2 + 2 / lambda := by
  let r := reversibleGeometricRatio lambda
  have hr : ‖r‖ < 1 := norm_reversibleGeometricRatio_lt_one hlambda
  have hint := integrable_geometricStoppedWalkMeasure_sqNorm_sq hlambda
  rw [geometricStoppedWalkMeasure] at hint ⊢
  rw [integral_sum_measure hint]
  calc
    (∑' n, ∫ z, sqNorm z ^ 2 ∂
        (ENNReal.ofReal (geometricWeight r n) • (simpleWalkLaw n).toMeasure)) =
        ∑' n, geometricWeight r n * (2 * (n : ℝ) ^ 2 - n) := by
      apply tsum_congr
      intro n
      rw [integral_smul_measure, simpleWalk_fourth_moment, ENNReal.toReal_ofReal
        (geometricWeight_nonneg (reversibleGeometricRatio_nonneg hlambda)
          (reversibleGeometricRatio_lt_one hlambda).le n), smul_eq_mul]
    _ = 16 / lambda ^ 2 + 2 / lambda := by
      have hs2 := summable_geometricWeight_mul_nat_sq hr
      have hs1 := summable_geometricWeight_mul_nat hr
      rw [show (fun n => geometricWeight r n * (2 * (n : ℝ) ^ 2 - n)) =
          (fun n => 2 * (geometricWeight r n * (n : ℝ) ^ 2) -
            geometricWeight r n * (n : ℝ)) by
        funext n; ring, (hs2.mul_left 2).tsum_sub hs1, tsum_mul_left,
        tsum_reversibleGeometricWeight_mul_nat hlambda,
        tsum_reversibleGeometricWeight_mul_nat_sq hlambda]
      ring

/-- At `0 < lambda ≤ 1`, the exact fourth moment has the Appendix B bound. -/
theorem geometricStoppedWalkMeasure_fourth_moment_le
    {lambda : ℝ} (hlambda : 0 < lambda) (hlambdaOne : lambda ≤ 1) :
    (∫ z, sqNorm z ^ 2 ∂geometricStoppedWalkMeasure lambda) ≤ 18 / lambda ^ 2 := by
  rw [geometricStoppedWalkMeasure_fourth_moment hlambda]
  have hi : 1 ≤ lambda⁻¹ := (one_le_inv₀ hlambda).2 hlambdaOne
  have hi0 : 0 ≤ lambda⁻¹ := inv_nonneg.mpr hlambda.le
  have hisq : lambda⁻¹ ≤ lambda⁻¹ ^ 2 := by nlinarith
  have hbound : 2 / lambda ≤ 2 / lambda ^ 2 := by
    calc
      2 / lambda = 2 * lambda⁻¹ := by ring
      _ ≤ 2 * lambda⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hisq (by norm_num)
      _ = 2 / lambda ^ 2 := by ring
  calc
    16 / lambda ^ 2 + 2 / lambda ≤ 16 / lambda ^ 2 + 2 / lambda ^ 2 :=
      add_le_add_right hbound _
    _ = 18 / lambda ^ 2 := by ring

/-- A height observable dominated by squared displacement is integrable
under every finite walk law and under the geometric stopped law. -/
theorem integrable_geometricStoppedWalkMeasure_of_norm_le_sqNorm
    {lambda : ℝ} (hlambda : 0 < lambda) {V : Lattice → ℝ}
    (hVbound : ∀ z, ‖V z‖ ≤ sqNorm z) :
    Integrable V (geometricStoppedWalkMeasure lambda) := by
  let r := reversibleGeometricRatio lambda
  have hr : ‖r‖ < 1 := norm_reversibleGeometricRatio_lt_one hlambda
  have hweight : ∀ n, 0 ≤ geometricWeight r n := fun n =>
    geometricWeight_nonneg (reversibleGeometricRatio_nonneg hlambda)
      (reversibleGeometricRatio_lt_one hlambda).le n
  have hInt : ∀ n, Integrable V (simpleWalkLaw n).toMeasure := by
    intro n
    apply integrable_pmf_of_bound (simpleWalkLaw n) V ((n : ℝ) ^ 2)
    intro z hz
    exact (hVbound z).trans (sqNorm_support_simpleWalkLaw_le hz)
  rw [geometricStoppedWalkMeasure, integrable_sum_measure_iff]
  refine ⟨fun n => (hInt n).smul_measure (by simp), ?_⟩
  apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun z => norm_nonneg (V z)))
    (fun n => ?_) (summable_geometricWeight_mul_nat hr)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hweight n), smul_eq_mul]
  have hcomp : (∫ z, ‖V z‖ ∂(simpleWalkLaw n).toMeasure) ≤
      ∫ z, sqNorm z ∂(simpleWalkLaw n).toMeasure :=
    integral_mono (hInt n).norm (integrable_simpleWalkLaw_sqNorm n) hVbound
  rw [simpleWalk_second_moment] at hcomp
  exact mul_le_mul_of_nonneg_left hcomp (hweight n)

/-- The stopped expectation of a displacement-dominated observable is the
exact geometric series of its finite-time expectations. -/
theorem integral_geometricStoppedWalkMeasure_eq_tsum_of_norm_le_sqNorm
    {lambda : ℝ} (hlambda : 0 < lambda) {V : Lattice → ℝ}
    (hVbound : ∀ z, ‖V z‖ ≤ sqNorm z) :
    (∫ z, V z ∂geometricStoppedWalkMeasure lambda) =
      ∑' n : ℕ, geometricWeight (reversibleGeometricRatio lambda) n *
        ∫ z, V z ∂(simpleWalkLaw n).toMeasure := by
  have hint := integrable_geometricStoppedWalkMeasure_of_norm_le_sqNorm hlambda hVbound
  rw [geometricStoppedWalkMeasure] at hint ⊢
  rw [integral_sum_measure hint]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, ENNReal.toReal_ofReal
    (geometricWeight_nonneg (reversibleGeometricRatio_nonneg hlambda)
      (reversibleGeometricRatio_lt_one hlambda).le n), smul_eq_mul]

/-- Euclidean displacement of a lattice point, used as the scalar random
variable in Jensen's inequality. -/
noncomputable def stoppedWalkRadius (z : Lattice) : ℝ := Real.sqrt (sqNorm z)

/-- Squared stopped-walk radius is the lattice squared norm. -/
theorem stoppedWalkRadius_sq (z : Lattice) :
    stoppedWalkRadius z ^ 2 = sqNorm z := by
  exact Real.sq_sqrt (sqNorm_nonneg z)

/-- Fourth power of stopped-walk radius is the squared lattice norm. -/
theorem stoppedWalkRadius_pow_four (z : Lattice) :
    stoppedWalkRadius z ^ 4 = sqNorm z ^ 2 := by
  calc
    stoppedWalkRadius z ^ 4 = (stoppedWalkRadius z ^ 2) ^ 2 := by ring
    _ = sqNorm z ^ 2 := by rw [stoppedWalkRadius_sq]

/-- The stopped-walk radius is integrable, with no bound on the number of
steps needed: `sqrt x ≤ 1 + x` and the second moment is enough. -/
theorem integrable_stoppedWalkRadius {lambda : ℝ} (hlambda : 0 < lambda) :
    Integrable stoppedWalkRadius (geometricStoppedWalkMeasure lambda) := by
  let _ := isProbabilityMeasure_geometricStoppedWalkMeasure hlambda
  have hg : Integrable (fun z => 1 + sqNorm z) (geometricStoppedWalkMeasure lambda) :=
    (integrable_const 1).add (integrable_geometricStoppedWalkMeasure_sqNorm hlambda)
  apply hg.mono' (measurable_of_countable _).aestronglyMeasurable
  filter_upwards [] with z
  change ‖stoppedWalkRadius z‖ ≤ 1 + sqNorm z
  calc
    ‖stoppedWalkRadius z‖ = stoppedWalkRadius z :=
      Real.norm_of_nonneg (Real.sqrt_nonneg _)
    _ ≤ 1 + sqNorm z := by
      have hsquare := stoppedWalkRadius_sq z
      have hx0 : 0 ≤ stoppedWalkRadius z := Real.sqrt_nonneg _
      nlinarith [sq_nonneg (stoppedWalkRadius z - 1)]

/-- Second-power integrability of stopped-walk radius. -/
theorem integrable_stoppedWalkRadius_sq {lambda : ℝ} (hlambda : 0 < lambda) :
    Integrable (fun z => stoppedWalkRadius z ^ 2) (geometricStoppedWalkMeasure lambda) := by
  simpa only [stoppedWalkRadius_sq] using
    integrable_geometricStoppedWalkMeasure_sqNorm hlambda

/-- Fourth-power integrability of stopped-walk radius. -/
theorem integrable_stoppedWalkRadius_fourth {lambda : ℝ} (hlambda : 0 < lambda) :
    Integrable (fun z => stoppedWalkRadius z ^ 4) (geometricStoppedWalkMeasure lambda) := by
  simpa only [stoppedWalkRadius_pow_four] using
    integrable_geometricStoppedWalkMeasure_sqNorm_sq hlambda

/-- Exact second moment of stopped-walk radius. -/
theorem stoppedWalkRadius_second_moment {lambda : ℝ} (hlambda : 0 < lambda) :
    (∫ z, stoppedWalkRadius z ^ 2 ∂geometricStoppedWalkMeasure lambda) = 2 / lambda := by
  simpa only [stoppedWalkRadius_sq] using geometricStoppedWalkMeasure_second_moment hlambda

/-- Appendix B fourth-moment bound for stopped-walk radius. -/
theorem stoppedWalkRadius_fourth_moment_le
    {lambda : ℝ} (hlambda : 0 < lambda) (hlambdaOne : lambda ≤ 1) :
    (∫ z, stoppedWalkRadius z ^ 4 ∂geometricStoppedWalkMeasure lambda) ≤
      18 / lambda ^ 2 := by
  simpa only [stoppedWalkRadius_pow_four] using
    geometricStoppedWalkMeasure_fourth_moment_le hlambda hlambdaOne

/-- Logarithmic growth for the two actual reversible drift energies under the
literal geometric stopped-walk law. All walk moments have been discharged;
the exact identity and the statistical height bounds remain explicit. -/
theorem stationaryModel_sum_hMinusEnergy_log_bounds_of_identity_on_stoppedWalk
    (D : StationaryModel) {V : Lattice → ℝ} {lambda c C q : ℝ}
    (hlambda : 0 < lambda) (hlambdaOne : lambda ≤ 1)
    (hc : 0 < c) (hC : 0 < C) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hidentity :
      (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) =
        (∫ z, V z ∂geometricStoppedWalkMeasure lambda) - q)
    (hVint : Integrable V (geometricStoppedWalkMeasure lambda))
    (hVlower : ∀ z, c * Real.log (1 + stoppedWalkRadius z) ≤ V z)
    (hVupper : ∀ z, V z ≤ C * Real.log (1 + stoppedWalkRadius z)) :
    c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1 ≤
        ∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) ∧
      (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) ≤
        C * Real.log (1 + Real.sqrt (2 / lambda)) := by
  let _ := isProbabilityMeasure_geometricStoppedWalkMeasure hlambda
  exact stationaryModel_sum_hMinusEnergy_log_bounds_of_identity D hlambda hc hC
    hq0 hq1 hidentity (measurable_of_countable _) (fun z => Real.sqrt_nonneg _)
    (integrable_stoppedWalkRadius hlambda) (integrable_stoppedWalkRadius_sq hlambda)
    (integrable_stoppedWalkRadius_fourth hlambda)
    (stoppedWalkRadius_second_moment hlambda)
    (stoppedWalkRadius_fourth_moment_le hlambda hlambdaOne)
    hVint hVlower hVupper

/-- Bounded-height form of the stopped-walk logarithmic transport. The
norm bound is exactly the deterministic `|V(S_n)| ≤ n²` input used to justify
resolvent and expectation convergence. -/
theorem stationaryModel_sum_hMinusEnergy_log_bounds_of_identity_on_stoppedWalk_of_bounded
    (D : StationaryModel) {V : Lattice → ℝ} {lambda c C q : ℝ}
    (hlambda : 0 < lambda) (hlambdaOne : lambda ≤ 1)
    (hc : 0 < c) (hC : 0 < C) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hidentity :
      (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) =
        (∫ z, V z ∂geometricStoppedWalkMeasure lambda) - q)
    (hVbound : ∀ z, |V z| ≤ sqNorm z)
    (hVlower : ∀ z, c * Real.log (1 + stoppedWalkRadius z) ≤ V z)
    (hVupper : ∀ z, V z ≤ C * Real.log (1 + stoppedWalkRadius z)) :
    c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1 ≤
        ∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) ∧
      (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) ≤
        C * Real.log (1 + Real.sqrt (2 / lambda)) := by
  have hVint : Integrable V (geometricStoppedWalkMeasure lambda) :=
    integrable_geometricStoppedWalkMeasure_of_norm_le_sqNorm hlambda
      (fun z => by simpa only [Real.norm_eq_abs] using hVbound z)
  exact stationaryModel_sum_hMinusEnergy_log_bounds_of_identity_on_stoppedWalk
    D hlambda hlambdaOne hc hC hq0 hq1 hidentity hVint hVlower hVupper

/-- The bounded-height logarithmic transport specialized to the canonical
full-plane height second moment `E[(h(z)-h(0))²]`, rather than a generic `V`. -/
theorem stationaryModel_actualHeight_log_bounds_of_identity_on_stoppedWalk
    (D : StationaryModel) {lambda c C q : ℝ}
    (hlambda : 0 < lambda) (hlambdaOne : lambda ≤ 1)
    (hc : 0 < c) (hC : 0 < C) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hidentity :
      (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) =
        (∫ z, TorusLimit.heightSecondMoment D.π z 0 ∂
          geometricStoppedWalkMeasure lambda) - q)
    (hVbound : ∀ z, |TorusLimit.heightSecondMoment D.π z 0| ≤ sqNorm z)
    (hVlower : ∀ z, c * Real.log (1 + stoppedWalkRadius z) ≤
      TorusLimit.heightSecondMoment D.π z 0)
    (hVupper : ∀ z, TorusLimit.heightSecondMoment D.π z 0 ≤
      C * Real.log (1 + stoppedWalkRadius z)) :
    c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1 ≤
        ∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) ∧
      (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) ≤
        C * Real.log (1 + Real.sqrt (2 / lambda)) := by
  exact stationaryModel_sum_hMinusEnergy_log_bounds_of_identity_on_stoppedWalk_of_bounded
    D hlambda hlambdaOne hc hC hq0 hq1 hidentity hVbound hVlower hVupper

end

end SquareIce.Analysis.ReversibleGeometricLog
