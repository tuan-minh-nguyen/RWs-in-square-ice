/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaNativeColoringCoupling

/-!
# Covariance from one whole-region disagreement event

The failure event in this module ranges over the whole observation support of
an observable. No coordinate union bound and no observation-cardinality factor
is used. The quantitative estimate is the genuine `q > 2` Hölder bound used by
`prop:local.mixing`.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.WholeRegionCovariance

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.TorusLimit.M7
open InfiniteVolume.PhaseAugmented InfiniteVolume.StationaryCellTrial
open SquareIce.CellGrid FiniteCell FiniteCell.Grid
open SquareIce.ComponentBandBridge ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ActualCellMixingAverage
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.RaySpinka.NativeColoringCoupling

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The `q/(q-1)`-norm of a localabsolute value cut to a measurable event is
bounded by its `q`-norm times the event mass to `(q-2)/q`. This is the second
Hölder step in the whole-region covariance estimate. -/
theorem lpNorm_indicator_abs_le
    {γ : Measure Ω} [IsFiniteMeasure γ] (H : Ω → ℝ) (A : Set Ω)
    (hA : MeasurableSet A) {q : ℝ} (hq : 2 < q)
    (hH : MemLp H (ENNReal.ofReal q) γ) :
    lpNorm (A.indicator (fun z => |H z|)) (ENNReal.ofReal (Real.conjExponent q)) γ ≤
      lpNorm H (ENNReal.ofReal q) γ * (γ.real A) ^ ((q - 2) / q) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  let r : ℝ := Real.conjExponent q
  let u : ℝ := Real.conjExponent (q - 1)
  have hqr : q.HolderConjugate r := Real.HolderConjugate.conjExponent hq1
  have hq_sub : 1 < q - 1 := by linarith
  have hqu : (q - 1).HolderConjugate u := Real.HolderConjugate.conjExponent hq_sub
  have hr : r = q / (q - 1) := rfl
  have hu : u = (q - 1) / (q - 2) := by
    dsimp [u, Real.conjExponent]
    ring
  have hr_pos : 0 < r := hqr.symm.pos
  have hu_pos : 0 < u := hqu.symm.pos
  have hr_le_q : r ≤ q := by
    have hqsub0 : 0 < q - 1 := by linarith
    rw [hr]
    exact (div_le_iff₀ hqsub0).2 (by nlinarith [mul_pos hq0 hqsub0])
  let Z : Ω → ℝ := A.indicator (fun _ => 1)
  let Y : Ω → ℝ := A.indicator (fun z => |H z|)
  have hHr : MemLp H (ENNReal.ofReal r) γ :=
    hH.mono_exponent (ENNReal.ofReal_le_ofReal hr_le_q)
  have hY : MemLp Y (ENNReal.ofReal r) γ := hHr.norm.indicator hA
  have hYr : MemLp (fun z => |H z| ^ r) (ENNReal.ofReal (q - 1)) γ := by
    have hpow := hH.norm_rpow_div (ENNReal.ofReal r)
    rw [ENNReal.toReal_ofReal hr_pos.le] at hpow
    convert hpow using 1
    · funext z
      simp only [Real.norm_eq_abs]
    · rw [← ENNReal.ofReal_div_of_pos hr_pos]
      congr 1
      exact hqr.div_conj_eq_sub_one.symm
  have hZ : MemLp Z (ENNReal.ofReal u) γ :=
    memLp_indicator_const (ENNReal.ofReal u) hA (1 : ℝ)
      (Or.inr (measure_ne_top _ _))
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := γ) hqu.symm
    (f := Z) (g := fun z => |H z| ^ r)
    (ae_of_all _ fun z => by
      by_cases hz : z ∈ A <;> simp [Z, hz])
    (ae_of_all _ fun z => Real.rpow_nonneg (abs_nonneg _) _) hZ hYr
  have hZint : (∫ z, Z z ^ u ∂γ) = γ.real A := by
    have heq : (fun z => Z z ^ u) = Z := by
      funext z
      by_cases hz : z ∈ A <;>
        simp [Z, hz, Real.zero_rpow hu_pos.ne']
    rw [heq]
    exact integral_indicator_one hA
  have hHint : (∫ z, (|H z| ^ r) ^ (q - 1) ∂γ) = ∫ z, |H z| ^ q ∂γ := by
    apply integral_congr_ae
    filter_upwards [] with z
    rw [← Real.rpow_mul (abs_nonneg _), mul_comm r (q - 1), hqr.sub_one_mul_conj]
  rw [hZint, hHint] at hholder
  have hYpow : (fun z => ‖Y z‖ ^ r) = (fun z => Z z * |H z| ^ r) := by
    funext z
    by_cases hz : z ∈ A <;> simp [Y, Z, hz, Real.zero_rpow hr_pos.ne']
  have hnonneg : 0 ≤ ∫ z, Z z * |H z| ^ r ∂γ :=
    integral_nonneg fun z => mul_nonneg
      (by by_cases hz : z ∈ A <;> simp [Z, hz])
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hHnonneg : 0 ≤ ∫ z, |H z| ^ q ∂γ :=
    integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _
  have hmass : 0 ≤ γ.real A := measureReal_nonneg
  have hraise := Real.rpow_le_rpow hnonneg hholder (inv_nonneg.mpr hr_pos.le)
  have hexponent_mass : u⁻¹ * r⁻¹ = (q - 2) / q := by
    rw [hu, hr]
    field_simp
  have hexponent_moment : (q - 1)⁻¹ * r⁻¹ = q⁻¹ := by
    rw [hr]
    field_simp
  have hHnorm : lpNorm H (ENNReal.ofReal q) γ = (∫ z, |H z| ^ q ∂γ) ^ q⁻¹ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hH.1]
    simp only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs]
  rw [lpNorm_eq_integral_norm_rpow_toReal
    (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top hY.1]
  simp only [ENNReal.toReal_ofReal hr_pos.le]
  rw [hYpow]
  calc
    (∫ z, Z z * |H z| ^ r ∂γ) ^ r⁻¹ ≤
        ((γ.real A) ^ u⁻¹ * (∫ z, |H z| ^ q ∂γ) ^ (q - 1)⁻¹) ^ r⁻¹ := by
      simpa only [one_div] using hraise
    _ = (γ.real A) ^ ((q - 2) / q) *
        ((∫ z, |H z| ^ q ∂γ) ^ (q - 1)⁻¹) ^ r⁻¹ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hmass _) (Real.rpow_nonneg hHnonneg _),
        ← Real.rpow_mul hmass, ← Real.rpow_mul hHnonneg, hexponent_mass]
    _ = (γ.real A) ^ ((q - 2) / q) * (∫ z, |H z| ^ q ∂γ) ^ q⁻¹ := by
      rw [← Real.rpow_mul hHnonneg, hexponent_moment]
    _ = lpNorm H (ENNReal.ofReal q) γ * (γ.real A) ^ ((q - 2) / q) := by
      rw [hHnorm]
      ring

/-- Transport a real `q`-moment through an exactly mapped measure. -/
theorem lpNorm_comp_of_map {Λ : Type*} [MeasurableSpace Λ]
    {μ : Measure Λ} {γ : Measure Ω} {f : Ω → Λ} (hf : Measurable f)
    (hmap : γ.map f = μ) {q : ℝ} (hq : 0 < q) (F : Λ → ℝ)
    (hF : MemLp F (ENNReal.ofReal q) μ) :
    lpNorm (F ∘ f) (ENNReal.ofReal q) γ = lpNorm F (ENNReal.ofReal q) μ := by
  have hFf : MemLp (F ∘ f) (ENNReal.ofReal q) γ := by
    apply MemLp.comp_of_map (μ := γ) (f := f) (g := F) _ hf.aemeasurable
    rwa [hmap]
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top hFf.1,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top hF.1]
  simp only [ENNReal.toReal_ofReal hq.le]
  congr 1
  calc
    (∫ z, ‖(F ∘ f) z‖ ^ q ∂γ) = ∫ y, ‖F y‖ ^ q ∂γ.map f := by
      symm
      apply integral_map hf.aemeasurable
      rw [hmap]
      exact (hF.1.norm.aemeasurable.pow_const q).aestronglyMeasurable
    _ = ∫ y, ‖F y‖ ^ q ∂μ := by rw [hmap]

/-- Covariance from one whole-region disagreement event. The event can be the
entire observation support; it is not decomposed into coordinate events. -/
theorem abs_covariance_le_of_whole_failure
    {μ : Measure Ω} {γ : Measure (Ω × Ω)} [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (F H : Ω → ℝ) (A : Set (Ω × Ω)) (hA : MeasurableSet A)
    (hfirst : γ.map Prod.fst = μ) (hsecond : γ.map Prod.snd = μ)
    {q : ℝ} (hq : 2 < q)
    (hF : MemLp F (ENNReal.ofReal q) μ) (hH : MemLp H (ENNReal.ofReal q) μ)
    (hind : IndepFun (fun z : Ω × Ω => H z.1) (fun z => F z.2) γ)
    (hagree : ∀ z ∉ A, F z.1 = F z.2) :
    |(∫ ω, F ω * H ω ∂μ) - (∫ ω, F ω ∂μ) * (∫ ω, H ω ∂μ)| ≤
      2 * lpNorm F (ENNReal.ofReal q) μ * lpNorm H (ENNReal.ofReal q) μ *
        (γ.real A) ^ (1 - 2 / q) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  let r : ℝ := Real.conjExponent q
  have hqr : q.HolderConjugate r := Real.HolderConjugate.conjExponent hq1
  have hr_pos : 0 < r := hqr.symm.pos
  have hFmap₁ : MemLp F (ENNReal.ofReal q) (γ.map Prod.fst) := by rwa [hfirst]
  have hFmap₂ : MemLp F (ENNReal.ofReal q) (γ.map Prod.snd) := by rwa [hsecond]
  have hHmap₁ : MemLp H (ENNReal.ofReal q) (γ.map Prod.fst) := by rwa [hfirst]
  have hF₁ : MemLp (fun z : Ω × Ω => F z.1) (ENNReal.ofReal q) γ :=
    hFmap₁.comp_of_map measurable_fst.aemeasurable
  have hF₂ : MemLp (fun z : Ω × Ω => F z.2) (ENNReal.ofReal q) γ :=
    hFmap₂.comp_of_map measurable_snd.aemeasurable
  have hH₁ : MemLp (fun z : Ω × Ω => H z.1) (ENNReal.ofReal q) γ :=
    hHmap₁.comp_of_map measurable_fst.aemeasurable
  have hq_two : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hint₁ : Integrable (fun z : Ω × Ω => F z.1 * H z.1) γ :=
    (hF₁.mono_exponent hq_two).integrable_mul (hH₁.mono_exponent hq_two)
  have hint₂ : Integrable (fun z : Ω × Ω => F z.2 * H z.1) γ :=
    (hF₂.mono_exponent hq_two).integrable_mul (hH₁.mono_exponent hq_two)
  have hcross := CovarianceL4.coupled_mixed_integral_of_indep
    F H hF.1 hH.1 hfirst hsecond hind
  rw [CovarianceL4.integral_covariance_eq_coupled_difference
    F H hF.1 hH.1 hfirst hint₁ hint₂ hcross]
  let D : Ω × Ω → ℝ := fun z => F z.1 - F z.2
  let Y : Ω × Ω → ℝ := A.indicator (fun z => |H z.1|)
  have hD : MemLp D (ENNReal.ofReal q) γ := hF₁.sub hF₂
  have hr_le_q : r ≤ q := by
    have hqsub0 : 0 < q - 1 := by linarith
    change q / (q - 1) ≤ q
    exact (div_le_iff₀ hqsub0).2 (by nlinarith [mul_pos hq0 hqsub0])
  have hY : MemLp Y (ENNReal.ofReal r) γ :=
    (hH₁.mono_exponent (ENNReal.ofReal_le_ofReal hr_le_q)).norm.indicator hA
  have hpoint (z : Ω × Ω) :
      ‖(F z.1 - F z.2) * H z.1‖ = ‖D z‖ * ‖Y z‖ := by
    by_cases hz : z ∈ A
    · simp [D, Y, hz]
    · have hzero : D z = 0 := sub_eq_zero.mpr (hagree z hz)
      simp [D, Y, hz, hzero]
  have hleft : |∫ z, (F z.1 - F z.2) * H z.1 ∂γ| ≤
      ∫ z, ‖D z‖ * ‖Y z‖ ∂γ := by
    calc
      _ ≤ ∫ z, ‖(F z.1 - F z.2) * H z.1‖ ∂γ := abs_integral_le_integral_abs
      _ = ∫ z, ‖D z‖ * ‖Y z‖ ∂γ := integral_congr_ae (ae_of_all _ hpoint)
  have hholder := integral_mul_norm_le_Lp_mul_Lq hqr hD hY
  have hmain : |∫ z, (F z.1 - F z.2) * H z.1 ∂γ| ≤
      lpNorm D (ENNReal.ofReal q) γ * lpNorm Y (ENNReal.ofReal r) γ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top hD.1,
      lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
        ENNReal.ofReal_ne_top hY.1]
    simp only [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hr_pos.le]
    simpa only [one_div] using hleft.trans hholder
  have hDnorm : lpNorm D (ENNReal.ofReal q) γ ≤
      2 * lpNorm F (ENNReal.ofReal q) μ := by
    have htri := lpNorm_sub_le hF₁ (g := fun z : Ω × Ω => F z.2)
      (show 1 ≤ ENNReal.ofReal q by
        rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
        exact ENNReal.ofReal_le_ofReal (by linarith))
    have hfst : lpNorm (fun z : Ω × Ω => F z.1) (ENNReal.ofReal q) γ =
        lpNorm F (ENNReal.ofReal q) μ := by
      exact lpNorm_comp_of_map measurable_fst hfirst hq0 F hF
    have hsnd : lpNorm (fun z : Ω × Ω => F z.2) (ENNReal.ofReal q) γ =
        lpNorm F (ENNReal.ofReal q) μ := by
      exact lpNorm_comp_of_map measurable_snd hsecond hq0 F hF
    change lpNorm (fun z : Ω × Ω => F z.1 - F z.2) (ENNReal.ofReal q) γ ≤ _
    rw [hfst, hsnd] at htri
    exact htri.trans (by ring_nf; exact le_rfl)
  have hYnorm : lpNorm Y (ENNReal.ofReal r) γ ≤
      lpNorm H (ENNReal.ofReal q) μ * (γ.real A) ^ ((q - 2) / q) := by
    have hi := lpNorm_indicator_abs_le (fun z : Ω × Ω => H z.1) A hA hq hH₁
    have hfst : lpNorm (fun z : Ω × Ω => H z.1) (ENNReal.ofReal q) γ =
        lpNorm H (ENNReal.ofReal q) μ := by
      exact lpNorm_comp_of_map measurable_fst hfirst hq0 H hH
    change lpNorm (A.indicator (fun z : Ω × Ω => |H z.1|))
      (ENNReal.ofReal (Real.conjExponent q)) γ ≤ _
    rw [hfst] at hi
    exact hi
  have hmass : (q - 2) / q = 1 - 2 / q := by
    field_simp
  rw [← hmass]
  calc
    _ ≤ lpNorm D (ENNReal.ofReal q) γ * lpNorm Y (ENNReal.ofReal r) γ := hmain
    _ ≤ (2 * lpNorm F (ENNReal.ofReal q) μ) *
        (lpNorm H (ENNReal.ofReal q) μ * (γ.real A) ^ ((q - 2) / q)) := by
      exact mul_le_mul hDnorm hYnorm lpNorm_nonneg
        (mul_nonneg (by norm_num) lpNorm_nonneg)
    _ = 2 * lpNorm F (ENNReal.ofReal q) μ * lpNorm H (ENNReal.ofReal q) μ *
        (γ.real A) ^ ((q - 2) / q) := by ring

/-- Power-law form of `abs_covariance_le_of_whole_failure`, retaining exactly
`(r/t)^(alpha*(1-2/q))` after the two Hölder steps. -/
theorem abs_covariance_le_of_whole_failure_power
    {μ : Measure Ω} {γ : Measure (Ω × Ω)} [IsFiniteMeasure μ] [IsFiniteMeasure γ]
    (F H : Ω → ℝ) (A : Set (Ω × Ω)) (hA : MeasurableSet A)
    (hfirst : γ.map Prod.fst = μ) (hsecond : γ.map Prod.snd = μ)
    {q C ρ α : ℝ} (hq : 2 < q) (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hF : MemLp F (ENNReal.ofReal q) μ) (hH : MemLp H (ENNReal.ofReal q) μ)
    (hind : IndepFun (fun z : Ω × Ω => H z.1) (fun z => F z.2) γ)
    (hagree : ∀ z ∉ A, F z.1 = F z.2)
    (hmass : γ.real A ≤ C * ρ ^ α) :
    |(∫ ω, F ω * H ω ∂μ) - (∫ ω, F ω ∂μ) * (∫ ω, H ω ∂μ)| ≤
      2 * C ^ (1 - 2 / q) * lpNorm F (ENNReal.ofReal q) μ *
        lpNorm H (ENNReal.ofReal q) μ * ρ ^ (α * (1 - 2 / q)) := by
  have he : 0 ≤ 1 - 2 / q := by
    have hq0 : 0 < q := by linarith
    exact sub_nonneg.mpr ((div_le_one hq0).2 (by linarith))
  have hmain := abs_covariance_le_of_whole_failure F H A hA hfirst hsecond hq hF hH hind hagree
  have hpow : (γ.real A) ^ (1 - 2 / q) ≤ C ^ (1 - 2 / q) * ρ ^ (α * (1 - 2 / q)) := by
    calc
      _ ≤ (C * ρ ^ α) ^ (1 - 2 / q) :=
        Real.rpow_le_rpow measureReal_nonneg hmass he
      _ = C ^ (1 - 2 / q) * ρ ^ (α * (1 - 2 / q)) := by
        rw [Real.mul_rpow hC (Real.rpow_nonneg hρ _), ← Real.rpow_mul hρ]
  calc
    _ ≤ 2 * lpNorm F (ENNReal.ofReal q) μ * lpNorm H (ENNReal.ofReal q) μ *
        (γ.real A) ^ (1 - 2 / q) := hmain
    _ ≤ 2 * lpNorm F (ENNReal.ofReal q) μ * lpNorm H (ENNReal.ofReal q) μ *
        (C ^ (1 - 2 / q) * ρ ^ (α * (1 - 2 / q))) := by
      have hNF : 0 ≤ lpNorm F (ENNReal.ofReal q) μ := lpNorm_nonneg
      have hNH : 0 ≤ lpNorm H (ENNReal.ofReal q) μ := lpNorm_nonneg
      exact mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hNF) hNH)
    _ = 2 * C ^ (1 - 2 / q) * lpNorm F (ENNReal.ofReal q) μ *
        lpNorm H (ENNReal.ofReal q) μ * ρ ^ (α * (1 - 2 / q)) := by ring

/-- Disagreement anywhere in one finite set of colours. -/
def finiteColoringDisagreement (I : Finset Lattice) : Set (ProperColoring × ProperColoring) :=
  ⋃ x ∈ I, coloringDisagreementAt x

lemma measurableSet_finiteColoringDisagreement (I : Finset Lattice) :
    MeasurableSet (finiteColoringDisagreement I) := by
  classical
  apply Finset.measurableSet_biUnion
  intro x _hx
  exact measurableSet_coloringDisagreementAt x

lemma measurableSet_finiteArrowDisagreement (I : Finset (Axis × Lattice)) :
    MeasurableSet (finiteArrowDisagreement I) := by
  classical
  apply Finset.measurableSet_biUnion
  intro q _hq
  exact measurableSet_arrowDisagreementAt q

/-- Mapping a proper-colouring coupling to square ice bounds the whole arrow
box disagreement by the single disagreement event for all supporting colours.
No sum of coordinate probabilities is used. -/
theorem finiteArrowDisagreement_nativeColoring_le
    (D : StationaryModel) (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (S : Set Lattice) (rc : Lattice → ℝ)
    (c : NativeColoringExteriorCoupling μ S rc) (I : Finset (Axis × Lattice)) :
    ((nativeExteriorCouplingOfColoring D μ hμ S rc c).law :
      Measure (Environment × Environment)).real (finiteArrowDisagreement I) ≤
      (c.law : Measure (ProperColoring × ProperColoring)).real
        (finiteColoringDisagreement (I.biUnion arrowColorSupport)) := by
  classical
  let K : Finset Lattice := I.biUnion arrowColorSupport
  have hpre : environmentCouplingMap ⁻¹' finiteArrowDisagreement I ⊆
      finiteColoringDisagreement K := by
    intro z hz
    change environmentCouplingMap z ∈ ⋃ q ∈ I, arrowDisagreementAt q at hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨q, hq, hne⟩ := hz
    have hsub := preimage_arrowDisagreementAt_subset q hne
    change z ∈ ⋃ x ∈ K, coloringDisagreementAt x
    simp only [Set.mem_iUnion]
    rcases hsub with hx | hx
    · exact ⟨q.2, ⟨Finset.mem_biUnion.mpr ⟨q, hq, mem_arrowColorSupport_self q⟩, hx⟩⟩
    · exact ⟨q.2 - arrowPrevious q.1,
        ⟨Finset.mem_biUnion.mpr ⟨q, hq, mem_arrowColorSupport_previous q⟩, hx⟩⟩
  change (Measure.map environmentCouplingMap (c.law : Measure _)).real
    (finiteArrowDisagreement I) ≤ _
  rw [map_measureReal_apply measurable_environmentCouplingMap
    (measurableSet_finiteArrowDisagreement I)]
  exact measureReal_mono hpre (measure_ne_top _ _)

/-- Actual normalized cumulative-cell covariance from a full proper-colouring
coupling. The input rate is for one disagreement event over every colour
supporting the first cell. The exterior cell is represented on the retained
arrows, and both fields have exactly the intended common native marginal. -/
theorem normalizedCumulativeCell_signedCovariance_le_of_nativeColoring_whole
    (D : StationaryModel) (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) (x y : Lattice)
    (S : Set Lattice) (rc : Lattice → ℝ)
    (c : NativeColoringExteriorCoupling μ S rc)
    (hsep : ∀ z : Lattice,
      |(cellAnchor U θ y - z).1| ≤ 1 → |(cellAnchor U θ y - z).2| ≤ 1 →
      ∀ v ∈ arrowObservationBox z (max U.m U.n + 1 + 2 ^ Ncut + 1),
        v ∈ Set.univ \ arrowUnsupportedBy S)
    {q C r₀ t₀ α : ℝ} (hq : 2 < q) (hC : 0 ≤ C) (hr : 0 ≤ r₀ / t₀)
    (hrate : ∀ z : Lattice,
      |(cellAnchor U θ x - z).1| ≤ 1 → |(cellAnchor U θ x - z).2| ≤ 1 →
      (c.law : Measure (ProperColoring × ProperColoring)).real
        (finiteColoringDisagreement
          ((arrowObservationBox z (max U.m U.n + 1 + 2 ^ Ncut + 1)).biUnion
            arrowColorSupport)) ≤ C * (r₀ / t₀) ^ α) :
    (∫ ω, (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x ω -
          cumulativeCellObservableMean D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q) x) *
        (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y ω -
          cumulativeCellObservableMean D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q) y) ∂D.π) ≤
      2 * C ^ (1 - 2 / q) *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x)
          (ENNReal.ofReal q) D.π *
        lpNorm (normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y)
          (ENNReal.ofReal q) D.π * (r₀ / t₀) ^ (α * (1 - 2 / q)) := by
  classical
  let R : ℕ := max U.m U.n + 1 + 2 ^ Ncut + 1
  let Fval := normalizedUnitCellQuadratic U ν hν t Q
  obtain ⟨zx, hzx₁, hzx₂, hx⟩ := exists_cumulativeCellObservable_arrowBox
    D hfinite Ncut σ U θ Fval x
  obtain ⟨zy, hzy₁, hzy₂, hy⟩ := exists_cumulativeCellObservable_arrowBox
    D hfinite Ncut σ U θ Fval y
  let I : Finset (Axis × Lattice) := arrowObservationBox zx R
  let J : Finset (Axis × Lattice) := arrowObservationBox zy R
  let F : Environment → ℝ := normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q x
  let H : Environment → ℝ := normalizedCumulativeCellObservable D hfinite Ncut σ U θ ν hν t Q y
  have hFlocal : ∀ ω η : Environment,
      (∀ v ∈ I, arrow v.1 ω v.2 = arrow v.1 η v.2) → F ω = F η := by
    intro ω η hagree
    apply hx
    intro v hv₁ hv₂
    have hv : v + zx ∈ colorCube zx R := by
      apply mem_colorCube.mpr
      constructor
      · simpa [R] using hv₁
      · simpa [R] using hv₂
    have h0 := hagree (0, v + zx) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    have h1 := hagree (1, v + zx) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    exact ⟨h0, h1⟩
  have hGlocal : ∀ ω η : Environment,
      (∀ v ∈ J, arrow v.1 ω v.2 = arrow v.1 η v.2) → H ω = H η := by
    intro ω η hagree
    apply hy
    intro v hv₁ hv₂
    have hv : v + zy ∈ colorCube zy R := by
      apply mem_colorCube.mpr
      constructor
      · simpa [R] using hv₁
      · simpa [R] using hv₂
    have h0 := hagree (0, v + zy) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    have h1 := hagree (1, v + zy) ((Finset.mem_product).2 ⟨Finset.mem_univ _, hv⟩)
    exact ⟨h0, h1⟩
  have hJ : ∀ v ∈ J, v ∈ Set.univ \ arrowUnsupportedBy S := by
    intro v hv
    exact hsep zy hzy₁ hzy₂ v hv
  let He := exteriorArrowLocalObservable J (Set.univ \ arrowUnsupportedBy S) hJ H
  have hHe : Measurable He := measurable_exteriorArrowLocalObservable J _ hJ H
  have hHdef : ∀ ω, H ω = He (fun v : ↥(Set.univ \ arrowUnsupportedBy S) =>
      arrow v.1.1 ω v.1.2) := by
    intro ω
    exact (exteriorArrowLocalObservable_eq_of_local J _ hJ H hGlocal ω).symm
  have hFq : MemLp F (ENNReal.ofReal q) D.π :=
    memLp_normalizedUnitCellObservable D hfinite Ncut σ U θ ν hν t Q x _
  have hHq : MemLp H (ENNReal.ofReal q) D.π :=
    memLp_normalizedUnitCellObservable D hfinite Ncut σ U θ ν hν t Q y _
  have hFmeas : Measurable F := measurable_normalizedCumulativeCellObservable
    D hfinite Ncut σ U θ ν hν t Q x
  let nc := nativeExteriorCouplingOfColoring D μ hμ S rc c
  have hind : IndepFun (fun z : Environment × Environment => H z.1)
      (fun z => F z.2) (nc.law : Measure (Environment × Environment)) := by
    have hi := nc.independent.comp hHe hFmeas
    apply hi.congr
    · exact ae_of_all _ fun z => (hHdef z.1).symm
    · exact ae_of_all _ fun _ => rfl
  have hagree : ∀ z ∉ finiteArrowDisagreement I, F z.1 = F z.2 := by
    intro z hz
    apply hFlocal
    intro v hv
    by_contra hne
    apply hz
    change z ∈ ⋃ v ∈ I, arrowDisagreementAt v
    simp only [Set.mem_iUnion]
    exact ⟨v, ⟨hv, hne⟩⟩
  have hmass : (nc.law : Measure (Environment × Environment)).real
      (finiteArrowDisagreement I) ≤ C * (r₀ / t₀) ^ α := by
    calc
      _ ≤ (c.law : Measure (ProperColoring × ProperColoring)).real
          (finiteColoringDisagreement (I.biUnion arrowColorSupport)) :=
        finiteArrowDisagreement_nativeColoring_le D μ hμ S rc c I
      _ ≤ C * (r₀ / t₀) ^ α := hrate zx hzx₁ hzx₂
  have hmain := abs_covariance_le_of_whole_failure_power F H
    (finiteArrowDisagreement I) (measurableSet_finiteArrowDisagreement I)
    nc.map_fst nc.map_snd hq hC hr hFq hHq hind hagree hmass
  change (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ
      (normalizedUnitCellQuadratic U ν hν t Q) x ω -
      ∫ η, cumulativeCellObservable D hfinite Ncut σ U θ
        (normalizedUnitCellQuadratic U ν hν t Q) x η ∂D.π) *
    (cumulativeCellObservable D hfinite Ncut σ U θ
      (normalizedUnitCellQuadratic U ν hν t Q) y ω -
      ∫ η, cumulativeCellObservable D hfinite Ncut σ U θ
        (normalizedUnitCellQuadratic U ν hν t Q) y η ∂D.π) ∂D.π) ≤ _
  rw [integral_cumulativeCellObservable_centered_mul D hfinite Ncut σ U θ
    (normalizedUnitCellQuadratic U ν hν t Q) x y _ _ rfl rfl]
  exact (le_abs_self _).trans hmain

end
end SquareIce.RaySpinka.WholeRegionCovariance
