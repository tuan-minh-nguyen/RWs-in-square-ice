import SquareIce.SixVertexBetheTailExponential
import SquareIce.SixVertexBetheLogWeight

set_option autoImplicit false
set_option warningAsError true

/-!
# The quadratic continuum free-energy estimate at square ice

Using the exponential density comparison and the exact omitted-mass
identity, we prove the quadratic bound for the continuum integral in
arXiv:2012.11675v2, (22), (58), and (60), at square ice. The identification
with the finite-cylinder spectral expression is proved in
`SixVertexBetheSpectralLog` and used in `SixVertexBetheFreeEnergy`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SquareIce.SixVertexBethe

noncomputable section

theorem iceBethe_continuum_freeEnergy_quadratic {q : ℝ} (hq : 1 ≤ q) :
    let ℒ (x : ℝ) := (1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2)
    let s := Icc (-q) q
    let δ := 1 / 2 - iceBetheMass s
    let I := ∫ x : ℝ, Real.exp ((3 / 2) * |x|) * ℒ x
    let Δ := (∫ x : ℝ, (iceBetheDensity univ x).toReal * ℒ x) -
      ∫ x in s, (iceBetheDensity s x).toReal * ℒ x
    0 ≤ Δ ∧ Δ ≤ (216 / 7 + (3 / 2) * I) * δ ^ 2 := by
  let ℒ (x : ℝ) := (1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2)
  let s := Icc (-q) q
  let δ := 1 / 2 - iceBetheMass s
  let I := ∫ x : ℝ, Real.exp ((3 / 2) * |x|) * ℒ x
  let Δ := (∫ x : ℝ, (iceBetheDensity univ x).toReal * ℒ x) -
    ∫ x in s, (iceBetheDensity s x).toReal * ℒ x
  let T := (∫⁻ x in sᶜ, iceBetheDensity s x).toReal
  let A := (7 / 12) * Real.exp (-(3 / 2) * q) * T
  change 0 ≤ Δ ∧ Δ ≤ (216 / 7 + (3 / 2) * I) * δ ^ 2
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hL (x : ℝ) : 0 ≤ ℒ x :=
    mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hIfin : Integrable (fun x : ℝ => Real.exp ((3 / 2) * |x|) * ℒ x) :=
    integrable_exp_mul_iceBethe_logWeight
  have hI : 0 ≤ I := integral_nonneg (fun x => mul_nonneg (Real.exp_pos _).le (hL x))
  have hT₀ : 0 ≤ T := ENNReal.toReal_nonneg
  have hfinite (t : Set ℝ) : Integrable (fun x : ℝ => (iceBetheDensity t x).toReal * ℒ x) :=
    integrable_iceBetheDensity_mul_logWeight t
  have hpoint (x : ℝ) : (iceBetheDensity univ x).toReal ≤
      (iceBetheDensity s x).toReal + A * Real.exp ((3 / 2) * |x|) :=
    iceBetheDensity_univ_le_add_tail_exp q x
  have hcomparison : (∫ x : ℝ, (iceBetheDensity univ x).toReal * ℒ x) ≤
      (∫ x : ℝ, (iceBetheDensity s x).toReal * ℒ x) + A * I := by
    calc
      _ ≤ ∫ x : ℝ, (iceBetheDensity s x).toReal * ℒ x +
          A * (Real.exp ((3 / 2) * |x|) * ℒ x) := by
        apply integral_mono (hfinite univ) ((hfinite s).add (hIfin.const_mul A))
        intro x
        calc
          _ ≤ ((iceBetheDensity s x).toReal + A * Real.exp ((3 / 2) * |x|)) * ℒ x :=
            mul_le_mul_of_nonneg_right (hpoint x) (hL x)
          _ = _ := by simp only [Pi.add_apply]; ring
      _ = _ := by rw [integral_add (hfinite s) (hIfin.const_mul A), integral_const_mul]
  have houtside : (∫ x in sᶜ, (iceBetheDensity s x).toReal * ℒ x) ≤
      (12 * Real.exp (-(3 / 2) * q)) * T := by
    calc
      _ ≤ ∫ x in sᶜ, (12 * Real.exp (-(3 / 2) * q)) * (iceBetheDensity s x).toReal := by
        apply integral_mono_ae (hfinite s).integrableOn
          ((integrable_iceBetheDensity_toReal s).const_mul _).integrableOn
        filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
        have hxabs : q < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
        have hlog : ℒ x ≤ 12 * Real.exp (-(3 / 2) * q) := by
          apply (iceBethe_logWeight_le_exp (hq.trans hxabs.le)).trans
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.exp_le_exp.mpr (by linarith)
        calc
          _ ≤ (iceBetheDensity s x).toReal * (12 * Real.exp (-(3 / 2) * q)) :=
            mul_le_mul_of_nonneg_left hlog ENNReal.toReal_nonneg
          _ = _ := by ring
      _ = _ := by rw [integral_const_mul, integral_iceBetheDensity_toReal s sᶜ]
  have hsplit := integral_add_compl (show MeasurableSet s from measurableSet_Icc) (hfinite s)
  have hgap : Δ ≤ Real.exp (-(3 / 2) * q) * T * (12 + (7 / 12) * I) := by
    calc
      Δ ≤ ((∫ x : ℝ, (iceBetheDensity s x).toReal * ℒ x) -
          ∫ x in s, (iceBetheDensity s x).toReal * ℒ x) + A * I := by
        dsimp only [Δ]
        linarith only [hcomparison]
      _ = (∫ x in sᶜ, (iceBetheDensity s x).toReal * ℒ x) + A * I := by
        rw [← hsplit]
        ring
      _ ≤ (12 * Real.exp (-(3 / 2) * q)) * T + A * I := by gcongr
      _ = _ := by dsimp only [A]; ring
  have hmass : T = (2 / 3) * δ := iceBetheDensity_compl_mass_eq measurableSet_Icc
  have hexp : Real.exp (-(3 / 2) * q) ≤ (27 / 7) * δ := by
    have h := iceBetheMass_Icc_deficit_ge_exp hq₀
    change (7 / 27) * Real.exp (-(3 / 2) * q) ≤ δ at h
    linarith
  have hsmall : (∫ x in s, (iceBetheDensity s x).toReal * ℒ x) ≤
      ∫ x : ℝ, (iceBetheDensity univ x).toReal * ℒ x := by
    calc
      _ ≤ ∫ x in s, (iceBetheDensity univ x).toReal * ℒ x := by
        apply integral_mono (hfinite s).integrableOn (hfinite univ).integrableOn
        intro x
        exact mul_le_mul_of_nonneg_right
          (ENNReal.toReal_mono (iceBetheDensity_ne_top univ x)
            (iceBetheDensity_mono (subset_univ s) x)) (hL x)
      _ ≤ _ := setIntegral_le_integral (hfinite univ)
        (ae_of_all _ fun x => mul_nonneg ENNReal.toReal_nonneg (hL x))
  refine ⟨sub_nonneg.mpr hsmall, ?_⟩
  calc
    Δ ≤ Real.exp (-(3 / 2) * q) * T * (12 + (7 / 12) * I) := hgap
    _ ≤ ((27 / 7) * δ) * T * (12 + (7 / 12) * I) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hT₀) (by positivity)
    _ = (216 / 7 + (3 / 2) * I) * δ ^ 2 := by rw [hmass]; ring

def iceBetheContinuumFreeEnergy (s : Set ℝ) : ℝ :=
  ∫ x in s, (iceBetheDensity s x).toReal * iceBetheLogWeight x

theorem iceBetheContinuumFreeEnergy_nonneg (s : Set ℝ) :
    0 ≤ iceBetheContinuumFreeEnergy s :=
  integral_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg (iceBetheLogWeight_nonneg x)

theorem iceBetheContinuumFreeEnergy_le_univ (s : Set ℝ) :
    iceBetheContinuumFreeEnergy s ≤ iceBetheContinuumFreeEnergy univ := by
  unfold iceBetheContinuumFreeEnergy
  calc
    _ ≤ ∫ x in s, (iceBetheDensity univ x).toReal * iceBetheLogWeight x := by
      apply integral_mono (integrable_iceBetheDensity_mul_logWeight s).integrableOn
        (integrable_iceBetheDensity_mul_logWeight univ).integrableOn
      intro x
      exact mul_le_mul_of_nonneg_right
        (ENNReal.toReal_mono (iceBetheDensity_ne_top univ x)
          (iceBetheDensity_mono (subset_univ s) x)) (iceBetheLogWeight_nonneg x)
    _ ≤ _ := by
      simpa only [iceBetheLogWeight,Measure.restrict_univ] using setIntegral_le_integral
        (integrable_iceBetheDensity_mul_logWeight univ)
        (ae_of_all _ fun x => mul_nonneg ENNReal.toReal_nonneg (iceBetheLogWeight_nonneg x))

def iceBetheQuadraticConstant : ℝ :=
  216/7 + (3/2)*(∫ x : ℝ, Real.exp ((3/2)*|x|)*iceBetheLogWeight x) +
    iceBetheContinuumFreeEnergy univ / ((7/27)*Real.exp (-(3/2)))^2

theorem iceBetheQuadraticConstant_pos : 0 < iceBetheQuadraticConstant := by
  have hF := iceBetheContinuumFreeEnergy_nonneg univ
  have hI : 0 ≤ ∫ x : ℝ, Real.exp ((3/2)*|x|)*iceBetheLogWeight x :=
    integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (iceBetheLogWeight_nonneg x)
  unfold iceBetheQuadraticConstant
  positivity

theorem iceBethe_continuum_freeEnergy_quadratic_all {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ iceBetheContinuumFreeEnergy univ - iceBetheContinuumFreeEnergy (Icc (-q) q) ∧
    iceBetheContinuumFreeEnergy univ - iceBetheContinuumFreeEnergy (Icc (-q) q) ≤
      iceBetheQuadraticConstant * (1/2 - iceBetheMass (Icc (-q) q))^2 := by
  let b : ℝ := (7/27)*Real.exp (-(3/2))
  let d : ℝ := 1/2 - iceBetheMass (Icc (-q) q)
  let I := ∫ x : ℝ, Real.exp ((3/2)*|x|)*iceBetheLogWeight x
  have hb : 0 < b := by dsimp [b]; positivity
  have hF := iceBetheContinuumFreeEnergy_nonneg univ
  have hI : 0 ≤ I := integral_nonneg fun x =>
    mul_nonneg (Real.exp_pos _).le (iceBetheLogWeight_nonneg x)
  have hC : iceBetheQuadraticConstant = 216/7+(3/2)*I+iceBetheContinuumFreeEnergy univ/b^2 := rfl
  refine ⟨sub_nonneg.mpr (iceBetheContinuumFreeEnergy_le_univ _),?_⟩
  change _ ≤ iceBetheQuadraticConstant*d^2
  by_cases hq' : 1 ≤ q
  · have hh := (iceBethe_continuum_freeEnergy_quadratic hq').2
    change _ ≤ (216/7+(3/2)*I)*d^2 at hh
    have hh' : iceBetheContinuumFreeEnergy univ-iceBetheContinuumFreeEnergy (Icc (-q) q) ≤
        (216/7+(3/2)*I)*d^2 := by
      simpa only [iceBetheContinuumFreeEnergy,iceBetheLogWeight,Measure.restrict_univ] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right (by rw [hC]; exact le_add_of_nonneg_right (div_nonneg hF (sq_nonneg b))) (sq_nonneg d))
  · have hd : b ≤ d := calc
      b ≤ (7/27)*Real.exp (-(3/2)*q) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        linarith
      _ ≤ d := iceBetheMass_Icc_deficit_ge_exp hq
    have hd' : b^2 ≤ d^2 := by nlinarith
    calc
      _ ≤ iceBetheContinuumFreeEnergy univ := sub_le_self _ (iceBetheContinuumFreeEnergy_nonneg _)
      _ = (iceBetheContinuumFreeEnergy univ/b^2)*b^2 := by field_simp
      _ ≤ (iceBetheContinuumFreeEnergy univ/b^2)*d^2 :=
        mul_le_mul_of_nonneg_left hd' (div_nonneg hF (sq_nonneg b))
      _ ≤ iceBetheQuadraticConstant*d^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg d)
        rw [hC]
        linarith

end

end SquareIce.SixVertexBethe
