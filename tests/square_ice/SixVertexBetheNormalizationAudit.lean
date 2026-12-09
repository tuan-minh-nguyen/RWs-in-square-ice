import SquareIce.SixVertexBetheQuadratic

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set
open scoped ENNReal
open SquareIce.SixVertexBethe

example : (∫⁻ x, iceBetheDensity univ x) = ENNReal.ofReal (1 / 2) :=
  lintegral_iceBetheDensity_univ

example (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ x in sᶜ, iceBetheDensity s x).toReal = (2 / 3) * (1 / 2 - iceBetheMass s) :=
  iceBetheDensity_compl_mass_eq hs

example (m : ℝ) (hm : 0 ≤ m) (hm' : m < 1 / 2) :
    ∃! q : ℝ, 0 ≤ q ∧ iceBetheMass (Icc (-q) q) = m :=
  existsUnique_iceBetheMass_Icc_eq hm hm'


example : (∫ x : ℝ, iceBetheWeight x * Real.exp ((3 / 2) * x)) = 1 :=
  integral_iceBetheWeight_mul_exp

example : Integrable (fun x : ℝ => Real.exp ((3 / 2) * |x|) *
    ((1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2))) :=
  integrable_exp_mul_iceBethe_logWeight


example (q : ℝ) (hq : 1 ≤ q) :
    let ℒ (x : ℝ) := (1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2)
    let s := Icc (-q) q
    let δ := 1 / 2 - iceBetheMass s
    let I := ∫ x : ℝ, Real.exp ((3 / 2) * |x|) * ℒ x
    let Δ := (∫ x : ℝ, (iceBetheDensity univ x).toReal * ℒ x) -
      ∫ x in s, (iceBetheDensity s x).toReal * ℒ x
    0 ≤ Δ ∧ Δ ≤ (216 / 7 + (3 / 2) * I) * δ ^ 2 :=
  iceBethe_continuum_freeEnergy_quadratic hq

#print axioms SquareIce.SixVertexBethe.iceBetheDrive_le_mul_of_abs_sub_le_one
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_le_mul_of_abs_sub_le_one
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_univ_le_of_mem_compl_Icc
#print axioms SquareIce.SixVertexBethe.convolution_indicator_apply
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_le_add_sdiff
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_univ_le_add_compl
#print axioms SquareIce.SixVertexBethe.integrable_iceBetheWeight_mul_cosh
#print axioms SquareIce.SixVertexBethe.integral_iceBetheWeight_mul_cosh
#print axioms SquareIce.SixVertexBethe.integrable_iceBetheWeight_mul_exp
#print axioms SquareIce.SixVertexBethe.integral_iceBetheWeight_mul_exp
#print axioms SquareIce.SixVertexBethe.iceBetheDrive
#print axioms SquareIce.SixVertexBethe.measurable_iceBetheDrive
#print axioms SquareIce.SixVertexBethe.iceBetheDrive_neg
#print axioms SquareIce.SixVertexBethe.lintegral_iceBetheDrive
#print axioms SquareIce.SixVertexBethe.iceBetheDrive_le_one
#print axioms SquareIce.SixVertexBethe.iceBetheOperator
#print axioms SquareIce.SixVertexBethe.measurable_iceBetheOperator
#print axioms SquareIce.SixVertexBethe.iceBetheOperator_mono
#print axioms SquareIce.SixVertexBethe.iceBetheOperator_univ
#print axioms SquareIce.SixVertexBethe.iceBetheTerm
#print axioms SquareIce.SixVertexBethe.measurable_iceBetheTerm
#print axioms SquareIce.SixVertexBethe.iceBetheDensity
#print axioms SquareIce.SixVertexBethe.measurable_iceBetheDensity
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_eq
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_mono
#print axioms SquareIce.SixVertexBethe.iceBetheDrive_le_density
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_le
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_ne_top
#print axioms SquareIce.SixVertexBethe.lintegral_iceBetheDensity_univ
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_le_of_supersolution
#print axioms SquareIce.SixVertexBethe.lintegral_iceBetheConvolution
#print axioms SquareIce.SixVertexBethe.setLIntegral_iceBetheDensity_ne_top
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_univ_exponential_upper
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_univ_exponential_lower
#print axioms SquareIce.SixVertexBethe.iceBetheWeight_add_bounds
#print axioms SquareIce.SixVertexBethe.integrableOn_iceBethe_exponential_defect
#print axioms SquareIce.SixVertexBethe.integral_iceBethe_exponential_defect
#print axioms SquareIce.SixVertexBethe.iceBetheExponentialDefect
#print axioms SquareIce.SixVertexBethe.integrableOn_iceBetheExponentialDefect
#print axioms SquareIce.SixVertexBethe.iceBetheExponentialDefect_bounds
#print axioms SquareIce.SixVertexBethe.integrable_iceBetheWeight_mul_exp_abs
#print axioms SquareIce.SixVertexBethe.integral_iceBetheWeight_mul_exp_abs
#print axioms SquareIce.SixVertexBethe.intervalIntegrable_iceBethe_logWeight
#print axioms SquareIce.SixVertexBethe.integrable_iceBethe_logWeight
#print axioms SquareIce.SixVertexBethe.integrable_iceBetheDensity_mul_logWeight
#print axioms SquareIce.SixVertexBethe.integrable_exp_mul_iceBethe_logWeight
#print axioms SquareIce.SixVertexBethe.iceBethe_logWeight_le_exp
#print axioms SquareIce.SixVertexBethe.iceBetheMass
#print axioms SquareIce.SixVertexBethe.iceBetheMass_univ
#print axioms SquareIce.SixVertexBethe.iceBetheMass_mono
#print axioms SquareIce.SixVertexBethe.continuous_iceBetheMass_Icc
#print axioms SquareIce.SixVertexBethe.iceBetheMass_Icc_lt_half
#print axioms SquareIce.SixVertexBethe.exists_iceBetheMass_Icc_eq
#print axioms SquareIce.SixVertexBethe.lintegral_iceBetheOperator
#print axioms SquareIce.SixVertexBethe.lintegral_iceBetheDensity
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_compl_mass_eq
#print axioms SquareIce.SixVertexBethe.strictMonoOn_iceBetheMass_Icc
#print axioms SquareIce.SixVertexBethe.existsUnique_iceBetheMass_Icc_eq
#print axioms SquareIce.SixVertexBethe.iceBethe_continuum_freeEnergy_quadratic
#print axioms SquareIce.SixVertexBethe.integrable_iceBetheDensity_toReal
#print axioms SquareIce.SixVertexBethe.integral_iceBetheDensity_toReal
#print axioms SquareIce.SixVertexBethe.iceBetheMass_Icc_deficit_ge_exp
#print axioms SquareIce.SixVertexBethe.iceBetheDensity_univ_le_add_tail_exp
#print axioms SquareIce.SixVertexBethe.iceBetheWeight
#print axioms SquareIce.SixVertexBethe.iceBetheWeight_pos
#print axioms SquareIce.SixVertexBethe.iceBetheWeight_neg
#print axioms SquareIce.SixVertexBethe.continuous_iceBetheWeight
#print axioms SquareIce.SixVertexBethe.integrable_iceBetheWeight
#print axioms SquareIce.SixVertexBethe.integral_iceBetheWeight
