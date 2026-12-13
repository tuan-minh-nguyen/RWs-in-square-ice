import SquareIce.SixVertex.Bethe.Weight

set_option autoImplicit false
set_option warningAsError true

/-!
# The critical exponential moment of the square-ice driving coefficient

We prove the exact hyperbolic-cosine moment at exponent `3/2` directly
from the driving coefficient in arXiv:2012.11675v2, Appendix A.
This is an input to the exponential bounds in the continuum free-energy
argument for Proposition 3.4.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace SquareIce.SixVertexBethe

noncomputable section

private def criticalPrimitive (x : ℝ) : ℝ :=
  Real.arctan (2 * Real.sinh (x / 2) / Real.sqrt 3) / Real.pi

private theorem cosh_half_identity (x : ℝ) :
    Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
  have h := Real.cosh_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  nlinarith [Real.cosh_sq_sub_sinh_sq (x / 2)]

private theorem drive_denominator_identity (x : ℝ) :
    1 + 2 * Real.cosh (2 * x) =
      (1 + 4 * Real.sinh (x / 2) ^ 2) * (3 + 4 * Real.sinh (x / 2) ^ 2) := by
  calc
    _ = 4 * Real.cosh x ^ 2 - 1 := by
      rw [Real.cosh_two_mul]
      nlinarith [Real.cosh_sq_sub_sinh_sq x]
    _ = _ := by rw [cosh_half_identity]; ring

private theorem critical_cosh_identity (x : ℝ) :
    Real.cosh ((3 / 2) * x) =
      Real.cosh (x / 2) * (1 + 4 * Real.sinh (x / 2) ^ 2) := by
  rw [show (3 / 2 : ℝ) * x = 3 * (x / 2) by ring, Real.cosh_three_mul]
  have h := congrArg (fun y : ℝ => Real.cosh (x / 2) * y)
    (Real.cosh_sq_sub_sinh_sq (x / 2))
  nlinarith only [h]

private theorem hasDerivAt_criticalPrimitive (x : ℝ) :
    HasDerivAt criticalPrimitive (iceBetheWeight x * Real.cosh ((3 / 2) * x)) x := by
  have h := ((((Real.hasDerivAt_sinh (x / 2)).comp x
    ((hasDerivAt_id x).div_const 2)).const_mul 2).div_const (Real.sqrt 3)).arctan.div_const Real.pi
  simp only [Function.comp_def, id_eq] at h
  unfold criticalPrimitive
  convert! h using 1
  unfold iceBetheWeight
  rw [drive_denominator_identity, critical_cosh_identity]
  have h₁ : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  have h₂ : 1 + 4 * Real.sinh (x / 2) ^ 2 ≠ 0 := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem tendsto_criticalPrimitive_atTop :
    Tendsto criticalPrimitive atTop (𝓝 (1 / 2)) := by
  have hsinh : Tendsto Real.sinh atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact Real.self_le_sinh_iff.mpr hx
  have hhalf : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 tendsto_id
  have harg : Tendsto (fun x : ℝ => 2 * Real.sinh (x / 2) / Real.sqrt 3) atTop atTop := by
    simpa only [Function.comp_def] using
      (tendsto_div_const_atTop_of_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))).2
        ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 (hsinh.comp hhalf))
  have h := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp harg).div_const Real.pi
  have hconst : Real.pi / 2 / Real.pi = (1 / 2 : ℝ) := by field_simp
  unfold criticalPrimitive
  simpa only [Function.comp_def, hconst] using h

theorem integrable_iceBetheWeight_mul_cosh :
    Integrable (fun x : ℝ => iceBetheWeight x * Real.cosh ((3 / 2) * x)) := by
  have hpos : IntegrableOn (fun x : ℝ => iceBetheWeight x * Real.cosh ((3 / 2) * x)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hasDerivAt_criticalPrimitive x)
      (fun x _ => by positivity [iceBetheWeight_pos x]) tendsto_criticalPrimitive_atTop
  have hneg : IntegrableOn (fun x : ℝ => iceBetheWeight x * Real.cosh ((3 / 2) * x)) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let e : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [e.integrableOn_map_iff]
    simp only [Function.comp_def, iceBetheWeight_neg, mul_neg, Real.cosh_neg,
      neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hpos
  exact integrableOn_univ.mp (Iic_union_Ioi (a := (0 : ℝ)) ▸ hneg.union hpos)

theorem integral_iceBetheWeight_mul_cosh :
    (∫ x : ℝ, iceBetheWeight x * Real.cosh ((3 / 2) * x)) = 1 := by
  have hpos : (∫ x : ℝ in Ioi 0, iceBetheWeight x * Real.cosh ((3 / 2) * x)) = 1 / 2 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
      (fun x _ => hasDerivAt_criticalPrimitive x)
      (fun x _ => by positivity [iceBetheWeight_pos x]) tendsto_criticalPrimitive_atTop
    simpa [criticalPrimitive] using h
  have hneg : (∫ x : ℝ in Iic 0, iceBetheWeight x * Real.cosh ((3 / 2) * x)) = 1 / 2 := by
    have h := integral_comp_neg_Iic (c := 0)
      (f := fun x : ℝ => iceBetheWeight x * Real.cosh ((3 / 2) * x))
    simp only [neg_zero, iceBetheWeight_neg, mul_neg, Real.cosh_neg] at h
    exact h.trans hpos
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      integrable_iceBetheWeight_mul_cosh.integrableOn integrable_iceBetheWeight_mul_cosh.integrableOn,
    hneg, hpos]
  norm_num

theorem integrable_iceBetheWeight_mul_exp :
    Integrable (fun x : ℝ => iceBetheWeight x * Real.exp ((3 / 2) * x)) := by
  apply (integrable_iceBetheWeight_mul_cosh.const_mul 2).mono'
    (continuous_iceBetheWeight.mul (by fun_prop)).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖iceBetheWeight x * Real.exp ((3 / 2) * x)‖ ≤
    2 * (iceBetheWeight x * Real.cosh ((3 / 2) * x))
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (iceBetheWeight_pos x).le (Real.exp_pos _).le)]
  have h : Real.exp ((3 / 2) * x) ≤ 2 * Real.cosh ((3 / 2) * x) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-((3 / 2) * x))]
  calc
    _ ≤ iceBetheWeight x * (2 * Real.cosh ((3 / 2) * x)) :=
      mul_le_mul_of_nonneg_left h (iceBetheWeight_pos x).le
    _ = _ := by ring

theorem integral_iceBetheWeight_mul_exp :
    (∫ x : ℝ, iceBetheWeight x * Real.exp ((3 / 2) * x)) = 1 := by
  have hneg : Integrable (fun x : ℝ => iceBetheWeight x * Real.exp (-((3 / 2) * x))) := by
    simpa only [iceBetheWeight_neg, mul_neg] using integrable_iceBetheWeight_mul_exp.comp_neg
  have hsym : (∫ x : ℝ, iceBetheWeight x * Real.exp (-((3 / 2) * x))) =
      ∫ x : ℝ, iceBetheWeight x * Real.exp ((3 / 2) * x) := by
    simpa only [iceBetheWeight_neg, mul_neg] using
      (integral_neg_eq_self (fun x : ℝ => iceBetheWeight x * Real.exp ((3 / 2) * x)) volume)
  have hsplit : (∫ x : ℝ, iceBetheWeight x * Real.cosh ((3 / 2) * x)) =
      (1 / 2) * ((∫ x : ℝ, iceBetheWeight x * Real.exp ((3 / 2) * x)) +
        ∫ x : ℝ, iceBetheWeight x * Real.exp (-((3 / 2) * x))) := by
    calc
      _ = ∫ x : ℝ, (1 / 2) * (iceBetheWeight x * Real.exp ((3 / 2) * x) +
          iceBetheWeight x * Real.exp (-((3 / 2) * x))) := by
        apply integral_congr_ae
        apply ae_of_all
        intro x
        dsimp only
        rw [Real.cosh_eq]
        ring
      _ = _ := by
        rw [integral_const_mul, integral_add integrable_iceBetheWeight_mul_exp hneg]
  rw [integral_iceBetheWeight_mul_cosh, hsym] at hsplit
  linarith

end

end SquareIce.SixVertexBethe
