import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true

/-!
# The driving coefficient of the square-ice Bethe equation

We specialize the continuum equation in Duminil-Copin, Kozlowski, Krachun,
Manolescu and Tikhonovskaia, arXiv:2012.11675v2, Appendix A, to
`a = b = c = 1`, with `ζ = 2π/3`.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace SquareIce.SixVertexBethe

noncomputable section

/-- The positive driving coefficient at square ice. -/
def iceBetheWeight (x : ℝ) : ℝ :=
  Real.sqrt 3 / (Real.pi * (1 + 2 * Real.cosh (2 * x)))

theorem iceBetheWeight_pos (x : ℝ) : 0 < iceBetheWeight x := by
  unfold iceBetheWeight
  positivity

theorem iceBetheWeight_le_one (x : ℝ) : iceBetheWeight x ≤ 1 := by
  unfold iceBetheWeight
  refine (div_le_one (by positivity)).2 ?_
  have hs : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hc := Real.one_le_cosh (2 * x)
  have hp := Real.two_le_pi
  nlinarith

theorem iceBetheWeight_neg (x : ℝ) : iceBetheWeight (-x) = iceBetheWeight x := by
  simp [iceBetheWeight, mul_neg]

theorem continuous_iceBetheWeight : Continuous iceBetheWeight := by
  unfold iceBetheWeight
  apply Continuous.div continuous_const (by fun_prop)
  intro x
  exact (by positivity : (0 : ℝ) < Real.pi * (1 + 2 * Real.cosh (2 * x))).ne'

/-- The normalized odd driving phase in the finite square-ice Bethe equations. -/
def iceBethePhase (x : ℝ) : ℝ :=
  Real.arctan (Real.tanh x / Real.sqrt 3) / Real.pi

theorem hasDerivAt_iceBethePhase (x : ℝ) :
    HasDerivAt iceBethePhase (iceBetheWeight x) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  have h := (((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc).div_const
    (Real.sqrt 3)).arctan.div_const Real.pi
  simp only [Pi.div_apply, ← pow_two, Real.cosh_sq_sub_sinh_sq] at h
  unfold iceBethePhase
  simp only [Real.tanh_eq_sinh_div_cosh]
  convert! h using 1
  unfold iceBetheWeight
  rw [Real.cosh_two_mul]
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hbot : Tendsto (fun x : ℝ => (-2 : ℝ) * x) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by norm_num)
  have hsmall : Tendsto (fun x : ℝ => Real.exp (-(2 * x))) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp hbot
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim := (hone.sub hsmall).div (hone.add hsmall)
    (by norm_num : (1 : ℝ) + 0 ≠ 0)
  convert! hlim using 1
  · ext x
    rw [Real.tanh_eq]
    change (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) =
      (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x)))
    have he := Real.exp_pos x
    have hexp : Real.exp (-(x * 2)) * Real.exp x = Real.exp (-x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    field_simp
    nlinarith only [hexp]
  · norm_num

theorem tendsto_iceBethePhase_atTop :
    Tendsto iceBethePhase atTop (𝓝 (1 / 6)) := by
  have h := (Real.continuous_arctan.tendsto _).comp
    (tendsto_tanh_atTop.div_const (Real.sqrt 3))
  have h' := h.div_const Real.pi
  have hnum : Real.pi / 6 / Real.pi = (1 / 6 : ℝ) := by field_simp
  unfold iceBethePhase
  simpa only [Function.comp_def, one_div, Real.arctan_inv_sqrt_three, hnum] using h'

theorem integrable_iceBetheWeight : Integrable iceBetheWeight := by
  have hpos : IntegrableOn iceBetheWeight (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hasDerivAt_iceBethePhase x)
      (fun x _ => (iceBetheWeight_pos x).le) tendsto_iceBethePhase_atTop
  have hneg : IntegrableOn iceBetheWeight (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let e : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [e.integrableOn_map_iff]
    simp only [Function.comp_def, iceBetheWeight_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hpos
  exact (integrableOn_univ.mp (Iic_union_Ioi (a := (0 : ℝ)) ▸ hneg.union hpos))

theorem integral_iceBetheWeight : ∫ x, iceBetheWeight x = 1 / 3 := by
  have hpos : ∫ x in Ioi 0, iceBetheWeight x = 1 / 6 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
      (fun x _ => hasDerivAt_iceBethePhase x)
      (fun x _ => (iceBetheWeight_pos x).le) tendsto_iceBethePhase_atTop
    simpa [iceBethePhase] using h
  have hneg : ∫ x in Iic 0, iceBetheWeight x = 1 / 6 := by
    have h := integral_comp_neg_Iic (f := iceBetheWeight) (c := 0)
    simp only [neg_zero, iceBetheWeight_neg] at h
    exact h.trans hpos
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      integrable_iceBetheWeight.integrableOn integrable_iceBetheWeight.integrableOn,
    hneg, hpos]
  norm_num

end

end SquareIce.SixVertexBethe
