import SquareIce.SixVertex.Bethe.DensityExponential
import SquareIce.SixVertex.Bethe.Normalization

set_option autoImplicit false
set_option warningAsError true

/-!
# Exponential comparison with the Bethe mass deficit

We compare the missing mass on a finite interval with the critical
exponential and bound the difference of the two continuum densities.
These are steps in the square-ice continuum free-energy estimate for
Proposition 3.4, starting from arXiv:2012.11675v2, (15)--(16).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SquareIce.SixVertexBethe

noncomputable section

theorem integrable_iceBetheDensity_toReal (s : Set ℝ) :
    Integrable (fun x => (iceBetheDensity s x).toReal) := by
  apply integrable_toReal_of_lintegral_ne_top (measurable_iceBetheDensity s).aemeasurable
  simpa only [Measure.restrict_univ] using setLIntegral_iceBetheDensity_ne_top s univ

theorem integral_iceBetheDensity_toReal (s t : Set ℝ) :
    (∫ x in t, (iceBetheDensity s x).toReal) = (∫⁻ x in t, iceBetheDensity s x).toReal :=
  integral_toReal (measurable_iceBetheDensity s).aemeasurable
    (ae_of_all _ fun x => (iceBetheDensity_ne_top s x).lt_top)

private theorem integral_exp_abs_compl_Icc {q : ℝ} (hq : 0 ≤ q) :
    (∫ x : ℝ in (Icc (-q) q)ᶜ, Real.exp (-(3 / 2) * |x|)) =
      (4 / 3) * Real.exp (-(3 / 2) * q) := by
  let g (x : ℝ) := Real.exp (-(3 / 2) * |x|)
  have hpos : IntegrableOn g (Ioi q) := by
    apply (integrableOn_exp_mul_Ioi (a := -(3 / 2)) (by norm_num) q).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [g, abs_of_nonneg (hq.trans hx.le)]
  have hneg : IntegrableOn g (Iio (-q)) := by
    simpa only [g, abs_neg, neg_Ioi] using hpos.comp_neg
  have hright : (∫ x in Ioi q, g x) = (2 / 3) * Real.exp (-(3 / 2) * q) := by
    calc
      _ = ∫ x : ℝ in Ioi q, Real.exp (-(3 / 2) * x) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp only [g, abs_of_nonneg (hq.trans hx.le)]
      _ = _ := by
        rw [integral_exp_mul_Ioi (a := -(3 / 2)) (by norm_num) q]
        ring
  have hleft : (∫ x in Iio (-q), g x) = (2 / 3) * Real.exp (-(3 / 2) * q) := by
    have h := integral_comp_neg_Ioi (f := g) q
    simp only [g, abs_neg] at h
    rw [integral_Iic_eq_integral_Iio] at h
    exact h.symm.trans hright
  have hsets : (Icc (-q) q)ᶜ = Iio (-q) ∪ Ioi q := by
    ext x
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]
    constructor
    · intro h
      by_cases hx : x < -q
      · exact Or.inl hx
      · exact Or.inr (lt_of_not_ge fun hx' => h ⟨le_of_not_gt hx, hx'⟩)
    · intro h hx
      exact h.elim (fun h => h.not_ge hx.1) (fun h => h.not_ge hx.2)
  have hdisj : Disjoint (Iio (-q)) (Ioi q) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hx' : x < -q := hx
    have hy' : q < x := hy
    linarith
  change (∫ x in (Icc (-q) q)ᶜ, g x) = _
  rw [hsets, setIntegral_union hdisj measurableSet_Ioi hneg hpos, hleft, hright]
  ring

theorem iceBetheMass_Icc_deficit_ge_exp {q : ℝ} (hq : 0 ≤ q) :
    (7 / 27) * Real.exp (-(3 / 2) * q) ≤ 1 / 2 - iceBetheMass (Icc (-q) q) := by
  let s := Icc (-q) q
  have hg : Integrable (fun x : ℝ => Real.exp (-(3 / 2) * |x|)) := by
    apply ((integrable_iceBetheDensity_toReal univ).const_mul (36 / 7)).mono' (by fun_prop)
    apply ae_of_all
    intro x
    change ‖Real.exp (-(3 / 2) * |x|)‖ ≤ (36 / 7) * (iceBetheDensity univ x).toReal
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h := iceBetheDensity_univ_exponential_lower x
    linarith
  have hlow : (∫ x : ℝ in sᶜ, (7 / 36) * Real.exp (-(3 / 2) * |x|)) ≤
      ∫ x in sᶜ, (iceBetheDensity univ x).toReal :=
    integral_mono (hg.const_mul (7 / 36)).integrableOn
      (integrable_iceBetheDensity_toReal univ).integrableOn iceBetheDensity_univ_exponential_lower
  rw [integral_const_mul, integral_exp_abs_compl_Icc hq,
    integral_iceBetheDensity_toReal univ sᶜ] at hlow
  have hmass : iceBetheMass s ≤ (∫⁻ x in s, iceBetheDensity univ x).toReal :=
    ENNReal.toReal_mono (setLIntegral_iceBetheDensity_ne_top univ s)
      (lintegral_mono (iceBetheDensity_mono (subset_univ s)))
  have hsplit := congrArg ENNReal.toReal
    (lintegral_add_compl (μ := volume) (iceBetheDensity univ)
      (show MeasurableSet s from measurableSet_Icc))
  rw [lintegral_iceBetheDensity_univ,
    ENNReal.toReal_add (setLIntegral_iceBetheDensity_ne_top univ s)
      (setLIntegral_iceBetheDensity_ne_top univ sᶜ), ENNReal.toReal_ofReal (by norm_num)] at hsplit
  change _ ≤ 1 / 2 - iceBetheMass s
  linarith

theorem iceBetheDensity_univ_le_add_tail_exp (q x : ℝ) :
    let s := Icc (-q) q
    (iceBetheDensity univ x).toReal ≤ (iceBetheDensity s x).toReal +
      ((7 / 12) * Real.exp (-(3 / 2) * q) * (∫⁻ z in sᶜ, iceBetheDensity s z).toReal) *
        Real.exp ((3 / 2) * |x|) := by
  let s := Icc (-q) q
  let K := (7 / 12) * Real.exp (-(3 / 2) * q) * Real.exp ((3 / 2) * |x|)
  let T := ∫⁻ z in sᶜ, iceBetheDensity s z
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hρ (z : ℝ) (hz : z ∈ sᶜ) : iceBetheDensity univ (-z + x) ≤ ENNReal.ofReal K := by
    have hzabs : q < |z| := lt_of_not_ge fun h => hz (abs_le.mp h)
    have heq : |-z + x| = |z - x| := by rw [show -z + x = -(z - x) by ring, abs_neg]
    have htri : |z| ≤ |z - x| + |x| := by simpa only [sub_add_cancel] using abs_add_le (z - x) x
    have hexp : Real.exp (-(3 / 2) * |-z + x|) ≤
        Real.exp (-(3 / 2) * q) * Real.exp ((3 / 2) * |x|) := by
      rw [← Real.exp_add, Real.exp_le_exp, heq]
      linarith
    have h := ENNReal.ofReal_le_ofReal (iceBetheDensity_univ_exponential_upper (-z + x))
    rw [ENNReal.ofReal_toReal (iceBetheDensity_ne_top univ (-z + x))] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [K]
    nlinarith
  have hconv : (sᶜ.indicator (iceBetheDensity s) ⋆ₗ iceBetheDensity univ) x ≤ T * ENNReal.ofReal K := by
    rw [convolution_indicator_apply measurableSet_Icc.compl]
    calc
      _ ≤ ∫⁻ z in sᶜ, iceBetheDensity s z * ENNReal.ofReal K :=
        setLIntegral_mono' measurableSet_Icc.compl fun z hz => mul_le_mul_right (hρ z hz) _
      _ = _ := lintegral_mul_const _ (measurable_iceBetheDensity s)
  have hfull : iceBetheDensity univ x ≤ iceBetheDensity s x + T * ENNReal.ofReal K := by
    apply (iceBetheDensity_univ_le_add_compl measurableSet_Icc x).trans
    exact add_le_add_right hconv _
  have hprod : T * ENNReal.ofReal K ≠ ∞ :=
    ENNReal.mul_ne_top (setLIntegral_iceBetheDensity_ne_top s sᶜ) ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨iceBetheDensity_ne_top s x, hprod⟩) hfull
  rw [ENNReal.toReal_add (iceBetheDensity_ne_top s x) hprod, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hK] at h
  change (iceBetheDensity univ x).toReal ≤ (iceBetheDensity s x).toReal + _
  dsimp only [K] at h
  nlinarith only [h]

end

end SquareIce.SixVertexBethe
