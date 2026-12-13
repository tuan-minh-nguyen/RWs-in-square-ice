import SquareIce.SixVertex.Bethe.Mass

set_option autoImplicit false
set_option warningAsError true

/-!
# Normalization of the square-ice continuum Bethe equation

We prove the exact relation between the mass deficit and the mass outside
the rapidity interval, and uniqueness of the cutoff with prescribed mass.
The source equation and normalization are arXiv:2012.11675v2, (15)--(16).
These are continuum statements; the comparison with the finite cylinder
free energy remains a separate obligation for Proposition 3.4.
-/

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SquareIce.SixVertexBethe

noncomputable section

theorem lintegral_iceBetheOperator (s : Set ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, iceBetheOperator s f x) = (∫⁻ y in s, f y) * (1 / 3) := by
  simp only [iceBetheOperator]
  rw [lintegral_lintegral_swap (by fun_prop)]
  calc
    _ = ∫⁻ y in s, f y * (1 / 3) := by
      apply lintegral_congr
      intro y
      rw [lintegral_const_mul (f := fun x : ℝ => iceBetheDrive (x - y)) (f y) (by fun_prop)]
      simp_rw [sub_eq_add_neg]
      rw [lintegral_add_right_eq_self, lintegral_iceBetheDrive]
    _ = _ := lintegral_mul_const _ hf

theorem lintegral_iceBetheDensity (s : Set ℝ) :
    (∫⁻ x, iceBetheDensity s x) =
      1 / 3 + (∫⁻ x in s, iceBetheDensity s x) * (1 / 3) := by
  calc
    _ = ∫⁻ x, iceBetheDrive x + iceBetheOperator s (iceBetheDensity s) x :=
      lintegral_congr (iceBetheDensity_eq s)
    _ = _ := by
      rw [lintegral_add_right _ (measurable_iceBetheOperator s (measurable_iceBetheDensity s)),
        lintegral_iceBetheDrive, lintegral_iceBetheOperator s (measurable_iceBetheDensity s)]

/-- The omitted mass is exactly two thirds of the deficit from one half. -/
theorem iceBetheDensity_compl_mass_eq {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ x in sᶜ, iceBetheDensity s x).toReal = (2 / 3) * (1 / 2 - iceBetheMass s) := by
  have hthird : (1 / 3 : ℝ≥0∞) ≠ ∞ := by finiteness
  have htotal := congrArg ENNReal.toReal (lintegral_iceBetheDensity s)
  rw [ENNReal.toReal_add hthird
      (ENNReal.mul_ne_top (setLIntegral_iceBetheDensity_ne_top s s) hthird),
    ENNReal.toReal_mul] at htotal
  norm_num [ENNReal.toReal_div] at htotal
  have hsplit := congrArg ENNReal.toReal
    (lintegral_add_compl (μ := volume) (iceBetheDensity s) hs)
  rw [ENNReal.toReal_add (setLIntegral_iceBetheDensity_ne_top s s)
    (setLIntegral_iceBetheDensity_ne_top s sᶜ)] at hsplit
  change _ = (2 / 3) * (1 / 2 - (∫⁻ x in s, iceBetheDensity s x).toReal)
  linarith

theorem strictMonoOn_iceBetheMass_Icc :
    StrictMonoOn (fun q : ℝ => iceBetheMass (Icc (-q) q)) (Ici 0) := by
  intro a ha b _hb hab
  let s := Icc (-a) a
  let t := Icc (-b) b
  have hst : s ⊆ t := Icc_subset_Icc (neg_le_neg hab.le) hab.le
  have hsupport : Function.support (iceBetheDensity s) = univ := by
    apply eq_univ_of_forall
    intro x
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (iceBetheWeight_pos x))
      (iceBetheDrive_le_density s x)).ne'
  have hpos : 0 < ∫⁻ x in t \ s, iceBetheDensity s x := by
    rw [setLIntegral_pos_iff (measurable_iceBetheDensity s), hsupport, univ_inter]
    have hsub : Ioc a b ⊆ t \ s := by
      intro x hx
      refine ⟨⟨?_, hx.2⟩, fun hxs => hx.1.not_ge hxs.2⟩
      change 0 ≤ a at ha
      linarith [hx.1]
    have hvol : 0 < volume (Ioc a b) := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
    exact hvol.trans_le (measure_mono hsub)
  have hsplit : (∫⁻ x in t, iceBetheDensity s x) =
      (∫⁻ x in s, iceBetheDensity s x) + ∫⁻ x in t \ s, iceBetheDensity s x := by
    rw [← lintegral_union (measurableSet_Icc.diff measurableSet_Icc) disjoint_sdiff_right,
      union_sdiff_cancel hst]
  have hbound := ENNReal.toReal_mono (setLIntegral_iceBetheDensity_ne_top t t)
    (lintegral_mono (iceBetheDensity_mono hst) :
      (∫⁻ x in t, iceBetheDensity s x) ≤ ∫⁻ x in t, iceBetheDensity t x)
  rw [hsplit, ENNReal.toReal_add (setLIntegral_iceBetheDensity_ne_top s s)
    (setLIntegral_iceBetheDensity_ne_top s (t \ s))] at hbound
  have hposR := ENNReal.toReal_pos hpos.ne' (setLIntegral_iceBetheDensity_ne_top s (t \ s))
  change (∫⁻ x in s, iceBetheDensity s x).toReal < (∫⁻ x in t, iceBetheDensity t x).toReal
  linarith

/-- There is a unique nonnegative cutoff for each mass below one half. -/
theorem existsUnique_iceBetheMass_Icc_eq {m : ℝ} (hm : 0 ≤ m) (hm' : m < 1 / 2) :
    ∃! q : ℝ, 0 ≤ q ∧ iceBetheMass (Icc (-q) q) = m := by
  obtain ⟨q, hq, heq⟩ := exists_iceBetheMass_Icc_eq hm hm'
  refine ⟨q, ⟨hq, heq⟩, ?_⟩
  intro r hr
  exact strictMonoOn_iceBetheMass_Icc.injOn hr.1 hq (hr.2.trans heq.symm)

end

end SquareIce.SixVertexBethe
