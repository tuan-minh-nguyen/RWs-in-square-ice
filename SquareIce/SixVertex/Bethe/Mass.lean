import SquareIce.SixVertex.Bethe.Comparison

set_option autoImplicit false
set_option warningAsError true

/-!
# The mass of the continuum Bethe density

We prove continuity and existence of the finite cutoff with prescribed
mass below one half. This verifies the square-ice specialization of the
normalization in arXiv:2012.11675v2, (16) and Proposition 23.
-/

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SquareIce.SixVertexBethe

noncomputable section

private theorem setLIntegral_iceBetheDensity_le_add_sdiff {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    (∫⁻ x in t, iceBetheDensity t x) ≤ (∫⁻ x in s, iceBetheDensity s x) +
      ENNReal.ofReal (3 / 2) * (∫⁻ x in t \ s, iceBetheDensity s x) := by
  let r := iceBetheDensity s
  let ρ := iceBetheDensity univ
  let d := t \ s
  let g := d.indicator r
  let B := ∫⁻ x in d, r x
  have hmeas : Measurable (g ⋆ₗ ρ) := measurable_lconvolution _
    ((measurable_iceBetheDensity s).indicator (ht.diff hs)) (measurable_iceBetheDensity univ)
  have hsplit : (∫⁻ x in t, r x) = (∫⁻ x in s, r x) + B := by
    change (∫⁻ x in t, r x) = (∫⁻ x in s, r x) + ∫⁻ x in t \ s, r x
    rw [← lintegral_union (ht.diff hs) disjoint_sdiff_right, union_sdiff_cancel hst]
  calc
    _ ≤ ∫⁻ x in t, r x + (g ⋆ₗ ρ) x :=
      lintegral_mono (iceBetheDensity_le_add_sdiff hs ht hst)
    _ = (∫⁻ x in s, r x) + B + ∫⁻ x in t, (g ⋆ₗ ρ) x := by
      rw [lintegral_add_right _ hmeas, hsplit]
    _ ≤ (∫⁻ x in s, r x) + B + ∫⁻ x, (g ⋆ₗ ρ) x :=
      add_le_add_right (lintegral_mono' Measure.restrict_le_self le_rfl) _
    _ = _ := by
      rw [lintegral_iceBetheConvolution ((measurable_iceBetheDensity s).indicator (ht.diff hs))
        (measurable_iceBetheDensity univ), lintegral_iceBetheDensity_univ]
      have hgint : (∫⁻ x, g x) = B := lintegral_indicator (ht.diff hs) r
      have hcoeff : ENNReal.ofReal (3 / 2) = 1 + ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rw [hgint, add_assoc, hcoeff]
      change (∫⁻ x in s, r x) + (B + B * ENNReal.ofReal (1 / 2)) =
        (∫⁻ x in s, r x) + (1 + ENNReal.ofReal (1 / 2)) * B
      ring

/-- The mass of the continuum Bethe density on its rapidity set. -/
def iceBetheMass (s : Set ℝ) : ℝ :=
  (∫⁻ x in s, iceBetheDensity s x).toReal

theorem iceBetheMass_univ : iceBetheMass univ = 1 / 2 := by
  rw [iceBetheMass, Measure.restrict_univ, lintegral_iceBetheDensity_univ,
    ENNReal.toReal_ofReal (by norm_num)]

theorem iceBetheMass_mono {s t : Set ℝ} (h : s ⊆ t) : iceBetheMass s ≤ iceBetheMass t :=
  ENNReal.toReal_mono (setLIntegral_iceBetheDensity_ne_top t t)
    ((lintegral_mono (iceBetheDensity_mono h)).trans (lintegral_mono_set h))

private theorem iceBetheMass_le_add_sdiff {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) :
    iceBetheMass t ≤ iceBetheMass s + (3 / 2) * (∫⁻ x in t \ s, iceBetheDensity s x).toReal := by
  have hprod : ENNReal.ofReal (3 / 2) * (∫⁻ x in t \ s, iceBetheDensity s x) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (setLIntegral_iceBetheDensity_ne_top s (t \ s))
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨setLIntegral_iceBetheDensity_ne_top s s, hprod⟩) (setLIntegral_iceBetheDensity_le_add_sdiff hs ht hst)
  rwa [ENNReal.toReal_add (setLIntegral_iceBetheDensity_ne_top s s) hprod, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num)] at h

private theorem volume_iceBInterval_sdiff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume (Icc (-b) b \ Icc (-a) a) = ENNReal.ofReal (2 * (b - a)) := by
  rw [measure_sdiff (Icc_subset_Icc (neg_le_neg hab) hab) measurableSet_Icc.nullMeasurableSet
    measure_Icc_lt_top.ne, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_sub _ (by linarith : 0 ≤ a - -a)]
  congr 1
  ring

private theorem iceBetheMass_Icc_le_add {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    iceBetheMass (Icc (-b) b) ≤ iceBetheMass (Icc (-a) a) + (9 / 2) * (b - a) := by
  let s := Icc (-a) a
  let t := Icc (-b) b
  have hst : s ⊆ t := Icc_subset_Icc (neg_le_neg hab) hab
  have hL : (∫⁻ x in t \ s, iceBetheDensity s x) ≤
      ENNReal.ofReal (3 / 2) * ENNReal.ofReal (2 * (b - a)) := by
    refine (lintegral_mono (iceBetheDensity_le s)).trans_eq ?_
    rw [lintegral_const, Measure.restrict_apply_univ, volume_iceBInterval_sdiff ha hab]
  have hLreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) hL
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * (b - a))] at hLreal
  have h := iceBetheMass_le_add_sdiff measurableSet_Icc measurableSet_Icc hst
  linarith

theorem continuous_iceBetheMass_Icc :
    Continuous (fun q : ℝ => iceBetheMass (Icc (-q) q)) := by
  apply LipschitzWith.continuous (K := 9 / 2)
  apply LipschitzWith.of_le_add_mul
  intro q r
  change iceBetheMass (Icc (-q) q) ≤ iceBetheMass (Icc (-r) r) + (9 / 2) * dist q r
  by_cases h : q ≤ r
  · exact (iceBetheMass_mono (Icc_subset_Icc (neg_le_neg h) h)).trans (le_add_of_nonneg_right (by positivity))
  · have hrq : r ≤ q := le_of_not_ge h
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hrq)]
    by_cases hr : 0 ≤ r
    · exact iceBetheMass_Icc_le_add hr hrq
    · have hmass (x : ℝ) (hx : x ≤ 0) : iceBetheMass (Icc (-x) x) = 0 := by
        have hs : Icc (-x) x ⊆ {(0 : ℝ)} := fun y hy =>
          mem_singleton_iff.2 (le_antisymm (hy.2.trans hx) ((neg_nonneg.2 hx).trans hy.1))
        have hn : volume (Icc (-x) x) = 0 :=
          measure_mono_null hs (measure_singleton 0)
        rw [iceBetheMass, Measure.restrict_eq_zero.2 hn, lintegral_zero_measure, ENNReal.toReal_zero]
      rw [hmass r (le_of_not_ge hr)]
      by_cases hq : 0 ≤ q
      · have h' := iceBetheMass_Icc_le_add (a := 0) le_rfl hq
        rw [hmass 0 le_rfl] at h'
        linarith
      · rw [hmass q (le_of_not_ge hq)]
        positivity

theorem iceBetheMass_Icc_lt_half (q : ℝ) :
    iceBetheMass (Icc (-q) q) < 1 / 2 := by
  let s := Icc (-q) q
  have hs := measurable_iceBetheDensity univ
  have hsup : Function.support (iceBetheDensity univ) = univ := by
    apply eq_univ_of_forall
    intro x
    show iceBetheDensity univ x ≠ 0
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (iceBetheWeight_pos x))
      (iceBetheDrive_le_density univ x)).ne'
  have hpos : 0 < ∫⁻ x in sᶜ, iceBetheDensity univ x := by
    rw [setLIntegral_pos_iff hs, hsup, univ_inter]
    have hincl : Ioc q (q + 1) ⊆ sᶜ := fun x hx hxs => hx.1.not_ge hxs.2
    exact (by simp [Real.volume_Ioc] : 0 < volume (Ioc q (q + 1))).trans_le (measure_mono hincl)
  have hsplit := lintegral_add_compl (μ := volume) (iceBetheDensity univ)
    (show MeasurableSet s from measurableSet_Icc)
  rw [lintegral_iceBetheDensity_univ] at hsplit
  have hsplitR := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add (setLIntegral_iceBetheDensity_ne_top univ s)
    (setLIntegral_iceBetheDensity_ne_top univ sᶜ), ENNReal.toReal_ofReal (by norm_num)] at hsplitR
  have hle := ENNReal.toReal_mono (setLIntegral_iceBetheDensity_ne_top univ s)
    (lintegral_mono (iceBetheDensity_mono (subset_univ s)) :
      (∫⁻ x in s, iceBetheDensity s x) ≤ ∫⁻ x in s, iceBetheDensity univ x)
  have hposR := ENNReal.toReal_pos hpos.ne' (setLIntegral_iceBetheDensity_ne_top univ sᶜ)
  change iceBetheMass s ≤ _ at hle
  linarith

theorem exists_iceBetheMass_Icc_eq {m : ℝ} (hm : 0 ≤ m) (hm' : m < 1 / 2) :
    ∃ q : ℝ, 0 ≤ q ∧ iceBetheMass (Icc (-q) q) = m := by
  let ρ := iceBetheDensity univ
  let S (i : ℕ) := Icc (-(i : ℝ)) (i : ℝ)
  have hmon : Monotone S := fun _ _ h =>
    Icc_subset_Icc (neg_le_neg (by exact_mod_cast h)) (by exact_mod_cast h)
  have hcov : (⋃ n, S n) = univ := by
    apply eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.2 ⟨n, abs_le.1 hn⟩
  have hsup : (⨆ n, ∫⁻ x in S n, ρ x) = ENNReal.ofReal (1 / 2) := by
    rw [← setLIntegral_iUnion_of_directed ρ hmon.directed_le, hcov, Measure.restrict_univ]
    exact lintegral_iceBetheDensity_univ
  let u : ℝ := (m + 1 / 2) / 2
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hult : u < 1 / 2 := by dsimp [u]; linarith
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 (show ENNReal.ofReal u < ⨆ n, ∫⁻ x in S n, ρ x by
    rw [hsup, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    exact hult)
  have hnR := ENNReal.toReal_strict_mono (setLIntegral_iceBetheDensity_ne_top univ (S n)) hn
  rw [ENNReal.toReal_ofReal hu] at hnR
  have hsplit := congrArg ENNReal.toReal (lintegral_add_compl (μ := volume) ρ
    (show MeasurableSet (S n) from measurableSet_Icc))
  rw [show (∫⁻ x, ρ x) = ENNReal.ofReal (1 / 2) from lintegral_iceBetheDensity_univ,
    ENNReal.toReal_add (setLIntegral_iceBetheDensity_ne_top univ (S n))
      (setLIntegral_iceBetheDensity_ne_top univ (S n)ᶜ), ENNReal.toReal_ofReal (by norm_num)] at hsplit
  have hbound := iceBetheMass_le_add_sdiff (s := S n) (t := univ) measurableSet_Icc
    MeasurableSet.univ (subset_univ _)
  rw [iceBetheMass_univ, ← compl_eq_univ_sdiff] at hbound
  have hle := ENNReal.toReal_mono (setLIntegral_iceBetheDensity_ne_top univ (S n)ᶜ)
    (lintegral_mono (iceBetheDensity_mono (subset_univ (S n))) :
      (∫⁻ x in (S n)ᶜ, iceBetheDensity (S n) x) ≤ ∫⁻ x in (S n)ᶜ, ρ x)
  have hnM : m ≤ iceBetheMass (S n) := by dsimp [u] at hnR; linarith
  have hzero : iceBetheMass (Icc (-(0 : ℝ)) 0) = 0 := by simp [iceBetheMass]
  obtain ⟨q, hq, heq⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ n by positivity)
    continuous_iceBetheMass_Icc.continuousOn
    (show m ∈ Icc (iceBetheMass (Icc (-(0 : ℝ)) 0)) (iceBetheMass (S n)) from
      ⟨hzero.symm ▸ hm, hnM⟩)
  exact ⟨q, hq.1, heq⟩

end

end SquareIce.SixVertexBethe
