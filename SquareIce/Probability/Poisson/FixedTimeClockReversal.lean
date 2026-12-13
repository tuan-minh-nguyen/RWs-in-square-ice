import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Exponential

/-!
# Reversal of exponential holding times at a fixed time

The prefix consists of all completed gaps and the full gap containing the
terminal time. The reversed first gap is the elapsed part of that terminal
gap. The original first gap becomes the elapsed part of the reversed
terminal gap, with the original overshoot added to it.
-/

open scoped BigOperators ENNReal
open Function MeasureTheory ProbabilityTheory Set

namespace SquareIce.PoissonRestart

noncomputable section

/-- A vector of `k + 1` completed gaps, together with the following full gap. -/
abbrev ClockPrefix (k : ℕ) := (Fin (k + 1) → ℝ) × ℝ

/-- Reverse the holding intervals through time `T), keeping the overshoot. -/
def reverseClockPrefix {k : ℕ} (T : ℝ) (p : ClockPrefix k) : ClockPrefix k :=
  let age := T - ∑ i, p.1 i
  (Fin.cons age (fun i : Fin k => p.1 i.rev.succ), p.2 + p.1 0 - age)

@[simp] theorem reverseClockPrefix_first {k : ℕ} (T : ℝ) (p : ClockPrefix k) :
    (reverseClockPrefix T p).1 0 = T - ∑ i, p.1 i := rfl

@[simp] theorem reverseClockPrefix_middle {k : ℕ} (T : ℝ) (p : ClockPrefix k) (i : Fin k) :
    (reverseClockPrefix T p).1 i.succ = p.1 i.rev.succ := by
  simp only [reverseClockPrefix, Fin.cons_succ]

@[simp] theorem reverseClockPrefix_next {k : ℕ} (T : ℝ) (p : ClockPrefix k) :
    (reverseClockPrefix T p).2 = p.2 + p.1 0 - (T - ∑ i, p.1 i) := rfl

/-- The reversed elapsed terminal time is the first original holding time. -/
theorem sum_reverseClockPrefix_completed {k : ℕ} (T : ℝ) (p : ClockPrefix k) :
    (∑ i, (reverseClockPrefix T p).1 i) = T - p.1 0 := by
  have h := (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin k))
    (fun i : Fin k => p.1 i.succ))
  simp only [Fin.revPerm_apply] at h
  rw [Fin.sum_univ_succ]
  simp only [reverseClockPrefix_first, reverseClockPrefix_middle, h]
  rw [Fin.sum_univ_succ (f := p.1)]
  ring

theorem reverseClockPrefix_total {k : ℕ} (T : ℝ) (p : ClockPrefix k) :
    (∑ i, (reverseClockPrefix T p).1 i) + (reverseClockPrefix T p).2 =
      (∑ i, p.1 i) + p.2 := by
  rw [sum_reverseClockPrefix_completed, reverseClockPrefix_next]
  ring

theorem reverseClockPrefix_involutive {k : ℕ} (T : ℝ) :
    Function.Involutive (reverseClockPrefix (k := k) T) := by
  intro p
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [reverseClockPrefix_first, sum_reverseClockPrefix_completed]
      ring
    · simp only [reverseClockPrefix_middle, Fin.rev_rev]
  · simp only [reverseClockPrefix_next, reverseClockPrefix_first,
      sum_reverseClockPrefix_completed]
    ring

/-- Durations in the completed states and the last, partially held state. -/
def clippedHoldingTimes {k : ℕ} (T : ℝ) (p : ClockPrefix k) : Fin (k + 2) → ℝ :=
  Fin.snoc p.1 (T - ∑ i, p.1 i)

theorem sum_clippedHoldingTimes {k : ℕ} (T : ℝ) (p : ClockPrefix k) :
    (∑ i, clippedHoldingTimes T p i) = T := by
  rw [Fin.sum_univ_castSucc]
  simp only [clippedHoldingTimes, Fin.snoc_castSucc, Fin.snoc_last]
  ring

theorem clippedHoldingTimes_reverse {k : ℕ} (T : ℝ) (p : ClockPrefix k) :
    clippedHoldingTimes T (reverseClockPrefix T p) =
      clippedHoldingTimes T p ∘ Fin.rev := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [clippedHoldingTimes, Function.comp_apply, Fin.snoc_last, Fin.rev_last,
      Fin.snoc_apply_zero, sum_reverseClockPrefix_completed]
    ring
  · refine Fin.cases ?_ (fun j => ?_) j
    · change clippedHoldingTimes T (reverseClockPrefix T p) ((0 : Fin (k + 1)).castSucc) =
        clippedHoldingTimes T p ((0 : Fin (k + 1)).castSucc.rev)
      rw [show ((0 : Fin (k + 1)).castSucc.rev) = Fin.last (k + 1) by rfl]
      simp only [clippedHoldingTimes, Fin.snoc_castSucc, reverseClockPrefix_first,
        Fin.snoc_last]
    · have hrev : j.succ.castSucc.rev = j.rev.succ.castSucc := by
        apply Fin.ext
        simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
        omega
      simp only [clippedHoldingTimes, Function.comp_apply, Fin.snoc_castSucc, hrev,
        reverseClockPrefix_middle]

/-- Reversing both the visited states and their elapsed durations preserves
every real occupation sum. -/
theorem sum_clippedHoldingTimes_reverse_mul {k : ℕ} (T : ℝ) (p : ClockPrefix k)
    (f : Fin (k + 2) → ℝ) :
    (∑ i, clippedHoldingTimes T (reverseClockPrefix T p) i * f i.rev) =
      ∑ i, clippedHoldingTimes T p i * f i := by
  simp only [clippedHoldingTimes_reverse, Function.comp_apply]
  exact Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (k + 2)))
    (fun i => clippedHoldingTimes T p i * f i)

/-- Reflection turns a right-continuous reversed holding interval into the
corresponding interval for the left limit on the original path. -/
theorem mem_reversedHoldingInterval_iff {k : ℕ} (T t : ℝ)
    (p : ClockPrefix k) (i : Fin (k + 2)) :
    t ∈ Ico
        (∑ j ∈ Finset.Iio i, clippedHoldingTimes T (reverseClockPrefix T p) j)
        (∑ j ∈ Finset.Iic i, clippedHoldingTimes T (reverseClockPrefix T p) j) ↔
      T - t ∈ Ioc
        (∑ j ∈ Finset.Iio i.rev, clippedHoldingTimes T p j)
        (∑ j ∈ Finset.Iic i.rev, clippedHoldingTimes T p j) := by
  let d := clippedHoldingTimes T p
  have hleft : (∑ j ∈ Finset.Iio i, clippedHoldingTimes T (reverseClockPrefix T p) j) =
      ∑ j ∈ Finset.Ioi i.rev, d j := by
    rw [← Fin.map_revPerm_Iio, Finset.sum_map, clippedHoldingTimes_reverse]
    rfl
  have hright : (∑ j ∈ Finset.Iic i, clippedHoldingTimes T (reverseClockPrefix T p) j) =
      ∑ j ∈ Finset.Ici i.rev, d j := by
    rw [← Fin.map_revPerm_Iic, Finset.sum_map, clippedHoldingTimes_reverse]
    rfl
  have hsplit₁ : (∑ j ∈ Finset.Iic i.rev, d j) + ∑ j ∈ Finset.Ioi i.rev, d j = T := by
    have hd : Disjoint (Finset.Iic i.rev) (Finset.Ioi i.rev) :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ =>
        (not_lt_of_ge (Finset.mem_Iic.mp h₁)) (Finset.mem_Ioi.mp h₂)
    have hu : Finset.Iic i.rev ∪ Finset.Ioi i.rev = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi, Finset.mem_univ, iff_true]
      exact le_or_gt j i.rev
    rw [← Finset.sum_union hd, hu, sum_clippedHoldingTimes]
  have hsplit₂ : (∑ j ∈ Finset.Iio i.rev, d j) + ∑ j ∈ Finset.Ici i.rev, d j = T := by
    have hd : Disjoint (Finset.Iio i.rev) (Finset.Ici i.rev) :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ =>
        (not_lt_of_ge (Finset.mem_Ici.mp h₂)) (Finset.mem_Iio.mp h₁)
    have hu : Finset.Iio i.rev ∪ Finset.Ici i.rev = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici, Finset.mem_univ, iff_true]
      exact lt_or_ge j i.rev
    rw [← Finset.sum_union hd, hu, sum_clippedHoldingTimes]
  rw [hleft, hright]
  change ((∑ j ∈ Finset.Ioi i.rev, d j) ≤ t ∧
      t < (∑ j ∈ Finset.Ici i.rev, d j)) ↔
    ((∑ j ∈ Finset.Iio i.rev, d j) < T - t ∧
      T - t ≤ (∑ j ∈ Finset.Iic i.rev, d j))
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha, hb⟩
    exact ⟨by linarith, by linarith⟩

theorem continuous_reverseClockPrefix {k : ℕ} (T : ℝ) :
    Continuous (reverseClockPrefix (k := k) T) := by
  have hleft : Continuous (fun p : ClockPrefix k => (reverseClockPrefix T p).1) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [reverseClockPrefix_first]
      fun_prop
    · simp only [reverseClockPrefix_middle]
      fun_prop
  have hright : Continuous (fun p : ClockPrefix k => (reverseClockPrefix T p).2) := by
    simp only [reverseClockPrefix_next]
    fun_prop
  exact hleft.prodMk hright

/-- The completed gaps are positive and `T` lies strictly inside the next gap. -/
def clockPrefixStraddle {k : ℕ} (T : ℝ) : Set (ClockPrefix k) :=
  {p | (∀ i, 0 < p.1 i) ∧ (∑ i, p.1 i) < T ∧ T < (∑ i, p.1 i) + p.2}

theorem measurableSet_clockPrefixStraddle {k : ℕ} (T : ℝ) :
    MeasurableSet (clockPrefixStraddle (k := k) T) := by
  have he : clockPrefixStraddle (k := k) T =
      (⋂ i : Fin (k + 1), {p : ClockPrefix k | 0 < p.1 i}) ∩
        ({p : ClockPrefix k | (∑ i, p.1 i) < T} ∩
         {p : ClockPrefix k | T < (∑ i, p.1 i) + p.2}) := by
    ext p
    simp only [clockPrefixStraddle, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [he]
  refine (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_lt (by fun_prop) measurable_const
  · exact measurableSet_lt measurable_const (by fun_prop)

private theorem reverseClockPrefix_mem_straddle {k : ℕ} (T : ℝ) {p : ClockPrefix k}
    (hp : p ∈ clockPrefixStraddle T) : reverseClockPrefix T p ∈ clockPrefixStraddle T := by
  rcases hp with ⟨hpos, hbefore, hafter⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [reverseClockPrefix_first]
      exact sub_pos.mpr hbefore
    · rw [reverseClockPrefix_middle]
      exact hpos _
  · rw [sum_reverseClockPrefix_completed]
    linarith [hpos 0]
  · rw [reverseClockPrefix_total]
    exact hafter

theorem reverseClockPrefix_preimage_straddle {k : ℕ} (T : ℝ) :
    reverseClockPrefix (k := k) T ⁻¹' clockPrefixStraddle T = clockPrefixStraddle T := by
  ext p
  constructor
  · intro h
    have hr := reverseClockPrefix_mem_straddle T h
    rwa [reverseClockPrefix_involutive T p] at hr
  · exact reverseClockPrefix_mem_straddle T

private def reverseClockLinear (k : ℕ) : ClockPrefix k ≃ₗ[ℝ] ClockPrefix k where
  toFun := reverseClockPrefix 0
  invFun := reverseClockPrefix 0
  left_inv := reverseClockPrefix_involutive 0
  right_inv := reverseClockPrefix_involutive 0
  map_add' p q := by
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [reverseClockPrefix_first, Prod.fst_add, Pi.add_apply,
          Finset.sum_add_distrib]
        ring
      · simp only [reverseClockPrefix_middle, Prod.fst_add, Pi.add_apply]
    · simp only [reverseClockPrefix_next, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Finset.sum_add_distrib]
      ring
  map_smul' r p := by
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change (reverseClockPrefix 0 ((fun j => r * p.1 j), r * p.2)).1 0 =
          r * (reverseClockPrefix 0 p).1 0
        simp only [reverseClockPrefix_first, ← Finset.mul_sum]
        ring
      · change (reverseClockPrefix 0 ((fun j => r * p.1 j), r * p.2)).1 j.succ =
          r * (reverseClockPrefix 0 p).1 j.succ
        simp only [reverseClockPrefix_middle]
    · change (reverseClockPrefix 0 ((fun j => r * p.1 j), r * p.2)).2 =
        r * (reverseClockPrefix 0 p).2
      simp only [reverseClockPrefix_next, ← Finset.mul_sum]
      ring

private lemma reverseClockPrefix_eq_linear_add {k : ℕ} (T : ℝ) (p : ClockPrefix k) :
    reverseClockPrefix T p =
      reverseClockLinear k p + (Fin.cons T (fun _ : Fin k => 0), -T) := by
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (reverseClockPrefix T p).1 0 = (reverseClockPrefix 0 p).1 0 + T
      simp only [reverseClockPrefix_first]
      ring
    · change (reverseClockPrefix T p).1 j.succ = (reverseClockPrefix 0 p).1 j.succ + 0
      simp only [reverseClockPrefix_middle, add_zero]
  · change (reverseClockPrefix T p).2 = (reverseClockPrefix 0 p).2 + -T
    simp only [reverseClockPrefix_next]
    ring

/-- The affine reversal preserves Lebesgue measure. Its linear part is an
involution, hence its determinant has absolute value one. -/
theorem measurePreserving_reverseClockPrefix_volume {k : ℕ} (T : ℝ) :
    MeasurePreserving (reverseClockPrefix (k := k) T) volume volume := by
  let : (volume : Measure (ClockPrefix k)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let L := reverseClockLinear k
  let M : ClockPrefix k →ₗ[ℝ] ClockPrefix k := L.toLinearMap
  have hm : M.comp M = LinearMap.id := by
    apply LinearMap.ext
    intro p
    exact reverseClockPrefix_involutive (k := k) 0 p
  have hdet : M.det * M.det = 1 := by
    simpa only [LinearMap.det_comp, LinearMap.det_id] using
      congrArg (fun f : ClockPrefix k →ₗ[ℝ] ClockPrefix k => f.det) hm
  have habs : |M.det| = 1 := by
    have hh : |M.det| * |M.det| = 1 := by rw [← abs_mul, hdet, abs_one]
    nlinarith [abs_nonneg M.det]
  have hne : M.det ≠ 0 := by
    intro h
    rw [h, zero_mul] at hdet
    exact zero_ne_one hdet
  have hM : MeasurePreserving (fun p => M p) volume volume := by
    refine ⟨M.continuous_of_finiteDimensional.measurable, ?_⟩
    change Measure.map M volume = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne, abs_inv, habs, inv_one,
      ENNReal.ofReal_one, one_smul]
  have h := (measurePreserving_add_right (volume : Measure (ClockPrefix k))
    (Fin.cons T (fun _ : Fin k => 0), -T)).comp hM
  convert h using 1
  funext p
  exact reverseClockPrefix_eq_linear_add T p

/-- The product law of the completed gaps and of the next full gap. -/
def exponentialClockPrefix (r : ℝ) (k : ℕ) : Measure (ClockPrefix k) :=
  (Measure.pi (fun _ : Fin (k + 1) => expMeasure r)).prod (expMeasure r)

private theorem lintegral_fin_prod {m : ℕ} (μ : Fin m → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ u : Fin m → ℝ, ∏ i, f (u i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f x ∂μ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have he := (measurePreserving_piFinSuccAbove μ 0).symm
    calc
      _ = ∫⁻ u : ℝ × (Fin m → ℝ), f u.1 * ∏ i, f (u.2 i)
          ∂((μ 0).prod (Measure.pi fun i => μ i.succ)) := by
        rw [← he.lintegral_comp_emb e.measurableEmbedding]
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
          Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      _ = (∫⁻ x, f x ∂μ 0) * ∏ i : Fin m, ∫⁻ x, f x ∂μ i.succ := by
        have hprod : Measurable (fun u : Fin m → ℝ => ∏ i, f (u i)) :=
          Finset.measurable_prod _ (fun i _ => hf.comp (measurable_pi_apply i))
        rw [lintegral_prod_mul (μ := μ 0) (ν := Measure.pi fun i : Fin m => μ i.succ)
          hf.aemeasurable hprod.aemeasurable, ih]
      _ = _ := (Fin.prod_univ_succ (fun i : Fin (m + 1) => ∫⁻ x, f x ∂μ i)).symm

private theorem pi_expMeasure_eq_withDensity {m : ℕ} {r : ℝ} (hr : 0 < r) :
    Measure.pi (fun _ : Fin m => expMeasure r) =
      (volume : Measure (Fin m → ℝ)).withDensity (fun u => ∏ i, exponentialPDF r (u i)) := by
  let := isProbabilityMeasure_expMeasure hr
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi,
    Measure.restrict_pi_pi, lintegral_fin_prod]
  · simp_rw [expMeasure, gammaMeasure, withDensity_apply _ (hs _)]
    rfl
  · exact (measurable_exponentialPDFReal r).ennreal_ofReal

private def clockPrefixDensity (r : ℝ) {k : ℕ} (p : ClockPrefix k) : ℝ≥0∞ :=
  (∏ i, exponentialPDF r (p.1 i)) * exponentialPDF r p.2

private theorem measurable_clockPrefixDensity (r : ℝ) (k : ℕ) :
    Measurable (clockPrefixDensity (k := k) r) := by
  have h : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  unfold clockPrefixDensity
  exact (Finset.measurable_prod _ (fun i _ => h.comp ((measurable_pi_apply i).comp
    measurable_fst))).mul (h.comp measurable_snd)

private theorem exponentialClockPrefix_eq_withDensity {r : ℝ} (hr : 0 < r) (k : ℕ) :
    exponentialClockPrefix r k = volume.withDensity (clockPrefixDensity r) := by
  have hp : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have hprod : Measurable (fun u : Fin (k + 1) → ℝ => ∏ i, exponentialPDF r (u i)) :=
    Finset.measurable_prod _ (fun i _ => hp.comp (measurable_pi_apply i))
  unfold exponentialClockPrefix
  rw [pi_expMeasure_eq_withDensity hr, show expMeasure r = volume.withDensity (exponentialPDF r)
    from rfl, prod_withDensity hprod hp, ← Measure.volume_eq_prod]
  rfl

private theorem clockPrefixDensity_eq {r : ℝ} (hr : 0 < r) {k : ℕ} (p : ClockPrefix k)
    (h : ∀ i, 0 ≤ p.1 i) (hnext : 0 ≤ p.2) :
    clockPrefixDensity r p = ENNReal.ofReal (r ^ (k + 1 + 1) *
      Real.exp (-(r * ((∑ i, p.1 i) + p.2)))) := by
  unfold clockPrefixDensity
  rw [exponentialPDF_of_nonneg hnext]
  simp_rw [exponentialPDF_of_nonneg (h _)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ => by positivity))]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  calc
    _ = r ^ (k + 1 + 1) * (Real.exp (-(r * (∑ i, p.1 i))) *
        Real.exp (-(r * p.2))) := by
      simp only [pow_succ]
      ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

private theorem clockPrefixDensity_reverse {r : ℝ} (hr : 0 < r) {k : ℕ}
    {T : ℝ} {p : ClockPrefix k} (hp : p ∈ clockPrefixStraddle T) :
    clockPrefixDensity r (reverseClockPrefix T p) = clockPrefixDensity r p := by
  have hrp := reverseClockPrefix_mem_straddle T hp
  have hpos (q : ClockPrefix k) (hq : q ∈ clockPrefixStraddle T) : 0 < q.2 := by
    linarith [hq.2.1, hq.2.2]
  rw [clockPrefixDensity_eq hr _ (fun i => (hrp.1 i).le) (hpos _ hrp).le,
    clockPrefixDensity_eq hr _ (fun i => (hp.1 i).le) (hpos _ hp).le,
    reverseClockPrefix_total]

/-- The real-time reversal preserves the exponential prefix law restricted
to the exact fixed-count stratum, including the overshoot. -/
theorem measurePreserving_reverseClockPrefix_exponential {r : ℝ} (hr : 0 < r)
    {k : ℕ} (T : ℝ) :
    MeasurePreserving (reverseClockPrefix (k := k) T)
      ((exponentialClockPrefix r k).restrict (clockPrefixStraddle T))
      ((exponentialClockPrefix r k).restrict (clockPrefixStraddle T)) := by
  let S := clockPrefixStraddle (k := k) T
  have hs : MeasurableSet S := measurableSet_clockPrefixStraddle T
  have hpres :=
    (measurePreserving_reverseClockPrefix_volume (k := k) T).restrict_preimage hs
  change MeasurePreserving (reverseClockPrefix T)
    (volume.restrict (reverseClockPrefix T ⁻¹' clockPrefixStraddle T))
    (volume.restrict S) at hpres
  rw [reverseClockPrefix_preimage_straddle] at hpres
  rw [exponentialClockPrefix_eq_withDensity hr, restrict_withDensity hs]
  refine ⟨hpres.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hpres.measurable hA,
    withDensity_apply _ (hpres.measurable hA), withDensity_apply _ hA]
  have hAe : ∀ᵐ p ∂(volume : Measure (ClockPrefix k)).restrict S,
      clockPrefixDensity r p = clockPrefixDensity r (reverseClockPrefix T p) := by
    filter_upwards [ae_restrict_mem hs] with p hp
    exact (clockPrefixDensity_reverse hr hp).symm
  rw [lintegral_congr_ae (ae_restrict_of_ae hAe)]
  exact hpres.setLIntegral_comp_preimage hA (measurable_clockPrefixDensity r k)

end
end SquareIce.PoissonRestart
