import SquareIce.SixVertex.Bethe.Density

set_option autoImplicit false
set_option warningAsError true

/-!
# Comparison of the continuum Bethe densities

We compare the series on nested sets of rapidities. These estimates form
part of the free-energy argument for Proposition 3.4. The continuum equation
is the specialization of arXiv:2012.11675v2, (15) and Appendix A.
-/

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SquareIce.SixVertexBethe

noncomputable section

private theorem iceBetheWeight_le_mul_of_abs_sub_le_one {x y : ℝ} (h : |x - y| ≤ 1) :
    iceBetheWeight x ≤ Real.exp 2 * iceBetheWeight y := by
  have h₁ : Real.exp (2 * y) ≤ Real.exp 2 * Real.exp (2 * x) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [neg_abs_le (x - y)]
  have h₂ : Real.exp (-(2 * y)) ≤ Real.exp 2 * Real.exp (-(2 * x)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [le_abs_self (x - y)]
  have h₃ : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hc : 1 + 2 * Real.cosh (2 * y) ≤ Real.exp 2 * (1 + 2 * Real.cosh (2 * x)) := by
    simp only [Real.cosh_eq]
    linarith
  have hden := mul_le_mul_of_nonneg_left hc Real.pi_pos.le
  unfold iceBetheWeight
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < Real.pi * (1 + 2 * Real.cosh (2 * x)))).2
  calc
    Real.sqrt 3 = (Real.sqrt 3 / (Real.pi * (1 + 2 * Real.cosh (2 * y)))) *
        (Real.pi * (1 + 2 * Real.cosh (2 * y))) :=
      (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ (Real.sqrt 3 / (Real.pi * (1 + 2 * Real.cosh (2 * y)))) *
        (Real.pi * (Real.exp 2 * (1 + 2 * Real.cosh (2 * x)))) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = _ := by ring

theorem iceBetheDrive_le_mul_of_abs_sub_le_one {x y : ℝ} (h : |x - y| ≤ 1) :
    iceBetheDrive x ≤ ENNReal.ofReal (Real.exp 2) * iceBetheDrive y := by
  rw [iceBetheDrive, iceBetheDrive, ← ENNReal.ofReal_mul (Real.exp_pos 2).le]
  exact ENNReal.ofReal_le_ofReal (iceBetheWeight_le_mul_of_abs_sub_le_one h)

theorem iceBetheDensity_le_mul_of_abs_sub_le_one (s : Set ℝ) {x y : ℝ}
    (h : |x - y| ≤ 1) :
    iceBetheDensity s x ≤ ENNReal.ofReal (Real.exp 2) * iceBetheDensity s y := by
  simp only [iceBetheDensity, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  cases n with
  | zero => exact iceBetheDrive_le_mul_of_abs_sub_le_one h
  | succ n =>
      simp only [iceBetheTerm, iceBetheOperator]
      rw [← lintegral_const_mul
        (f := fun z => iceBetheTerm s n z * iceBetheDrive (y - z)) _ (by fun_prop)]
      exact lintegral_mono fun z => calc
        _ ≤ iceBetheTerm s n z * (ENNReal.ofReal (Real.exp 2) * iceBetheDrive (y - z)) :=
          mul_le_mul_right (iceBetheDrive_le_mul_of_abs_sub_le_one
            (x := x - z) (y := y - z) (by simpa only [sub_sub_sub_cancel_right] using h)) _
        _ = _ := by ac_rfl

private theorem iceBetheDensity_univ_le_of_unit_interval {x a b : ℝ} (hlen : b - a = 1)
    (hdist : ∀ y ∈ Icc a b, |x - y| ≤ 1) :
    iceBetheDensity univ x ≤ ENNReal.ofReal (Real.exp 2) * ∫⁻ y in Icc a b, iceBetheDensity univ y :=
  calc
    _ = ∫⁻ _ in Icc a b, iceBetheDensity univ x := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, hlen,
        ENNReal.ofReal_one, mul_one]
    _ ≤ ∫⁻ y in Icc a b, ENNReal.ofReal (Real.exp 2) * iceBetheDensity univ y :=
      setLIntegral_mono' measurableSet_Icc fun y hy =>
        iceBetheDensity_le_mul_of_abs_sub_le_one univ (hdist y hy)
    _ = _ := lintegral_const_mul _ (measurable_iceBetheDensity univ)

theorem iceBetheDensity_univ_le_of_mem_compl_Icc {q x : ℝ} (hx : x ∉ Icc (-q) q) :
    iceBetheDensity univ x ≤
      ENNReal.ofReal (Real.exp 2) * ∫⁻ y in (Icc (-q) q)ᶜ, iceBetheDensity univ y := by
  by_cases h : q < x
  · refine (iceBetheDensity_univ_le_of_unit_interval (x := x) (a := x) (b := x + 1)
      (by ring) (fun y hy => ?_)).trans (mul_le_mul_right (lintegral_mono_set (fun y hy => ?_)) _)
    · exact abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
    · exact fun hy' => (h.trans_le hy.1).not_ge hy'.2
  · have hx' : x < -q := lt_of_not_ge fun hn => hx ⟨hn, le_of_not_gt h⟩
    refine (iceBetheDensity_univ_le_of_unit_interval (x := x) (a := x - 1) (b := x)
      (by ring) (fun y hy => ?_)).trans (mul_le_mul_right (lintegral_mono_set (fun y hy => ?_)) _)
    · exact abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
    · exact fun hy' => (hy.2.trans_lt hx').not_ge hy'.1

private theorem convolution_add_right {f g k : ℝ → ℝ≥0∞} (hf : Measurable f) (hk : Measurable k) :
    f ⋆ₗ (g + k) = (f ⋆ₗ g) + (f ⋆ₗ k) := by
  ext x
  simp only [lconvolution_def, Pi.add_apply, mul_add]
  exact lintegral_add_right _ (by fun_prop)

private theorem iceBetheOperator_add (s : Set ℝ) (f : ℝ → ℝ≥0∞)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (x : ℝ) :
    iceBetheOperator s (f + g) x = iceBetheOperator s f x + iceBetheOperator s g x := by
  simp only [iceBetheOperator, Pi.add_apply, add_mul]
  exact lintegral_add_right _ (by fun_prop)

theorem convolution_indicator_apply {s : Set ℝ} (hs : MeasurableSet s) (f g : ℝ → ℝ≥0∞) (x : ℝ) :
    (s.indicator f ⋆ₗ g) x = ∫⁻ y in s, f y * g (-y + x) := by
  rw [lconvolution_def, ← lintegral_indicator hs]
  apply lintegral_congr fun y => ?_
  by_cases hy : y ∈ s <;> simp [hy]

/-- We bound the change in density by the contribution from the added rapidities. -/
theorem iceBetheDensity_le_add_sdiff {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) (x : ℝ) :
    iceBetheDensity t x ≤ iceBetheDensity s x +
      ((t \ s).indicator (iceBetheDensity s) ⋆ₗ iceBetheDensity univ) x := by
  let ρ := iceBetheDensity univ
  let r := iceBetheDensity s
  let g := (t \ s).indicator r
  have hρ : Measurable ρ := measurable_iceBetheDensity _
  have hr : Measurable r := measurable_iceBetheDensity _
  have hg : Measurable g := hr.indicator (ht.diff hs)
  have hd : Measurable iceBetheDrive := measurable_iceBetheDrive
  have hfull : ρ = iceBetheDrive + ρ ⋆ₗ iceBetheDrive := by
    funext y
    exact (iceBetheDensity_eq univ y).trans (by rw [iceBetheOperator_univ]; rfl)
  have hr_split (y : ℝ) :
      iceBetheOperator t r y = iceBetheOperator s r y + (g ⋆ₗ iceBetheDrive) y := by
    have hsplit : (∫⁻ z in t, r z * iceBetheDrive (y - z)) =
        (∫⁻ z in s, r z * iceBetheDrive (y - z)) +
          ∫⁻ z in t \ s, r z * iceBetheDrive (y - z) := by
      rw [← lintegral_union (ht.diff hs) disjoint_sdiff_right, union_sdiff_cancel hst]
    simpa only [iceBetheOperator, g, convolution_indicator_apply (ht.diff hs),
      sub_eq_add_neg, add_comm y] using hsplit
  have hg_split : g ⋆ₗ ρ = g ⋆ₗ iceBetheDrive + (g ⋆ₗ ρ) ⋆ₗ iceBetheDrive := by
    calc
      g ⋆ₗ ρ = g ⋆ₗ (iceBetheDrive + ρ ⋆ₗ iceBetheDrive) := congrArg (g ⋆ₗ ·) hfull
      _ = _ := by
        rw [convolution_add_right hg (measurable_lconvolution volume hρ hd),
          lconvolution_assoc hg hρ hd]
  change iceBetheDensity t x ≤ (r + g ⋆ₗ ρ) x
  apply iceBetheDensity_le_of_supersolution
  intro y
  have hr_eq : iceBetheDrive y + iceBetheOperator s r y = r y :=
    (iceBetheDensity_eq s y).symm
  have hg_eq : (g ⋆ₗ iceBetheDrive) y + ((g ⋆ₗ ρ) ⋆ₗ iceBetheDrive) y = (g ⋆ₗ ρ) y :=
    congrFun hg_split.symm y
  calc
    iceBetheDrive y + iceBetheOperator t (r + g ⋆ₗ ρ) y =
        iceBetheDrive y + iceBetheOperator t r y + iceBetheOperator t (g ⋆ₗ ρ) y := by
      rw [iceBetheOperator_add t r (measurable_lconvolution volume hg hρ)]
      ac_rfl
    _ ≤ iceBetheDrive y + iceBetheOperator t r y + iceBetheOperator univ (g ⋆ₗ ρ) y := by
      gcongr
      exact iceBetheOperator_mono (subset_univ t) (fun _ => le_rfl) y
    _ = (r + g ⋆ₗ ρ) y := by
      rw [hr_split y, iceBetheOperator_univ]
      change iceBetheDrive y + (iceBetheOperator s r y + (g ⋆ₗ iceBetheDrive) y) +
        ((g ⋆ₗ ρ) ⋆ₗ iceBetheDrive) y = r y + (g ⋆ₗ ρ) y
      calc
        _ = (iceBetheDrive y + iceBetheOperator s r y) +
            ((g ⋆ₗ iceBetheDrive) y + ((g ⋆ₗ ρ) ⋆ₗ iceBetheDrive) y) := by ac_rfl
        _ = _ := by rw [hr_eq, hg_eq]

/-- The contribution from the omitted rapidities bounds the difference of the two densities. -/
theorem iceBetheDensity_univ_le_add_compl {s : Set ℝ} (hs : MeasurableSet s) (x : ℝ) :
    iceBetheDensity univ x ≤ iceBetheDensity s x +
      (sᶜ.indicator (iceBetheDensity s) ⋆ₗ iceBetheDensity univ) x := by
  simpa only [compl_eq_univ_sdiff] using
    iceBetheDensity_le_add_sdiff hs MeasurableSet.univ (subset_univ s) x

end

end SquareIce.SixVertexBethe
