import SquareIce.Analysis.Multipliers.B1A2HighBounds

/-!
# Mass-uniform second-order estimates for the high `b₁A₂` symbol

The cutoff and its derivatives are periodic and independent of the mass. A
single fixed constant bounds all five cutoff derivatives occurring in the
second-order product rule. Combining this with the literal Mikhlin estimates
on the centred period gives global second-derivative bounds independent of
`μ`, and hence quantitative absolute summability for the high Fourier kernel.
No weak endpoint or statement about the low symbol is made.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- A global norm bound from separate one-periodicity and a bound on the
centred period square. -/
lemma norm_le_of_periodic_two_of_centered {f : ℝ → ℝ → ℂ} {C : ℝ}
    (hpx : ∀ y, Function.Periodic (fun x => f x y) 1)
    (hpy : ∀ x, Function.Periodic (f x) 1)
    (hC : ∀ x y, |x| ≤ (1 / 2 : ℝ) → |y| ≤ (1 / 2 : ℝ) → ‖f x y‖ ≤ C)
    (x y : ℝ) : ‖f x y‖ ≤ C := by
  obtain ⟨u, hu, hxu⟩ := (hpx y).exists_mem_Ioc zero_lt_one x (-(1 / 2 : ℝ))
  obtain ⟨v, hv, hyv⟩ := (hpy u).exists_mem_Ioc zero_lt_one y (-(1 / 2 : ℝ))
  rw [hxu, hyv]
  apply hC
  · rw [abs_le]
    norm_num at hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [abs_le]
    norm_num at hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

/-- A continuous separately periodic function of two real variables has a
finite global norm bound. -/
lemma exists_norm_bound_of_continuous_of_periodic_two {f : ℝ → ℝ → ℂ}
    (hf : Continuous (Function.uncurry f))
    (hpx : ∀ y, Function.Periodic (fun x => f x y) 1)
    (hpy : ∀ x, Function.Periodic (f x) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖f x y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) ×ˢ
      Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x y => ?_⟩
  apply norm_le_of_periodic_two_of_centered hpx hpy _ x y
  intro u v hu hv
  have huI : u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := abs_le.mp hu
  have hvI : v ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := abs_le.mp hv
  exact (hC (u, v) ⟨huI, hvI⟩).trans (le_max_left _ _)

/-- Existence of one mass-independent bound for every cutoff derivative used
in the second-order product formula. -/
lemma exists_b1A2HighCutoff_secondOrder_bound :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ x y, ‖partialX b1A2HighCutoff x y‖ ≤ K) ∧
      (∀ x y, ‖partialX (partialX b1A2HighCutoff) x y‖ ≤ K) ∧
      (∀ x y, ‖partialY b1A2HighCutoff x y‖ ≤ K) ∧
      (∀ x y, ‖partialY (partialY b1A2HighCutoff) x y‖ ≤ K) ∧
      (∀ x y, ‖partialY (partialX b1A2HighCutoff) x y‖ ≤ K) := by
  have hc := contDiff_b1A2HighCutoff
  have hd := hc.differentiable (by simp)
  have hx := contDiff_partialX hc
  have hy := contDiff_partialY hc
  have hxx := contDiff_partialX hx
  have hyy := contDiff_partialY hy
  have hxy := contDiff_partialY hx
  have hdx := hx.differentiable (by simp)
  have hdy := hy.differentiable (by simp)
  have hpx := periodic_x_b1A2HighCutoff
  have hpy := periodic_y_b1A2HighCutoff
  obtain ⟨Cx, hCx0, hCx⟩ := exists_norm_bound_of_continuous_of_periodic_two
    hx.continuous (periodicX_partialX hd hpx) (periodicY_partialX hd hpy)
  obtain ⟨Cxx, hCxx0, hCxx⟩ := exists_norm_bound_of_continuous_of_periodic_two
    hxx.continuous (periodicX_partialX hdx (periodicX_partialX hd hpx))
    (periodicY_partialX hdx (periodicY_partialX hd hpy))
  obtain ⟨Cy, hCy0, hCy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    hy.continuous (periodicX_partialY hd hpx) (periodicY_partialY hd hpy)
  obtain ⟨Cyy, hCyy0, hCyy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    hyy.continuous (periodicX_partialY hdy (periodicX_partialY hd hpx))
    (periodicY_partialY hdy (periodicY_partialY hd hpy))
  obtain ⟨Cxy, hCxy0, hCxy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    hxy.continuous (periodicX_partialY hdx (periodicX_partialX hd hpx))
    (periodicY_partialY hdx (periodicY_partialX hd hpy))
  refine ⟨Cx + Cxx + Cy + Cyy + Cxy, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact (hCx x y).trans (by linarith)
  · intro x y
    exact (hCxx x y).trans (by linarith)
  · intro x y
    exact (hCy x y).trans (by linarith)
  · intro x y
    exact (hCyy x y).trans (by linarith)
  · intro x y
    exact (hCxy x y).trans (by linarith)

/-- The fixed cutoff-tower bound. This definition does not mention `μ`. -/
noncomputable def b1A2HighCutoffSecondOrderBound : ℝ :=
  Classical.choose exists_b1A2HighCutoff_secondOrder_bound

lemma b1A2HighCutoffSecondOrderBound_nonneg :
    0 ≤ b1A2HighCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2HighCutoff_secondOrder_bound).1

lemma norm_partialX_b1A2HighCutoff_le (x y : ℝ) :
    ‖partialX b1A2HighCutoff x y‖ ≤ b1A2HighCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2HighCutoff_secondOrder_bound).2.1 x y

lemma norm_partialXX_b1A2HighCutoff_le (x y : ℝ) :
    ‖partialX (partialX b1A2HighCutoff) x y‖ ≤ b1A2HighCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2HighCutoff_secondOrder_bound).2.2.1 x y

lemma norm_partialY_b1A2HighCutoff_le (x y : ℝ) :
    ‖partialY b1A2HighCutoff x y‖ ≤ b1A2HighCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2HighCutoff_secondOrder_bound).2.2.2.1 x y

lemma norm_partialYY_b1A2HighCutoff_le (x y : ℝ) :
    ‖partialY (partialY b1A2HighCutoff) x y‖ ≤ b1A2HighCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2HighCutoff_secondOrder_bound).2.2.2.2.1 x y

lemma norm_partialXY_b1A2HighCutoff_le (x y : ℝ) :
    ‖partialY (partialX b1A2HighCutoff) x y‖ ≤ b1A2HighCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2HighCutoff_secondOrder_bound).2.2.2.2.2 x y

lemma norm_b1A2HighCutoff_le_one (x y : ℝ) : ‖b1A2HighCutoff x y‖ ≤ 1 := by
  rw [b1A2HighCutoff, Complex.norm_real, Real.norm_eq_abs, b1A2HighCutoffReal,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma norm_periodicB1A2_le_two {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖periodicB1A2 μ x y‖ ≤ 2 := by
  exact norm_firstFamilyB1A2_le_two hμ (2 * Real.pi * x) (2 * Real.pi * y)

lemma norm_periodicB1A2Dy_le_of_cutoff {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y) :
    ‖periodicB1A2Dy μ x y‖ ≤ 16 * firstFamilyB1A2C1 := by
  let a := Real.pi / 8
  let r := frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y)
  have hr : a ≤ r := pi_div_eight_le_frequencyRadius_of_cutoff hx hy hρ
  have ha : 0 < a := by dsimp [a]; positivity
  have hrpos : 0 < r := ha.trans_le hr
  have hxy : (2 * Real.pi * x, 2 * Real.pi * y) ≠ 0 :=
    periodic_kernel_point_ne_zero_of_radius_pos hrpos
  have hxθ : |2 * Real.pi * x| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hyθ : |2 * Real.pi * y| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hbase := norm_firstFamilyB1A2D1Y_le hμ hxθ hyθ hxy
  have hdiv : firstFamilyB1A2C1 / r ≤ firstFamilyB1A2C1 * a⁻¹ := by
    simpa only [pow_one] using
      (constant_div_frequencyRadius_pow_le (k := 1) firstFamilyB1A2C1_pos.le ha hr)
  have hsym : ‖firstFamilyB1A2D1Y μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
      firstFamilyB1A2C1 * a⁻¹ := hbase.trans hdiv
  rw [periodicB1A2Dy, norm_mul]
  have hc : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    2 * Real.pi * ‖firstFamilyB1A2D1Y μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
        2 * Real.pi * (firstFamilyB1A2C1 * a⁻¹) :=
      mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = 16 * firstFamilyB1A2C1 := by
      dsimp [a]
      field_simp [Real.pi_ne_zero]
      <;> ring

/-- The fixed mass-independent second-derivative bound for the high symbol. -/
noncomputable def b1A2HighSecondDerivativeBound : ℝ :=
  2 * b1A2HighCutoffSecondOrderBound +
    32 * b1A2HighCutoffSecondOrderBound * firstFamilyB1A2C1 +
      256 * firstFamilyB1A2C2

lemma b1A2HighSecondDerivativeBound_nonneg :
    0 ≤ b1A2HighSecondDerivativeBound := by
  unfold b1A2HighSecondDerivativeBound
  have hK := b1A2HighCutoffSecondOrderBound_nonneg
  have hC1 := firstFamilyB1A2C1_pos.le
  have hC2 := firstFamilyB1A2C2_pos.le
  positivity

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

lemma norm_b1A2HighSymbol_le_two {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2HighSymbol μ x y‖ ≤ 2 := by
  rw [b1A2HighSymbol, norm_mul]
  calc
    ‖b1A2HighCutoff x y‖ * ‖periodicB1A2 μ x y‖ ≤ 1 * 2 :=
      mul_le_mul (norm_b1A2HighCutoff_le_one x y) (norm_periodicB1A2_le_two hμ x y)
        (norm_nonneg _) zero_le_one
    _ = 2 := one_mul 2

/-- Norm bookkeeping for the four terms in a mixed second product derivative. -/
lemma norm_second_product_four_le {a b c d e f g h : ℂ}
    {K A B D : ℝ} (hK : 0 ≤ K)
    (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ A) (hc : ‖c‖ ≤ K) (hd : ‖d‖ ≤ B)
    (he : ‖e‖ ≤ K) (hf : ‖f‖ ≤ B) (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ D) :
    ‖a * b + c * d + e * f + g * h‖ ≤ K * A + K * B + K * B + 1 * D := by
  have ht : ‖a * b + c * d + e * f + g * h‖ ≤
      ‖a * b‖ + ‖c * d‖ + ‖e * f‖ + ‖g * h‖ := by
    calc
      ‖a * b + c * d + e * f + g * h‖ ≤ ‖a * b + c * d + e * f‖ + ‖g * h‖ :=
        norm_add_le _ _
      _ ≤ (‖a * b + c * d‖ + ‖e * f‖) + ‖g * h‖ :=
        add_le_add (norm_add_le _ _) (le_refl _)
      _ ≤ ((‖a * b‖ + ‖c * d‖) + ‖e * f‖) + ‖g * h‖ :=
        add_le_add (add_le_add (norm_add_le _ _) (le_refl _)) (le_refl _)
      _ = ‖a * b‖ + ‖c * d‖ + ‖e * f‖ + ‖g * h‖ := by ring
  have hab : ‖a‖ * ‖b‖ ≤ K * A :=
    mul_le_mul ha hb (norm_nonneg _) hK
  have hcd : ‖c‖ * ‖d‖ ≤ K * B :=
    mul_le_mul hc hd (norm_nonneg _) hK
  have hef : ‖e‖ * ‖f‖ ≤ K * B :=
    mul_le_mul he hf (norm_nonneg _) hK
  have hgh : ‖g‖ * ‖h‖ ≤ 1 * D :=
    mul_le_mul hg hh (norm_nonneg _) zero_le_one
  simp only [norm_mul] at ht
  exact ht.trans (add_le_add (add_le_add (add_le_add hab hcd) hef) hgh)

/-- The pure second derivative has the same bound after splitting its factor
`2` into two identical mixed-product terms. -/
lemma norm_second_product_three_le {a b c d g h : ℂ}
    {K A B D : ℝ} (hK : 0 ≤ K)
    (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ A) (hc : ‖c‖ ≤ K) (hd : ‖d‖ ≤ B)
    (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ D) :
    ‖a * b + 2 * c * d + g * h‖ ≤ K * A + K * B + K * B + 1 * D := by
  calc
    ‖a * b + 2 * c * d + g * h‖ = ‖a * b + c * d + c * d + g * h‖ := by
      congr 1
      ring
    _ ≤ _ := norm_second_product_four_le hK ha hb hc hd hc hd hg hh

lemma b1A2HighDyy_eq_zero_of_rho_lt {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2CutoffRho x y < (1 / 16 : ℝ)) : b1A2HighDyy μ x y = 0 := by
  rw [← partialY_b1A2HighDy hμ, ← partialY_b1A2HighSymbol hμ]
  have hopen : IsOpen {p : ℝ × ℝ | b1A2CutoffRho p.1 p.2 < (1 / 16 : ℝ)} :=
    isOpen_lt continuous_b1A2CutoffRho continuous_const
  have hev : Function.uncurry (partialY (b1A2HighSymbol μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    change fderiv ℝ (Function.uncurry (b1A2HighSymbol μ)) p (0, 1) = 0
    rw [(b1A2HighSymbol_eventuallyEq_zero hp).fderiv_eq]
    simp
  change fderiv ℝ (Function.uncurry (partialY (b1A2HighSymbol μ))) (x, y) (0, 1) = 0
  rw [hev.fderiv_eq]
  simp

lemma b1A2HighDxy_eq_zero_of_rho_lt {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2CutoffRho x y < (1 / 16 : ℝ)) : b1A2HighDxy μ x y = 0 := by
  rw [← partialY_b1A2HighDx hμ, ← partialX_b1A2HighSymbol hμ]
  have hopen : IsOpen {p : ℝ × ℝ | b1A2CutoffRho p.1 p.2 < (1 / 16 : ℝ)} :=
    isOpen_lt continuous_b1A2CutoffRho continuous_const
  have hev : Function.uncurry (partialX (b1A2HighSymbol μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    change fderiv ℝ (Function.uncurry (b1A2HighSymbol μ)) p (1, 0) = 0
    rw [(b1A2HighSymbol_eventuallyEq_zero hp).fderiv_eq]
    simp
  change fderiv ℝ (Function.uncurry (partialX (b1A2HighSymbol μ))) (x, y) (0, 1) = 0
  rw [hev.fderiv_eq]
  simp

/-- The exact product formula gives a mass-uniform bound on the centred
period square; the symbol vanishes below the cutoff. -/
lemma norm_b1A2HighDxx_le_of_centered {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    ‖b1A2HighDxx μ x y‖ ≤ b1A2HighSecondDerivativeBound := by
  by_cases hlow : b1A2CutoffRho x y < (1 / 16 : ℝ)
  · rw [b1A2HighDxx_eq_zero_of_rho_lt hμ hlow, norm_zero]
    exact b1A2HighSecondDerivativeBound_nonneg
  · have hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y := le_of_not_gt hlow
    unfold b1A2HighDxx
    calc
      ‖partialX (partialX b1A2HighCutoff) x y * periodicB1A2 μ x y +
          2 * partialX b1A2HighCutoff x y * periodicB1A2Dx μ x y +
          b1A2HighCutoff x y * periodicB1A2Dxx μ x y‖ ≤
          b1A2HighCutoffSecondOrderBound * 2 +
            b1A2HighCutoffSecondOrderBound * (16 * firstFamilyB1A2C1) +
            b1A2HighCutoffSecondOrderBound * (16 * firstFamilyB1A2C1) +
            1 * (256 * firstFamilyB1A2C2) :=
        norm_second_product_three_le b1A2HighCutoffSecondOrderBound_nonneg
          (norm_partialXX_b1A2HighCutoff_le x y) (norm_periodicB1A2_le_two hμ x y)
          (norm_partialX_b1A2HighCutoff_le x y)
          (norm_periodicB1A2Dx_le_of_cutoff hμ hx hy hρ)
          (norm_b1A2HighCutoff_le_one x y)
          (norm_periodicB1A2Dxx_le_of_cutoff hμ hx hy hρ)
      _ = b1A2HighSecondDerivativeBound := by
        unfold b1A2HighSecondDerivativeBound
        ring

lemma norm_b1A2HighDyy_le_of_centered {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    ‖b1A2HighDyy μ x y‖ ≤ b1A2HighSecondDerivativeBound := by
  by_cases hlow : b1A2CutoffRho x y < (1 / 16 : ℝ)
  · rw [b1A2HighDyy_eq_zero_of_rho_lt hμ hlow, norm_zero]
    exact b1A2HighSecondDerivativeBound_nonneg
  · have hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y := le_of_not_gt hlow
    unfold b1A2HighDyy
    calc
      ‖partialY (partialY b1A2HighCutoff) x y * periodicB1A2 μ x y +
          2 * partialY b1A2HighCutoff x y * periodicB1A2Dy μ x y +
          b1A2HighCutoff x y * periodicB1A2Dyy μ x y‖ ≤
          b1A2HighCutoffSecondOrderBound * 2 +
            b1A2HighCutoffSecondOrderBound * (16 * firstFamilyB1A2C1) +
            b1A2HighCutoffSecondOrderBound * (16 * firstFamilyB1A2C1) +
            1 * (256 * firstFamilyB1A2C2) :=
        norm_second_product_three_le b1A2HighCutoffSecondOrderBound_nonneg
          (norm_partialYY_b1A2HighCutoff_le x y) (norm_periodicB1A2_le_two hμ x y)
          (norm_partialY_b1A2HighCutoff_le x y)
          (norm_periodicB1A2Dy_le_of_cutoff hμ hx hy hρ)
          (norm_b1A2HighCutoff_le_one x y)
          (norm_periodicB1A2Dyy_le_of_cutoff hμ hx hy hρ)
      _ = b1A2HighSecondDerivativeBound := by
        unfold b1A2HighSecondDerivativeBound
        ring

lemma norm_b1A2HighDxy_le_of_centered {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    ‖b1A2HighDxy μ x y‖ ≤ b1A2HighSecondDerivativeBound := by
  by_cases hlow : b1A2CutoffRho x y < (1 / 16 : ℝ)
  · rw [b1A2HighDxy_eq_zero_of_rho_lt hμ hlow, norm_zero]
    exact b1A2HighSecondDerivativeBound_nonneg
  · have hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y := le_of_not_gt hlow
    unfold b1A2HighDxy
    calc
      ‖partialY (partialX b1A2HighCutoff) x y * periodicB1A2 μ x y +
          partialX b1A2HighCutoff x y * periodicB1A2Dy μ x y +
          partialY b1A2HighCutoff x y * periodicB1A2Dx μ x y +
          b1A2HighCutoff x y * periodicB1A2Dxy μ x y‖ ≤
          b1A2HighCutoffSecondOrderBound * 2 +
            b1A2HighCutoffSecondOrderBound * (16 * firstFamilyB1A2C1) +
            b1A2HighCutoffSecondOrderBound * (16 * firstFamilyB1A2C1) +
            1 * (256 * firstFamilyB1A2C2) :=
        norm_second_product_four_le b1A2HighCutoffSecondOrderBound_nonneg
          (norm_partialXY_b1A2HighCutoff_le x y) (norm_periodicB1A2_le_two hμ x y)
          (norm_partialX_b1A2HighCutoff_le x y)
          (norm_periodicB1A2Dy_le_of_cutoff hμ hx hy hρ)
          (norm_partialY_b1A2HighCutoff_le x y)
          (norm_periodicB1A2Dx_le_of_cutoff hμ hx hy hρ)
          (norm_b1A2HighCutoff_le_one x y)
          (norm_periodicB1A2Dxy_le_of_cutoff hμ hx hy hρ)
      _ = b1A2HighSecondDerivativeBound := by
        unfold b1A2HighSecondDerivativeBound
        ring

/-- Global pure-`x` second derivative estimate, uniform for every positive
mass. -/
theorem norm_b1A2HighDxx_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2HighDxx μ x y‖ ≤ b1A2HighSecondDerivativeBound := by
  have hdata := periodicMixedSecondOrder_b1A2HighSymbol hμ
  have hmx := contDiff_partialX (contDiff_b1A2HighSymbol hμ)
  rw [partialX_b1A2HighSymbol hμ] at hmx
  apply norm_le_of_periodic_two_of_centered
    (f := b1A2HighDxx μ) _ _ (fun u v hu hv => norm_b1A2HighDxx_le_of_centered hμ hu hv)
  · exact hdata.periodic_x_mx2
  · intro u
    rw [← partialX_b1A2HighDx hμ]
    exact periodicY_partialX (hmx.differentiable (by simp)) hdata.periodic_y_mx u

/-- Global pure-`y` second derivative estimate, with the same fixed bound. -/
theorem norm_b1A2HighDyy_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2HighDyy μ x y‖ ≤ b1A2HighSecondDerivativeBound := by
  have hm := contDiff_b1A2HighSymbol hμ
  have hmy := contDiff_partialY hm
  rw [partialY_b1A2HighSymbol hμ] at hmy
  have hpx : ∀ v, Function.Periodic (fun u => b1A2HighDy μ u v) 1 := by
    intro v
    rw [← partialY_b1A2HighSymbol hμ]
    exact periodicX_partialY (hm.differentiable (by simp))
      (periodic_x_b1A2HighSymbol μ) v
  have hpy : ∀ u, Function.Periodic (b1A2HighDy μ u) 1 := by
    intro u
    rw [← partialY_b1A2HighSymbol hμ]
    exact periodicY_partialY (hm.differentiable (by simp))
      (periodic_y_b1A2HighSymbol μ) u
  apply norm_le_of_periodic_two_of_centered
    (f := b1A2HighDyy μ) _ _ (fun u v hu hv => norm_b1A2HighDyy_le_of_centered hμ hu hv)
  · intro v
    rw [← partialY_b1A2HighDy hμ]
    exact periodicX_partialY (hmy.differentiable (by simp)) hpx v
  · intro u
    rw [← partialY_b1A2HighDy hμ]
    exact periodicY_partialY (hmy.differentiable (by simp)) hpy u

/-- Global mixed second derivative estimate, again with the same fixed bound. -/
theorem norm_b1A2HighDxy_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2HighDxy μ x y‖ ≤ b1A2HighSecondDerivativeBound := by
  have hdata := periodicMixedSecondOrder_b1A2HighSymbol hμ
  have hmx := contDiff_partialX (contDiff_b1A2HighSymbol hμ)
  rw [partialX_b1A2HighSymbol hμ] at hmx
  apply norm_le_of_periodic_two_of_centered
    (f := b1A2HighDxy μ) _ _ (fun u v hu hv => norm_b1A2HighDxy_le_of_centered hμ hu hv)
  · intro v
    rw [← partialY_b1A2HighDx hμ]
    exact periodicX_partialY (hmx.differentiable (by simp)) hdata.periodic_x_mx v
  · intro u
    rw [← partialY_b1A2HighDx hμ]
    exact periodicY_partialY (hmx.differentiable (by simp)) hdata.periodic_y_mx u

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

/-- The exact mass-independent constant supplied by the second-order
summability theorem for the high cutoff symbol. -/
noncomputable def b1A2HighL1Bound : ℝ :=
  2 + (b1A2HighSecondDerivativeBound / (2 * Real.pi) ^ 2 +
      b1A2HighSecondDerivativeBound / (2 * Real.pi) ^ 2) *
        (∑' n : ℤ, quadraticWeightSecondOrder n) +
    ((∑' n : TwoIndex, quadraticWeightSecondOrder (n 0) *
        quadraticWeightSecondOrder (n 1)) +
      (2 * Real.pi)⁻¹ ^ 4 * b1A2HighSecondDerivativeBound ^ 2) / 2

/-- **Quantitative absolute summability of the actual high-cutoff kernel.**
The same real constant works for every positive mass `μ`; the theorem concerns
only `b1A2HighSymbol`, not the complementary low-frequency symbol. -/
theorem summable_periodicKernel2_b1A2HighSymbol_and_tsum_le {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (b1A2HighSymbol μ)) ∧
      (∑' n : TwoIndex, ‖periodicKernel2 (b1A2HighSymbol μ) n‖) ≤
        b1A2HighL1Bound := by
  unfold b1A2HighL1Bound
  apply summable_periodicKernel2_secondOrder_and_tsum_le
    (periodicMixedSecondOrder_b1A2HighSymbol hμ) (by norm_num : (0 : ℝ) ≤ 2)
    b1A2HighSecondDerivativeBound_nonneg b1A2HighSecondDerivativeBound_nonneg
  · intro x _ y _
    exact norm_b1A2HighSymbol_le_two hμ x y
  · intro x _ y _
    exact norm_b1A2HighDxx_le hμ x y
  · intro x _ y _
    exact norm_b1A2HighDyy_le hμ x y
  · intro x _ y _
    exact norm_b1A2HighDxy_le hμ x y

end
end SquareIce.MassiveMultiplier
