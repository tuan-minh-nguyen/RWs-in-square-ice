import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowModelZeroUncutRiesz

/-!
# First cutoff-derivative correction on a physical dyadic shell

This module estimates the complete first summand of
`b1A2CutoffCorrectionXXXDyadicResidual`, namely the term with two derivatives
on the local Riesz factor and one on the literal cutoff difference.  The scalar
transition derivative is bounded by compactness on `[0,1]` and constancy
outside it.  On the transition annulus the sine-radial identities give
`|rho_x| <= 2*pi*sqrt(rho)` and hence a `2^j` cutoff derivative estimate.
Together with the annular second-Riesz bound and the centered support area,
this proves a mass-uniform `2^j` period-`L1` estimate and its third-oscillation
Fourier consequence.  The second- and third-cutoff-derivative summands are
retained explicitly in `...eq_first_add_remaining`; no full correction bound,
`thm:main`, `celall`, or `qip` is claimed.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

lemma exists_abs_deriv_smoothTransition_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont : Continuous (deriv Real.smoothTransition) :=
    hs.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hcont.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (deriv Real.smoothTransition 0)).trans
    (hC 0 ⟨le_rfl, by norm_num⟩)
  refine ⟨C, hC0, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · simpa only [Real.norm_eq_abs] using hC x hx
  · have hx' : x < 0 ∨ 1 < x := by
      rcases lt_or_ge x 0 with h | h
      · exact Or.inl h
      · exact Or.inr (lt_of_not_ge fun hle => hx ⟨h, hle⟩)
    have hz : deriv Real.smoothTransition x = 0 := by
      rcases hx' with hx' | hx'
      · have heq : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          filter_upwards [gt_mem_nhds hx'] with t ht
          exact Real.smoothTransition.zero_of_nonpos ht.le
        rw [heq.deriv_eq]
        exact deriv_const x 0
      · have heq : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
          filter_upwards [lt_mem_nhds hx'] with t ht
          exact Real.smoothTransition.one_of_one_le ht.le
        rw [heq.deriv_eq]
        exact deriv_const x 1
    rw [hz, abs_zero]
    exact hC0

lemma hasDerivAt_sin_pi_mul (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t))
      (Real.pi * Real.cos (Real.pi * x)) x := by
  convert (Real.hasDerivAt_sin (Real.pi * x)).comp x
    ((hasDerivAt_id x).const_mul Real.pi) using 1 <;>
    first | rfl | ring

lemma hasDerivAt_b1A2LowCutoffRho_x (x y : ℝ) :
    HasDerivAt (fun t => b1A2LowCutoffRho t y)
      (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)) x := by
  have h := (hasDerivAt_sin_pi_mul x).mul (hasDerivAt_sin_pi_mul x)
  have hc : HasDerivAt (fun _ : ℝ => Real.sin (Real.pi * y) ^ 2) 0 x :=
    hasDerivAt_const x _
  have hh := h.add hc
  unfold b1A2LowCutoffRho
  convert hh using 1 <;>
    first | rfl | (funext t; simp [pow_two]) | ring

lemma hasDerivAt_b1A2LowDyadicHighCutoffReal_x (j : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => b1A2LowDyadicHighCutoffReal j t y)
      (deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)))) x := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hS : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition
        (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)))
      (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) :=
    (hs.differentiable (by simp)).differentiableAt.hasDerivAt
  have hq := ((hasDerivAt_b1A2LowCutoffRho_x x y).const_mul
    (8 * (4 : ℝ) ^ j)).sub_const (1 / 2 : ℝ)
  unfold b1A2LowDyadicHighCutoffReal
  convert hS.comp x hq using 1 <;> rfl

lemma partialX_b1A2LowDyadicCutoff_formula (j : ℕ) :
    partialX (b1A2LowDyadicCutoff j) = fun x y =>
      (((-(deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))))) : ℝ) : ℂ) := by
  funext x y
  rw [partialX_eq_deriv ((contDiff_b1A2LowDyadicCutoff j).differentiable (by simp))]
  have hreal := (hasDerivAt_const x (1 : ℝ)).sub
    (hasDerivAt_b1A2LowDyadicHighCutoffReal_x j x y)
  have hc := hreal.ofReal_comp
  unfold b1A2LowDyadicCutoff b1A2LowDyadicCutoffReal
  simp only [Pi.sub_apply] at hc
  rw [hc.deriv]
  push_cast
  ring


/-- The first cutoff derivative has the physical dyadic scale `2^j`. -/
lemma norm_partialX_b1A2LowDyadicCutoff_le_of_shell {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    (j : ℕ) {x y : ℝ}
    (hρ : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialX (b1A2LowDyadicCutoff j) x y‖ ≤
      4 * Real.sqrt 3 * Real.pi * C * (2 : ℝ) ^ j := by
  have hρ0 : 0 ≤ b1A2LowCutoffRho x y := by
    unfold b1A2LowCutoffRho
    positivity
  have hq : 0 < (2 : ℝ) ^ j := by positivity
  have hB0 : 0 ≤ Real.sqrt 3 / (4 * (2 : ℝ) ^ j) := by positivity
  have hq2 : 0 < ((2 : ℝ) ^ j) ^ 2 := by positivity
  have hrhoq : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2 := by
    apply (le_div_iff₀ hq2).2
    rw [← four_pow_eq_two_pow_sq]
    simpa only [mul_comm] using hρ
  have hBsq : (Real.sqrt 3 / (4 * (2 : ℝ) ^ j)) ^ 2 =
      (3 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp [hq.ne']
    ring
  have hsqrt : Real.sqrt (b1A2LowCutoffRho x y) ≤
      Real.sqrt 3 / (4 * (2 : ℝ) ^ j) := by
    apply Real.sqrt_le_iff.2
    refine ⟨hB0, ?_⟩
    rw [hBsq]
    exact hrhoq
  have hsin : |Real.sin (Real.pi * x)| ≤ Real.sqrt (b1A2LowCutoffRho x y) := by
    have hle : Real.sin (Real.pi * x) ^ 2 ≤ b1A2LowCutoffRho x y := by
      unfold b1A2LowCutoffRho
      nlinarith [sq_nonneg (Real.sin (Real.pi * y))]
    calc
      |Real.sin (Real.pi * x)| = Real.sqrt (Real.sin (Real.pi * x) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (b1A2LowCutoffRho x y) := Real.sqrt_le_sqrt hle
  rw [partialX_b1A2LowDyadicCutoff_formula]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  calc
    |(-(deriv Real.smoothTransition
        (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)))))| =
        8 * (4 : ℝ) ^ j * (2 * Real.pi) *
          |deriv Real.smoothTransition
            (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))| *
          |Real.sin (Real.pi * x)| * |Real.cos (Real.pi * x)| := by
      simp only [abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * (4 : ℝ) ^ j),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      ring
    _ ≤ 8 * (4 : ℝ) ^ j * (2 * Real.pi) * C *
          Real.sqrt (b1A2LowCutoffRho x y) * 1 := by
      gcongr
      · exact hC _
      · exact Real.abs_cos_le_one _
    _ ≤ 8 * (4 : ℝ) ^ j * (2 * Real.pi) * C *
          (Real.sqrt 3 / (4 * (2 : ℝ) ^ j)) * 1 := by
      gcongr
    _ = 4 * Real.sqrt 3 * Real.pi * C * (2 : ℝ) ^ j := by
      rw [four_pow_eq_two_pow_sq]
      field_simp [hq.ne']
      ring


lemma partialX_b1A2LowDyadicCutoff_eq_zero_of_outer (j : ℕ) {x y : ℝ}
    (h : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    partialX (b1A2LowDyadicCutoff j) x y = 0 := by
  rw [partialX_b1A2LowDyadicCutoff_formula]
  have ht : 1 < 8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ) := by
    nlinarith
  have heq : Real.smoothTransition =ᶠ[𝓝
      (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))]
      (fun _ => (1 : ℝ)) := by
    filter_upwards [lt_mem_nhds ht] with t ht'
    exact Real.smoothTransition.one_of_one_le ht'.le
  have hd : deriv Real.smoothTransition
      (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) = 0 := by
    rw [heq.deriv_eq]
    exact deriv_const _ 1
  dsimp only
  rw [hd]
  norm_num

/-- The first cutoff-difference derivative has the exact shell support. -/
lemma partialX_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus
    (j : ℕ) {x y : ℝ} (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y = 0 := by
  by_cases ho : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
  · have hi : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y < (1 / 16 : ℝ) :=
      lt_of_not_ge (fun hi => hx ⟨ho, hi⟩)
    let U : Set (ℝ × ℝ) := {p |
      (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho p.1 p.2 < (1 / 16 : ℝ)}
    have hU : IsOpen U := isOpen_lt (continuous_const.mul
      (contDiff_b1A2LowCutoffRho.continuous)) continuous_const
    apply partialX_zero_congr_phase
    filter_upwards [hU.mem_nhds hi] with p hp
    exact b1A2LowDyadicCutoff_sub_eq_zero_of_inner j hp
  · have ho' : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y :=
      lt_of_not_ge ho
    let U : Set (ℝ × ℝ) := {p |
      (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho p.1 p.2}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul
      (contDiff_b1A2LowCutoffRho.continuous))
    apply partialX_zero_congr_phase
    filter_upwards [hU.mem_nhds ho'] with p hp
    exact b1A2LowDyadicCutoff_sub_eq_zero_of_outer j hp

/-- The complete first cutoff-derivative summand of the pure outer shell. -/
def b1A2FirstCutoffCorrectionXXXDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  3 * (2 * b1A2LocalRieszDxx μ x y) *
    partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y

lemma b1A2FirstCutoffCorrectionXXXDyadicResidual_eq_zero_of_not_mem_annulus
    (μ : ℝ) (j : ℕ) {x y : ℝ}
    (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    b1A2FirstCutoffCorrectionXXXDyadicResidual μ j x y = 0 := by
  rw [b1A2FirstCutoffCorrectionXXXDyadicResidual,
    partialX_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus j hx, mul_zero]

lemma abs_lt_b1A2LowCoreAreaRadius_of_four_pow_sin_sq_le {N : ℕ} {x : ℝ}
    (hx : |x| ≤ 1 / 2)
    (h : (4 : ℝ) ^ N * Real.sin (Real.pi * x) ^ 2 ≤ 3 / 16) :
    |x| < b1A2LowCoreAreaRadius N := by
  let q : ℝ := (2 : ℝ) ^ N
  have hq : 0 < q := by dsimp [q]; positivity
  have hpow : (4 : ℝ) ^ N = q ^ 2 := four_pow_eq_two_pow_sq N
  have harg : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc
      Real.pi * |x| ≤ Real.pi * (1 / 2) :=
        mul_le_mul_of_nonneg_left hx Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hJ := Real.mul_abs_le_abs_sin harg
  have habs : 2 * |x| ≤ |Real.sin (Real.pi * x)| := by
    calc
      2 * |x| = 2 / Real.pi * |Real.pi * x| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        field_simp [Real.pi_ne_zero]
      _ ≤ _ := hJ
  have hJsquare := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |x|) habs 2
  have hquad : 4 * x ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by
    nlinarith [sq_abs x, sq_abs (Real.sin (Real.pi * x))]
  change |x| < 1 / (2 * q)
  by_contra hn
  have hxr : 1 / (2 * q) ≤ |x| := le_of_not_gt hn
  have hxrsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (2 * q)) hxr 2
  have hmain : 4 * q ^ 2 * x ^ 2 ≤ 3 / 16 := by
    calc
      4 * q ^ 2 * x ^ 2 = q ^ 2 * (4 * x ^ 2) := by ring
      _ ≤ q ^ 2 * Real.sin (Real.pi * x) ^ 2 :=
        mul_le_mul_of_nonneg_left hquad (sq_nonneg q)
      _ ≤ 3 / 16 := by rwa [← hpow]
  have hone : (1 : ℝ) ≤ 3 / 16 := by
    calc
      (1 : ℝ) = 4 * q ^ 2 * (1 / (2 * q)) ^ 2 := by
        field_simp [hq.ne'] <;> norm_num
      _ ≤ 4 * q ^ 2 * |x| ^ 2 := by
        apply mul_le_mul_of_nonneg_left hxrsq (by positivity)
      _ = 4 * q ^ 2 * x ^ 2 := by rw [sq_abs]
      _ ≤ 3 / 16 := hmain
  norm_num at hone

lemma b1A2FirstCutoffCorrectionXXXDyadicResidual_eq_zero_of_radius_le_x
    {μ : ℝ} {j : ℕ} {x y : ℝ}
    (hr : b1A2LowCoreAreaRadius j ≤ |x|) (hx : |x| ≤ 1 / 2) :
    b1A2FirstCutoffCorrectionXXXDyadicResidual μ j x y = 0 := by
  apply b1A2FirstCutoffCorrectionXXXDyadicResidual_eq_zero_of_not_mem_annulus
  intro hm
  apply (not_lt_of_ge hr)
  apply abs_lt_b1A2LowCoreAreaRadius_of_four_pow_sin_sq_le hx
  exact (mul_le_mul_of_nonneg_left
    (show Real.sin (Real.pi * x) ^ 2 ≤ b1A2LowCutoffRho x y by
      unfold b1A2LowCutoffRho
      nlinarith [sq_nonneg (Real.sin (Real.pi * y))]) (by positivity)).trans hm.1

lemma b1A2FirstCutoffCorrectionXXXDyadicResidual_eq_zero_of_radius_le_y
    {μ : ℝ} {j : ℕ} {x y : ℝ}
    (hr : b1A2LowCoreAreaRadius j ≤ |y|) (hy : |y| ≤ 1 / 2) :
    b1A2FirstCutoffCorrectionXXXDyadicResidual μ j x y = 0 := by
  apply b1A2FirstCutoffCorrectionXXXDyadicResidual_eq_zero_of_not_mem_annulus
  intro hm
  apply (not_lt_of_ge hr)
  apply abs_lt_b1A2LowCoreAreaRadius_of_four_pow_sin_sq_le hy
  exact (mul_le_mul_of_nonneg_left
    (show Real.sin (Real.pi * y) ^ 2 ≤ b1A2LowCutoffRho x y by
      unfold b1A2LowCutoffRho
      nlinarith [sq_nonneg (Real.sin (Real.pi * x))]) (by positivity)).trans hm.1


lemma partialX_b1A2LowDyadicCutoff_sub_formula (j : ℕ) :
    partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) = fun x y =>
      partialX (b1A2LowDyadicCutoff j) x y -
        partialX (b1A2LowDyadicCutoff (j + 1)) x y := by
  funext x y
  have hj := contDiff_b1A2LowDyadicCutoff j
  have hk := contDiff_b1A2LowDyadicCutoff (j + 1)
  have hd : Differentiable ℝ (Function.uncurry (fun u v =>
      b1A2LowDyadicCutoff j u v - b1A2LowDyadicCutoff (j + 1) u v)) :=
    (hj.sub hk).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  rw [show (fun t => b1A2LowDyadicCutoff j t y -
      b1A2LowDyadicCutoff (j + 1) t y) =
      (fun t => b1A2LowDyadicCutoff j t y) -
        (fun t => b1A2LowDyadicCutoff (j + 1) t y) by funext t; rfl]
  exact ((hasDerivAt_partialX (hj.differentiable (by simp)) x y).sub
    (hasDerivAt_partialX (hk.differentiable (by simp)) x y)).deriv

lemma norm_partialX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    (j : ℕ) {x y : ℝ} (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y‖ ≤
      12 * Real.sqrt 3 * Real.pi * C * (2 : ℝ) ^ j := by
  rw [partialX_b1A2LowDyadicCutoff_sub_formula j]
  have hj := norm_partialX_b1A2LowDyadicCutoff_le_of_shell hC0 hC j hm.1
  have hq : 0 < (2 : ℝ) ^ j := by positivity
  have hK : 0 ≤ 4 * Real.sqrt 3 * Real.pi * C * (2 : ℝ) ^ j := by positivity
  have hnext : ‖partialX (b1A2LowDyadicCutoff (j + 1)) x y‖ ≤
      8 * Real.sqrt 3 * Real.pi * C * (2 : ℝ) ^ j := by
    by_cases hn : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
    · have h := norm_partialX_b1A2LowDyadicCutoff_le_of_shell hC0 hC (j + 1) hn
      rw [pow_succ] at h
      nlinarith [Real.sqrt_nonneg (3 : ℝ), Real.pi_pos]
    · have hzero := partialX_b1A2LowDyadicCutoff_eq_zero_of_outer (j + 1)
        (lt_of_not_ge hn)
      rw [hzero, norm_zero]
      positivity
  calc
    ‖partialX (b1A2LowDyadicCutoff j) x y -
        partialX (b1A2LowDyadicCutoff (j + 1)) x y‖ ≤
        ‖partialX (b1A2LowDyadicCutoff j) x y‖ +
        ‖partialX (b1A2LowDyadicCutoff (j + 1)) x y‖ := norm_sub_le _ _
    _ ≤ 12 * Real.sqrt 3 * Real.pi * C * (2 : ℝ) ^ j := by
      nlinarith [Real.sqrt_nonneg (3 : ℝ), Real.pi_pos]

/-- Pointwise shell control for the complete first cutoff correction. -/
theorem norm_b1A2FirstCutoffCorrectionXXXDyadicResidual_le {C μ : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    (hμ : 0 < μ) (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j)
    (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖b1A2FirstCutoffCorrectionXXXDyadicResidual μ j x y‖ ≤
      11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C *
        (4 : ℝ) ^ j * (2 : ℝ) ^ j := by
  by_cases hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · have hxc : |x| ≤ (1 / 2 : ℝ) := hx.trans (b1A2LowCoreAreaRadius_le_half j)
    have hyc : |y| ≤ (1 / 2 : ℝ) := hy.trans (b1A2LowCoreAreaRadius_le_half j)
    have hρ0 : 0 ≤ b1A2LowCutoffRho x y := by
      unfold b1A2LowCutoffRho
      positivity
    have hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ) := by
      calc
        b1A2LowCutoffRho x y ≤ (4 : ℝ) ^ j * b1A2LowCutoffRho x y := by
          have hone : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          nlinarith
        _ ≤ (3 / 16 : ℝ) := hm.1
    have hD := b1A2LocalDenominator_support_lower hμ hxc hyc hρ
    have hquad := quadratic_mul_norm_b1A2LocalRieszDxx_le_of_denominator hμ hD
    have hbpos := b1A2UncutRieszSingularRadius_pos j
    obtain ⟨hqlo, _⟩ := quadratic_bounds_of_mem_b1A2LowModelZeroDyadicAnnulus
      hxc hyc hm
    have hb2 : (b1A2UncutRieszSingularRadius j) ^ 2 ≤ x ^ 2 + y ^ 2 := by
      rw [b1A2UncutRieszSingularRadius_sq]
      exact hqlo
    have hr : ‖b1A2LocalRieszDxx μ x y‖ ≤
        (5 / 2 : ℝ) * (2 * Real.pi) ^ 2 /
          (b1A2UncutRieszSingularRadius j) ^ 2 := by
      apply (le_div_iff₀ (pow_pos hbpos 2)).2
      calc
        ‖b1A2LocalRieszDxx μ x y‖ * (b1A2UncutRieszSingularRadius j) ^ 2 ≤
            ‖b1A2LocalRieszDxx μ x y‖ * (x ^ 2 + y ^ 2) :=
          mul_le_mul_of_nonneg_left hb2 (norm_nonneg _)
        _ = (x ^ 2 + y ^ 2) * ‖b1A2LocalRieszDxx μ x y‖ := mul_comm _ _
        _ ≤ (5 / 2 : ℝ) * (2 * Real.pi) ^ 2 := hquad
    have hδ := norm_partialX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus hC0 hC j hm
    unfold b1A2FirstCutoffCorrectionXXXDyadicResidual
    calc
      ‖3 * (2 * b1A2LocalRieszDxx μ x y) *
          partialX (fun u v => b1A2LowDyadicCutoff j u v -
            b1A2LowDyadicCutoff (j + 1) u v) x y‖ =
          6 * ‖b1A2LocalRieszDxx μ x y‖ *
            ‖partialX (fun u v => b1A2LowDyadicCutoff j u v -
              b1A2LowDyadicCutoff (j + 1) u v) x y‖ := by
        simp only [norm_mul, norm_ofNat]
        ring
      _ ≤ 6 * ((5 / 2 : ℝ) * (2 * Real.pi) ^ 2 /
            (b1A2UncutRieszSingularRadius j) ^ 2) *
          (12 * Real.sqrt 3 * Real.pi * C * (2 : ℝ) ^ j) := by
        gcongr
      _ = 11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C *
          (4 : ℝ) ^ j * (2 : ℝ) ^ j := by
        rw [b1A2UncutRieszSingularRadius_sq]
        have hq : (4 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
        field_simp [Real.pi_ne_zero, hq]
        ring
  · rw [b1A2FirstCutoffCorrectionXXXDyadicResidual_eq_zero_of_not_mem_annulus μ j hm,
      norm_zero]
    positivity


lemma periodic_x_b1A2LocalRieszDxx {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    Function.Periodic (fun x => b1A2LocalRieszDxx μ x y) 1 := by
  have hR := contDiff_b1A2LocalRiesz hμ
  have hDx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDx μ)) := by
    rw [← partialX_b1A2LocalRiesz hμ]
    exact contDiff_partialX hR
  rw [← partialX_b1A2LocalRieszDx hμ]
  apply periodicX_partialX (hDx.differentiable (by simp))
  intro z
  rw [← partialX_b1A2LocalRiesz hμ]
  exact periodicX_partialX (hR.differentiable (by simp))
    (periodic_x_b1A2LocalRiesz μ) z

lemma periodic_y_b1A2LocalRieszDxx {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    Function.Periodic (b1A2LocalRieszDxx μ x) 1 := by
  have hR := contDiff_b1A2LocalRiesz hμ
  have hDx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDx μ)) := by
    rw [← partialX_b1A2LocalRiesz hμ]
    exact contDiff_partialX hR
  rw [← partialX_b1A2LocalRieszDx hμ]
  apply periodicY_partialX (hDx.differentiable (by simp))
  intro z
  rw [← partialX_b1A2LocalRiesz hμ]
  exact periodicY_partialX (hR.differentiable (by simp))
    (periodic_y_b1A2LocalRiesz μ) z

lemma smoothPeriodicLow_b1A2FirstCutoffCorrectionXXXDyadicResidual_periodic
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    (∀ y, Function.Periodic
      (fun x => b1A2FirstCutoffCorrectionXXXDyadicResidual μ j x y) 1) ∧
    (∀ x, Function.Periodic
      (b1A2FirstCutoffCorrectionXXXDyadicResidual μ j x) 1) := by
  have hχ : ContDiff ℝ ∞ (Function.uncurry (fun u v =>
      b1A2LowDyadicCutoff j u v - b1A2LowDyadicCutoff (j + 1) u v)) :=
    (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))
  have hdχ := hχ.differentiable (by simp)
  have hxχ (y : ℝ) : Function.Periodic
      (fun x => partialX (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v) x y) 1 :=
    periodicX_partialX hdχ (fun z => periodicLow_sub
      (periodic_x_b1A2LowDyadicCutoff j z)
      (periodic_x_b1A2LowDyadicCutoff (j + 1) z)) y
  have hyχ (x : ℝ) : Function.Periodic
      (partialX (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v) x) 1 :=
    periodicY_partialX hdχ (fun z => periodicLow_sub
      (periodic_y_b1A2LowDyadicCutoff j z)
      (periodic_y_b1A2LowDyadicCutoff (j + 1) z)) x
  constructor
  · intro y
    exact (periodicLow_mul (periodicLow_const 3) (periodicLow_mul
      (periodicLow_const 2) (periodic_x_b1A2LocalRieszDxx hμ y))).mul (hxχ y)
  · intro x
    exact (periodicLow_mul (periodicLow_const 3) (periodicLow_mul
      (periodicLow_const 2) (periodic_y_b1A2LocalRieszDxx hμ x))).mul (hyχ x)

lemma contDiff_b1A2FirstCutoffCorrectionXXXDyadicResidual {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry
      (b1A2FirstCutoffCorrectionXXXDyadicResidual μ j)) := by
  have hR := contDiff_b1A2LocalRiesz hμ
  have hDx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDx μ)) := by
    rw [← partialX_b1A2LocalRiesz hμ]
    exact contDiff_partialX hR
  have hDxx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDxx μ)) := by
    rw [← partialX_b1A2LocalRieszDx hμ]
    exact contDiff_partialX hDx
  have hχ : ContDiff ℝ ∞ (Function.uncurry (fun u v =>
      b1A2LowDyadicCutoff j u v - b1A2LowDyadicCutoff (j + 1) u v)) :=
    (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))
  exact (contDiff_const.mul (contDiff_const.mul hDxx)).mul (contDiff_partialX hχ)

/-- A fixed, proved majorant for the derivative of Mathlib's scalar transition. -/
noncomputable def b1A2SmoothTransitionDerivBound : ℝ :=
  Classical.choose exists_abs_deriv_smoothTransition_le

lemma b1A2SmoothTransitionDerivBound_nonneg : 0 ≤ b1A2SmoothTransitionDerivBound :=
  (Classical.choose_spec exists_abs_deriv_smoothTransition_le).1

lemma abs_deriv_b1A2SmoothTransition_le (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ b1A2SmoothTransitionDerivBound :=
  (Classical.choose_spec exists_abs_deriv_smoothTransition_le).2 t

/-- **Mass- and shell-uniform first cutoff correction.** -/
theorem periodicL1Norm_b1A2FirstCutoffCorrectionXXXDyadicResidual_le {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (b1A2FirstCutoffCorrectionXXXDyadicResidual μ j) ≤
      11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j := by
  let C : ℝ := 11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
    b1A2SmoothTransitionDerivBound * (4 : ℝ) ^ j * (2 : ℝ) ^ j
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hr : 0 ≤ r := (b1A2LowCoreAreaRadius_pos j).le
  have hrhalf : r ≤ 1 / 2 := b1A2LowCoreAreaRadius_le_half j
  have hp := smoothPeriodicLow_b1A2FirstCutoffCorrectionXXXDyadicResidual_periodic hμ j
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := b1A2FirstCutoffCorrectionXXXDyadicResidual μ j) hp.1 hp.2 hr hrhalf
    (fun _ _ hx hxc => b1A2FirstCutoffCorrectionXXXDyadicResidual_eq_zero_of_radius_le_x
      hx hxc)
    (fun _ _ hy hyc => b1A2FirstCutoffCorrectionXXXDyadicResidual_eq_zero_of_radius_le_y
      hy hyc)
    (fun _ _ hx hy => norm_b1A2FirstCutoffCorrectionXXXDyadicResidual_le
      b1A2SmoothTransitionDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le hμ j hx hy)
  calc
    periodicL1Norm (b1A2FirstCutoffCorrectionXXXDyadicResidual μ j) ≤ 4 * C * r ^ 2 := h
    _ = 11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j := by
      dsimp [C, r, b1A2LowCoreAreaRadius]
      rw [four_pow_eq_two_pow_sq]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [hq]
      ring


/-- The selected summand is literally the first term of the existing cutoff
correction; the two higher-cutoff-derivative terms remain separate. -/
theorem b1A2CutoffCorrectionXXXDyadicResidual_eq_first_add_remaining
    (μ : ℝ) (j : ℕ) (x y : ℝ) :
    b1A2CutoffCorrectionXXXDyadicResidual μ j x y =
      b1A2FirstCutoffCorrectionXXXDyadicResidual μ j x y +
        (3 * (2 * b1A2LocalRieszDx μ x y) *
            partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
              b1A2LowDyadicCutoff (j + 1) u v)) x y +
          (2 * b1A2LocalRiesz μ x y) *
            partialX (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
              b1A2LowDyadicCutoff (j + 1) u v))) x y) := by
  unfold b1A2CutoffCorrectionXXXDyadicResidual
    b1A2FirstCutoffCorrectionXXXDyadicResidual
  ring

/-- Every Fourier coefficient of the first cutoff correction inherits its
literal period-`L1` majorant. -/
theorem norm_periodicKernel2_b1A2FirstCutoffCorrectionXXXDyadicResidual_le
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n : TwoIndex) :
    ‖periodicKernel2 (b1A2FirstCutoffCorrectionXXXDyadicResidual μ j) n‖ ≤
      11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j := by
  exact (norm_periodicKernel2_le_periodicL1Norm
    (contDiff_b1A2FirstCutoffCorrectionXXXDyadicResidual hμ j).continuous n).trans
      (periodicL1Norm_b1A2FirstCutoffCorrectionXXXDyadicResidual_le hμ j)

/-- **First cutoff shell contribution after third oscillation.** -/
theorem norm_periodicKernel2_b1A2FirstCutoffCorrectionXXXDyadicResidual_div_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 0 ≠ 0) (hscale : R ≤ |(n 0 : ℝ)|) :
    ‖periodicKernel2 (b1A2FirstCutoffCorrectionXXXDyadicResidual μ j) n /
        (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3‖ ≤
      1440 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * b1A2SmoothTransitionDerivBound *
        (2 : ℝ) ^ j / R ^ 3 := by
  rw [norm_div, norm_pow, norm_fourier_denominator]
  have hnum := norm_periodicKernel2_b1A2FirstCutoffCorrectionXXXDyadicResidual_le hμ j n
  calc
    ‖periodicKernel2 (b1A2FirstCutoffCorrectionXXXDyadicResidual μ j) n‖ /
        (2 * Real.pi * |(n 0 : ℝ)|) ^ 3 ≤
        (11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
          b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j) /
          (2 * Real.pi * |(n 0 : ℝ)|) ^ 3 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
          b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j) /
          (2 * Real.pi * R) ^ 3 := by
      apply div_le_div_of_nonneg_left (by
        have hC := b1A2SmoothTransitionDerivBound_nonneg
        positivity) (by positivity)
      gcongr
    _ = 1440 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * b1A2SmoothTransitionDerivBound *
        (2 : ℝ) ^ j / R ^ 3 := by
      field_simp [Real.pi_ne_zero, hR.ne']
      ring

end
end SquareIce.MassiveMultiplier
