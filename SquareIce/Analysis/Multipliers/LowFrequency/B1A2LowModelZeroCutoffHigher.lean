import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowModelZeroCutoffFirst

/-!
# Higher cutoff derivatives on a physical dyadic shell

This module continues `CutoffFirst` with the literal second and third pure-`x`
cutoff derivatives.  Scalar transition derivatives of every positive order
have proved compact/global majorants.  The radial sine formulas give the exact
chain-rule summands used below; no numerical transition bound is assumed.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

/-- Every positive iterated derivative of the scalar transition is globally
bounded.  On `[0,1]` this is compactness; outside, local constancy makes the
whole iterated derivative zero. -/
lemma exists_abs_iteratedDeriv_smoothTransition_le (n : ℕ) (hn : n ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv n Real.smoothTransition x| ≤ C := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont : Continuous (iteratedDeriv n Real.smoothTransition) :=
    hs.continuous_iteratedDeriv n
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hcont.continuousOn
  have hC0 : 0 ≤ C :=
    (norm_nonneg (iteratedDeriv n Real.smoothTransition 0)).trans
      (hC 0 ⟨le_rfl, by norm_num⟩)
  refine ⟨C, hC0, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · simpa only [Real.norm_eq_abs] using hC x hx
  · have hx' : x < 0 ∨ 1 < x := by
      rcases lt_or_ge x 0 with h | h
      · exact Or.inl h
      · exact Or.inr (lt_of_not_ge fun hle => hx ⟨h, hle⟩)
    have hz : iteratedDeriv n Real.smoothTransition x = 0 := by
      rcases hx' with hx' | hx'
      · have heq : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          filter_upwards [gt_mem_nhds hx'] with t ht
          exact Real.smoothTransition.zero_of_nonpos ht.le
        rw [heq.iteratedDeriv_eq n, iteratedDeriv_const, if_neg hn]
      · have heq : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
          filter_upwards [lt_mem_nhds hx'] with t ht
          exact Real.smoothTransition.one_of_one_le ht.le
        rw [heq.iteratedDeriv_eq n, iteratedDeriv_const, if_neg hn]
    rw [hz, abs_zero]
    exact hC0

/-- A proved global majorant for the second scalar transition derivative. -/
noncomputable def b1A2SmoothTransitionSecondDerivBound : ℝ :=
  Classical.choose (exists_abs_iteratedDeriv_smoothTransition_le 2 (by norm_num))

lemma b1A2SmoothTransitionSecondDerivBound_nonneg :
    0 ≤ b1A2SmoothTransitionSecondDerivBound :=
  (Classical.choose_spec
    (exists_abs_iteratedDeriv_smoothTransition_le 2 (by norm_num))).1

lemma abs_iteratedDeriv_two_smoothTransition_le (t : ℝ) :
    |iteratedDeriv 2 Real.smoothTransition t| ≤
      b1A2SmoothTransitionSecondDerivBound :=
  (Classical.choose_spec
    (exists_abs_iteratedDeriv_smoothTransition_le 2 (by norm_num))).2 t

/-- A proved global majorant for the third scalar transition derivative. -/
noncomputable def b1A2SmoothTransitionThirdDerivBound : ℝ :=
  Classical.choose (exists_abs_iteratedDeriv_smoothTransition_le 3 (by norm_num))

lemma b1A2SmoothTransitionThirdDerivBound_nonneg :
    0 ≤ b1A2SmoothTransitionThirdDerivBound :=
  (Classical.choose_spec
    (exists_abs_iteratedDeriv_smoothTransition_le 3 (by norm_num))).1

lemma abs_iteratedDeriv_three_smoothTransition_le (t : ℝ) :
    |iteratedDeriv 3 Real.smoothTransition t| ≤
      b1A2SmoothTransitionThirdDerivBound :=
  (Classical.choose_spec
    (exists_abs_iteratedDeriv_smoothTransition_le 3 (by norm_num))).2 t

lemma hasDerivAt_iteratedDeriv_smoothTransition (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n Real.smoothTransition)
      (iteratedDeriv (n + 1) Real.smoothTransition x) x := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd := (hs.differentiable_iteratedDeriv n (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n) x).hasDerivAt
  simpa only [iteratedDeriv_succ] using hd

lemma hasDerivAt_cos_pi_mul (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
      (-Real.pi * Real.sin (Real.pi * x)) x := by
  convert (Real.hasDerivAt_cos (Real.pi * x)).comp x
    ((hasDerivAt_id x).const_mul Real.pi) using 1 <;>
    first | rfl | ring

/-- Exact second radial derivative in the first coordinate. -/
lemma hasDerivAt_b1A2LowCutoffRho_xx (x y : ℝ) :
    HasDerivAt
      (fun t : ℝ => 2 * Real.pi * Real.sin (Real.pi * t) *
        Real.cos (Real.pi * t))
      (2 * Real.pi ^ 2 *
        (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2)) x := by
  have h := ((hasDerivAt_sin_pi_mul x).mul (hasDerivAt_cos_pi_mul x)).const_mul
    (2 * Real.pi)
  convert h using 1 <;>
    first | rfl | (funext t; simp only [Pi.mul_apply]; ring) | ring

/-- Exact third radial derivative in the first coordinate. -/
lemma hasDerivAt_b1A2LowCutoffRho_xxx (x y : ℝ) :
    HasDerivAt
      (fun t : ℝ => 2 * Real.pi ^ 2 *
        (Real.cos (Real.pi * t) ^ 2 - Real.sin (Real.pi * t) ^ 2))
      (-8 * Real.pi ^ 3 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)) x := by
  have h := (((hasDerivAt_cos_pi_mul x).pow 2).sub
    ((hasDerivAt_sin_pi_mul x).pow 2)).const_mul (2 * Real.pi ^ 2)
  simp only [pow_one, Nat.cast_ofNat, Nat.reduceSub] at h
  convert h using 1 <;>
    first | rfl | (funext t; simp only [Pi.pow_apply, Pi.sub_apply]; ring) | ring

lemma b1A2LowCutoffRho_xxx_eq (x : ℝ) :
    -8 * Real.pi ^ 3 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) =
      -4 * Real.pi ^ 2 *
        (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)) := by
  ring



lemma iteratedDeriv_smoothTransition_eq_zero_of_one_lt {n : ℕ} (hn : n ≠ 0)
    {x : ℝ} (hx : 1 < x) : iteratedDeriv n Real.smoothTransition x = 0 := by
  have heq : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    exact Real.smoothTransition.one_of_one_le ht.le
  rw [heq.iteratedDeriv_eq n, iteratedDeriv_const, if_neg hn]

/-- Radial sine inequality in the form used by every cutoff order. -/
lemma abs_b1A2LowCutoffRho_x_le (x y : ℝ) :
    |2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)| ≤
      2 * Real.pi * Real.sqrt (b1A2LowCutoffRho x y) := by
  have hsin : |Real.sin (Real.pi * x)| ≤ Real.sqrt (b1A2LowCutoffRho x y) := by
    have hle : Real.sin (Real.pi * x) ^ 2 ≤ b1A2LowCutoffRho x y := by
      unfold b1A2LowCutoffRho
      nlinarith [sq_nonneg (Real.sin (Real.pi * y))]
    calc
      |Real.sin (Real.pi * x)| = Real.sqrt (Real.sin (Real.pi * x) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (b1A2LowCutoffRho x y) := Real.sqrt_le_sqrt hle
  calc
    |2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)| =
        2 * Real.pi * |Real.sin (Real.pi * x)| * |Real.cos (Real.pi * x)| := by
      simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    _ ≤ 2 * Real.pi * Real.sqrt (b1A2LowCutoffRho x y) * 1 := by
      gcongr
      exact Real.abs_cos_le_one _
    _ = 2 * Real.pi * Real.sqrt (b1A2LowCutoffRho x y) := by ring

lemma sqrt_b1A2LowCutoffRho_le_of_shell {j : ℕ} {x y : ℝ}
    (hρ : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    Real.sqrt (b1A2LowCutoffRho x y) ≤ Real.sqrt 3 / (4 * (2 : ℝ) ^ j) := by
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
  apply Real.sqrt_le_iff.2
  refine ⟨hB0, ?_⟩
  rw [hBsq]
  exact hrhoq

/-- Scaled first radial derivative on the outer part of shell `j`. -/
lemma abs_scaled_b1A2LowCutoffRho_x_le_of_shell {j : ℕ} {x y : ℝ}
    (hρ : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    |8 * (4 : ℝ) ^ j *
      (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))| ≤
      4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j := by
  have hq : 0 < (2 : ℝ) ^ j := by positivity
  calc
    _ = 8 * (4 : ℝ) ^ j *
        |2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * (4 : ℝ) ^ j)]
    _ ≤ 8 * (4 : ℝ) ^ j *
        (2 * Real.pi * (Real.sqrt 3 / (4 * (2 : ℝ) ^ j))) := by
      gcongr
      exact (abs_b1A2LowCutoffRho_x_le x y).trans
        (mul_le_mul_of_nonneg_left (sqrt_b1A2LowCutoffRho_le_of_shell hρ)
          (by positivity))
    _ = 4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j := by
      rw [four_pow_eq_two_pow_sq]
      field_simp [hq.ne']
      ring

lemma abs_scaled_b1A2LowCutoffRho_xx_le (j : ℕ) (x : ℝ) :
    |8 * (4 : ℝ) ^ j * (2 * Real.pi ^ 2 *
      (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2))| ≤
      16 * Real.pi ^ 2 * (4 : ℝ) ^ j := by
  calc
    _ = 8 * (4 : ℝ) ^ j * (2 * Real.pi ^ 2) *
        |Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2| := by
      simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * (4 : ℝ) ^ j),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 2)]
      ring
    _ ≤ 8 * (4 : ℝ) ^ j * (2 * Real.pi ^ 2) * 1 := by
      gcongr
      exact abs_cos_sq_sub_sin_sq_le_one _
    _ = 16 * Real.pi ^ 2 * (4 : ℝ) ^ j := by ring

/-- Literal second derivative of one dyadic low cutoff. -/
lemma partialXX_b1A2LowDyadicCutoff_formula (j : ℕ) :
    partialX (partialX (b1A2LowDyadicCutoff j)) = fun x y =>
      ((-((iteratedDeriv 2 Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))) ^ 2 +
        deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi ^ 2 *
              (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2))))) : ℝ) : ℂ) := by
  funext x y
  have hj := contDiff_b1A2LowDyadicCutoff j
  have hd : Differentiable ℝ (Function.uncurry (fun u v =>
      (((-(deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho u v - (1 / 2 : ℝ)) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * u) * Real.cos (Real.pi * u))))) : ℝ) : ℂ))) := by
    rw [← partialX_b1A2LowDyadicCutoff_formula]
    exact (contDiff_partialX hj).differentiable (by simp)
  rw [partialX_b1A2LowDyadicCutoff_formula, partialX_eq_deriv hd]
  have hq := ((hasDerivAt_b1A2LowCutoffRho_x x y).const_mul
    (8 * (4 : ℝ) ^ j)).sub_const (1 / 2 : ℝ)
  have hS := (hasDerivAt_iteratedDeriv_smoothTransition 1
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))).comp x hq
  simp only [Function.comp_def, iteratedDeriv_one, Nat.reduceAdd] at hS
  have hρ := (hasDerivAt_b1A2LowCutoffRho_xx x y).const_mul (8 * (4 : ℝ) ^ j)
  have hc := (hS.mul hρ).neg.ofReal_comp
  simp only [Pi.neg_apply, Pi.mul_apply] at hc
  rw [hc.deriv]
  push_cast
  ring


lemma partialXX_b1A2LowDyadicCutoff_eq_zero_of_outer (j : ℕ) {x y : ℝ}
    (h : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    partialX (partialX (b1A2LowDyadicCutoff j)) x y = 0 := by
  have ht : 1 < 8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ) := by
    nlinarith
  have h2 := iteratedDeriv_smoothTransition_eq_zero_of_one_lt (n := 2) (by norm_num) ht
  have h1 := iteratedDeriv_smoothTransition_eq_zero_of_one_lt (n := 1) (by norm_num) ht
  have h1' : deriv Real.smoothTransition
      (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) = 0 := by
    rw [← iteratedDeriv_one]
    exact h1
  rw [partialXX_b1A2LowDyadicCutoff_formula]
  simp only [h2, h1', zero_mul, mul_zero, add_zero, neg_zero, Complex.ofReal_zero]

/-- Pointwise second cutoff derivative bound, with arbitrary proved majorants
for the first two scalar transition derivatives. -/
lemma norm_partialXX_b1A2LowDyadicCutoff_le_of_shell {C1 C2 : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (j : ℕ) {x y : ℝ}
    (hρ : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialX (partialX (b1A2LowDyadicCutoff j)) x y‖ ≤
      (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j := by
  have hA := abs_scaled_b1A2LowCutoffRho_x_le_of_shell hρ
  have hB := abs_scaled_b1A2LowCutoffRho_xx_le j x
  rw [partialXX_b1A2LowDyadicCutoff_formula]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  calc
    |-(iteratedDeriv 2 Real.smoothTransition _ *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))) ^ 2 +
        deriv Real.smoothTransition _ *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi ^ 2 *
              (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2))))| ≤
        |iteratedDeriv 2 Real.smoothTransition _ *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))) ^ 2| +
        |deriv Real.smoothTransition _ *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi ^ 2 *
              (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2)))| := by
      exact (abs_neg _).trans_le (abs_add_le _ _)
    _ = |iteratedDeriv 2 Real.smoothTransition _| *
          |8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))| ^ 2 +
        |deriv Real.smoothTransition _| *
          |8 * (4 : ℝ) ^ j *
            (2 * Real.pi ^ 2 *
              (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2))| := by
      rw [abs_mul, abs_mul, abs_pow]
    _ ≤ C2 * (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) ^ 2 +
          C1 * (16 * Real.pi ^ 2 * (4 : ℝ) ^ j) := by
      gcongr
      · exact hC2 _
      · exact hC1 _
    _ = (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j := by
      rw [four_pow_eq_two_pow_sq]
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring

/-- Literal third derivative of one dyadic low cutoff. -/
lemma partialXXX_b1A2LowDyadicCutoff_formula (j : ℕ) :
    partialX (partialX (partialX (b1A2LowDyadicCutoff j))) = fun x y =>
      ((-((iteratedDeriv 3 Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))) ^ 3 +
        3 * iteratedDeriv 2 Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi ^ 2 *
              (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2))) +
        deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
          (8 * (4 : ℝ) ^ j *
            (-8 * Real.pi ^ 3 * Real.sin (Real.pi * x) *
              Real.cos (Real.pi * x))))) : ℝ) : ℂ) := by
  funext x y
  have hj := contDiff_b1A2LowDyadicCutoff j
  have hd : Differentiable ℝ (Function.uncurry (fun u v =>
      ((-((iteratedDeriv 2 Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho u v - (1 / 2 : ℝ)) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * u) * Real.cos (Real.pi * u))) ^ 2 +
        deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho u v - (1 / 2 : ℝ)) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi ^ 2 *
              (Real.cos (Real.pi * u) ^ 2 - Real.sin (Real.pi * u) ^ 2))))) : ℝ) : ℂ))) := by
    rw [← partialXX_b1A2LowDyadicCutoff_formula]
    exact (contDiff_partialX (contDiff_partialX hj)).differentiable (by simp)
  rw [partialXX_b1A2LowDyadicCutoff_formula, partialX_eq_deriv hd]
  have hq := ((hasDerivAt_b1A2LowCutoffRho_x x y).const_mul
    (8 * (4 : ℝ) ^ j)).sub_const (1 / 2 : ℝ)
  have hS1 := (hasDerivAt_iteratedDeriv_smoothTransition 1
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))).comp x hq
  have hS2 := (hasDerivAt_iteratedDeriv_smoothTransition 2
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))).comp x hq
  simp only [Function.comp_def, iteratedDeriv_one, Nat.reduceAdd] at hS1 hS2
  have hρx := (hasDerivAt_b1A2LowCutoffRho_xx x y).const_mul (8 * (4 : ℝ) ^ j)
  have hρxx := (hasDerivAt_b1A2LowCutoffRho_xxx x y).const_mul (8 * (4 : ℝ) ^ j)
  have hc := ((hS2.mul (hρx.pow 2)).add (hS1.mul hρxx)).neg.ofReal_comp
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
    pow_one, Nat.cast_ofNat, Nat.reduceSub] at hc
  rw [hc.deriv]
  push_cast
  ring


lemma partialX_sub_of_contDiff {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialX (fun x y => f x y - g x y) = fun x y => partialX f x y - partialX g x y := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (fun x y => f x y - g x y)) :=
    (hf.sub hg).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  rw [show (fun t => f t y - g t y) = (fun t => f t y) - (fun t => g t y) by
    funext t; rfl]
  exact ((hasDerivAt_partialX (hf.differentiable (by simp)) x y).sub
    (hasDerivAt_partialX (hg.differentiable (by simp)) x y)).deriv

lemma partialXX_b1A2LowDyadicCutoff_sub_formula (j : ℕ) :
    partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) = fun x y =>
      partialX (partialX (b1A2LowDyadicCutoff j)) x y -
        partialX (partialX (b1A2LowDyadicCutoff (j + 1))) x y := by
  rw [partialX_b1A2LowDyadicCutoff_sub_formula]
  exact partialX_sub_of_contDiff (contDiff_partialX (contDiff_b1A2LowDyadicCutoff j))
    (contDiff_partialX (contDiff_b1A2LowDyadicCutoff (j + 1)))

/-- The second cutoff-difference derivative has the expected `4^j` shell
control. -/
lemma norm_partialXX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus {C1 C2 : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (j : ℕ) {x y : ℝ} (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y‖ ≤
      5 * (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j := by
  rw [partialXX_b1A2LowDyadicCutoff_sub_formula j]
  have hj := norm_partialXX_b1A2LowDyadicCutoff_le_of_shell
    hC10 hC20 hC1 hC2 j hm.1
  have hK : 0 ≤ (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j := by positivity
  have hnext : ‖partialX (partialX (b1A2LowDyadicCutoff (j + 1))) x y‖ ≤
      4 * ((48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j) := by
    by_cases hn : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
    · have h := norm_partialXX_b1A2LowDyadicCutoff_le_of_shell
        hC10 hC20 hC1 hC2 (j + 1) hn
      rw [show (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j by rw [pow_succ]; ring] at h
      convert h using 1 <;> ring
    · have hzero := partialXX_b1A2LowDyadicCutoff_eq_zero_of_outer (j + 1)
        (lt_of_not_ge hn)
      rw [hzero, norm_zero]
      positivity
  calc
    _ ≤ ‖partialX (partialX (b1A2LowDyadicCutoff j)) x y‖ +
        ‖partialX (partialX (b1A2LowDyadicCutoff (j + 1))) x y‖ := norm_sub_le _ _
    _ ≤ 5 * (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j := by
      nlinarith [sq_nonneg Real.pi]

lemma partialXXX_b1A2LowDyadicCutoff_eq_zero_of_outer (j : ℕ) {x y : ℝ}
    (h : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    partialX (partialX (partialX (b1A2LowDyadicCutoff j))) x y = 0 := by
  have ht : 1 < 8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ) := by
    nlinarith
  have h3 := iteratedDeriv_smoothTransition_eq_zero_of_one_lt (n := 3) (by norm_num) ht
  have h2 := iteratedDeriv_smoothTransition_eq_zero_of_one_lt (n := 2) (by norm_num) ht
  have h1 := iteratedDeriv_smoothTransition_eq_zero_of_one_lt (n := 1) (by norm_num) ht
  have h1' : deriv Real.smoothTransition
      (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) = 0 := by
    rw [← iteratedDeriv_one]
    exact h1
  rw [partialXXX_b1A2LowDyadicCutoff_formula]
  simp only [h3, h2, h1', zero_mul, mul_zero, add_zero, neg_zero, Complex.ofReal_zero]

/-- Pointwise third cutoff derivative bound. -/
lemma norm_partialXXX_b1A2LowDyadicCutoff_le_of_shell {C1 C2 C3 : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (j : ℕ) {x y : ℝ}
    (hρ : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialX (partialX (partialX (b1A2LowDyadicCutoff j))) x y‖ ≤
      (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3 := by
  have hA := abs_scaled_b1A2LowCutoffRho_x_le_of_shell hρ
  have hB := abs_scaled_b1A2LowCutoffRho_xx_le j x
  have hq : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hq3 : (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ j) ^ 3 := by
    have hp : 0 ≤ ((2 : ℝ) ^ j) * (((2 : ℝ) ^ j) - 1) * (((2 : ℝ) ^ j) + 1) := by
      positivity
    nlinarith
  have hD : |8 * (4 : ℝ) ^ j *
      (-8 * Real.pi ^ 3 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))| ≤
      16 * Real.sqrt 3 * Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3 := by
    calc
      _ = 4 * Real.pi ^ 2 * |8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))| := by
        rw [show 8 * (4 : ℝ) ^ j *
          (-8 * Real.pi ^ 3 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)) =
          -4 * Real.pi ^ 2 * (8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))) by ring]
        rw [abs_mul]
        have hc : |-4 * Real.pi ^ 2| = 4 * Real.pi ^ 2 := by
          norm_num [abs_mul, abs_of_pos Real.pi_pos]
        rw [hc]
      _ ≤ 4 * Real.pi ^ 2 * (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) := by gcongr
      _ = 16 * Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j := by ring
      _ ≤ 16 * Real.sqrt 3 * Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3 := by gcongr
  let s1 : ℝ := deriv Real.smoothTransition
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))
  let s2 : ℝ := iteratedDeriv 2 Real.smoothTransition
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))
  let s3 : ℝ := iteratedDeriv 3 Real.smoothTransition
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))
  let A : ℝ := 8 * (4 : ℝ) ^ j *
    (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))
  let B : ℝ := 8 * (4 : ℝ) ^ j * (2 * Real.pi ^ 2 *
    (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2))
  let D : ℝ := 8 * (4 : ℝ) ^ j *
    (-8 * Real.pi ^ 3 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))
  have hs1 : |s1| ≤ C1 := hC1 _
  have hs2 : |s2| ≤ C2 := hC2 _
  have hs3 : |s3| ≤ C3 := hC3 _
  have hA' : |A| ≤ 4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j := hA
  have hB' : |B| ≤ 16 * Real.pi ^ 2 * (4 : ℝ) ^ j := hB
  have hD' : |D| ≤ 16 * Real.sqrt 3 * Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3 := hD
  rw [partialXXX_b1A2LowDyadicCutoff_formula]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  change |-(s3 * A ^ 3 + 3 * s2 * A * B + s1 * D)| ≤ _
  have e1 : |s3 * A ^ 3| = |s3| * |A| ^ 3 := by rw [abs_mul, abs_pow]
  have e2 : |3 * s2 * A * B| = 3 * |s2| * |A| * |B| := by
    rw [abs_mul, abs_mul, abs_mul]
    norm_num
  have e3 : |s1 * D| = |s1| * |D| := by rw [abs_mul]
  calc
    _ ≤ (|s3 * A ^ 3| + |3 * s2 * A * B|) + |s1 * D| := by
      rw [abs_neg]
      calc
        |s3 * A ^ 3 + 3 * s2 * A * B + s1 * D| ≤
            |s3 * A ^ 3 + 3 * s2 * A * B| + |s1 * D| := abs_add_le _ _
        _ ≤ (|s3 * A ^ 3| + |3 * s2 * A * B|) + |s1 * D| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ = |s3| * |A| ^ 3 + 3 * |s2| * |A| * |B| + |s1| * |D| := by
      rw [e1, e2, e3]
    _ ≤ C3 * (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) ^ 3 +
        3 * C2 * (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) *
          (16 * Real.pi ^ 2 * (4 : ℝ) ^ j) +
        C1 * (16 * Real.sqrt 3 * Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3) := by
      gcongr
    _ = (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3 := by
      have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3' : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
        calc
          _ = (Real.sqrt 3) ^ 2 * Real.sqrt 3 := by ring
          _ = 3 * Real.sqrt 3 := by rw [hs]
      rw [four_pow_eq_two_pow_sq]
      ring_nf
      rw [hs3']
      ring

lemma partialXXX_b1A2LowDyadicCutoff_sub_formula (j : ℕ) :
    partialX (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) = fun x y =>
      partialX (partialX (partialX (b1A2LowDyadicCutoff j))) x y -
        partialX (partialX (partialX (b1A2LowDyadicCutoff (j + 1)))) x y := by
  rw [partialXX_b1A2LowDyadicCutoff_sub_formula]
  exact partialX_sub_of_contDiff
    (contDiff_partialX (contDiff_partialX (contDiff_b1A2LowDyadicCutoff j)))
    (contDiff_partialX (contDiff_partialX (contDiff_b1A2LowDyadicCutoff (j + 1))))

lemma norm_partialXXX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus {C1 C2 C3 : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (j : ℕ) {x y : ℝ} (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖partialX (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) x y‖ ≤
      9 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3 := by
  rw [partialXXX_b1A2LowDyadicCutoff_sub_formula j]
  have hj := norm_partialXXX_b1A2LowDyadicCutoff_le_of_shell
    hC10 hC20 hC30 hC1 hC2 hC3 j hm.1
  have hnext : ‖partialX (partialX (partialX (b1A2LowDyadicCutoff (j + 1)))) x y‖ ≤
      8 * ((192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3) := by
    by_cases hn : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
    · have h := norm_partialXXX_b1A2LowDyadicCutoff_le_of_shell
        hC10 hC20 hC30 hC1 hC2 hC3 (j + 1) hn
      rw [show (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j by rw [pow_succ]; ring] at h
      convert h using 1 <;> ring
    · have hzero := partialXXX_b1A2LowDyadicCutoff_eq_zero_of_outer (j + 1)
        (lt_of_not_ge hn)
      rw [hzero, norm_zero]
      positivity
  exact (norm_sub_le _ _).trans (by nlinarith [hj, hnext])


/-- Any annulus-supported symbol has the two centered-square support laws. -/
lemma eq_zero_of_radius_le_x_of_zero_off_annulus (m : ℝ → ℝ → ℂ) (j : ℕ)
    (hz : ∀ {x y : ℝ}, (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j → m x y = 0)
    {x y : ℝ} (hr : b1A2LowCoreAreaRadius j ≤ |x|) (hx : |x| ≤ 1 / 2) : m x y = 0 := by
  apply hz
  intro hm
  apply (not_lt_of_ge hr)
  apply abs_lt_b1A2LowCoreAreaRadius_of_four_pow_sin_sq_le hx
  exact (mul_le_mul_of_nonneg_left
    (show Real.sin (Real.pi * x) ^ 2 ≤ b1A2LowCutoffRho x y by
      unfold b1A2LowCutoffRho
      nlinarith [sq_nonneg (Real.sin (Real.pi * y))]) (by positivity)).trans hm.1

lemma eq_zero_of_radius_le_y_of_zero_off_annulus (m : ℝ → ℝ → ℂ) (j : ℕ)
    (hz : ∀ {x y : ℝ}, (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j → m x y = 0)
    {x y : ℝ} (hr : b1A2LowCoreAreaRadius j ≤ |y|) (hy : |y| ≤ 1 / 2) : m x y = 0 := by
  apply hz
  intro hm
  apply (not_lt_of_ge hr)
  apply abs_lt_b1A2LowCoreAreaRadius_of_four_pow_sin_sq_le hy
  exact (mul_le_mul_of_nonneg_left
    (show Real.sin (Real.pi * y) ^ 2 ≤ b1A2LowCutoffRho x y by
      unfold b1A2LowCutoffRho
      nlinarith [sq_nonneg (Real.sin (Real.pi * x))]) (by positivity)).trans hm.1

lemma partialXX_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus
    (j : ℕ) {x y : ℝ} (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y = 0 := by
  by_cases ho : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
  · have hi : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y < (1 / 16 : ℝ) :=
      lt_of_not_ge (fun hi => hx ⟨ho, hi⟩)
    let U : Set (ℝ × ℝ) := {p |
      (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho p.1 p.2 < (1 / 16 : ℝ)}
    have hU : IsOpen U := isOpen_lt (continuous_const.mul
      (contDiff_b1A2LowCutoffRho.continuous)) continuous_const
    apply partialX_zero_congr_phase
    filter_upwards [hU.mem_nhds hi] with p hp
    exact partialX_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus j
      (fun hm => (not_lt_of_ge hm.2) hp)
  · have ho' : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y := lt_of_not_ge ho
    let U : Set (ℝ × ℝ) := {p |
      (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho p.1 p.2}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul
      (contDiff_b1A2LowCutoffRho.continuous))
    apply partialX_zero_congr_phase
    filter_upwards [hU.mem_nhds ho'] with p hp
    exact partialX_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus j
      (fun hm => (not_lt_of_ge hm.1) hp)

/-- Literal residual summand with two cutoff derivatives. -/
def b1A2SecondCutoffCorrectionXXXDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  3 * (2 * b1A2LocalRieszDx μ x y) *
    partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y

lemma b1A2SecondCutoffCorrectionXXXDyadicResidual_eq_zero_of_not_mem_annulus
    (μ : ℝ) (j : ℕ) {x y : ℝ}
    (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    b1A2SecondCutoffCorrectionXXXDyadicResidual μ j x y = 0 := by
  rw [b1A2SecondCutoffCorrectionXXXDyadicResidual,
    partialXX_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus j hx, mul_zero]

lemma periodic_x_b1A2LocalRieszDx {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    Function.Periodic (fun x => b1A2LocalRieszDx μ x y) 1 := by
  rw [← partialX_b1A2LocalRiesz hμ]
  exact periodicX_partialX ((contDiff_b1A2LocalRiesz hμ).differentiable (by simp))
    (periodic_x_b1A2LocalRiesz μ) y

lemma periodic_y_b1A2LocalRieszDx {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    Function.Periodic (b1A2LocalRieszDx μ x) 1 := by
  rw [← partialX_b1A2LocalRiesz hμ]
  exact periodicY_partialX ((contDiff_b1A2LocalRiesz hμ).differentiable (by simp))
    (periodic_y_b1A2LocalRiesz μ) x

lemma smoothPeriodicLow_b1A2SecondCutoffCorrectionXXXDyadicResidual_periodic
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    (∀ y, Function.Periodic
      (fun x => b1A2SecondCutoffCorrectionXXXDyadicResidual μ j x y) 1) ∧
    (∀ x, Function.Periodic
      (b1A2SecondCutoffCorrectionXXXDyadicResidual μ j x) 1) := by
  have hχ : ContDiff ℝ ∞ (Function.uncurry (fun u v =>
      b1A2LowDyadicCutoff j u v - b1A2LowDyadicCutoff (j + 1) u v)) :=
    (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))
  have hχ1 := contDiff_partialX hχ
  have hp0x (z : ℝ) : Function.Periodic (fun u =>
      b1A2LowDyadicCutoff j u z - b1A2LowDyadicCutoff (j + 1) u z) 1 :=
    periodicLow_sub (periodic_x_b1A2LowDyadicCutoff j z)
      (periodic_x_b1A2LowDyadicCutoff (j + 1) z)
  have hp0y (z : ℝ) : Function.Periodic (fun v =>
      b1A2LowDyadicCutoff j z v - b1A2LowDyadicCutoff (j + 1) z v) 1 :=
    periodicLow_sub (periodic_y_b1A2LowDyadicCutoff j z)
      (periodic_y_b1A2LowDyadicCutoff (j + 1) z)
  have hp1x := periodicX_partialX (hχ.differentiable (by simp)) hp0x
  have hp1y := periodicY_partialX (hχ.differentiable (by simp)) hp0y
  have hp2x := periodicX_partialX (hχ1.differentiable (by simp)) hp1x
  have hp2y := periodicY_partialX (hχ1.differentiable (by simp)) hp1y
  constructor
  · intro y
    exact (periodicLow_mul (periodicLow_const 3) (periodicLow_mul
      (periodicLow_const 2) (periodic_x_b1A2LocalRieszDx hμ y))).mul (hp2x y)
  · intro x
    exact (periodicLow_mul (periodicLow_const 3) (periodicLow_mul
      (periodicLow_const 2) (periodic_y_b1A2LocalRieszDx hμ x))).mul (hp2y x)

lemma contDiff_b1A2SecondCutoffCorrectionXXXDyadicResidual {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) : ContDiff ℝ ∞ (Function.uncurry
      (b1A2SecondCutoffCorrectionXXXDyadicResidual μ j)) := by
  have hR := contDiff_b1A2LocalRiesz hμ
  have hDx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDx μ)) := by
    rw [← partialX_b1A2LocalRiesz hμ]
    exact contDiff_partialX hR
  have hχ : ContDiff ℝ ∞ (Function.uncurry (fun u v =>
      b1A2LowDyadicCutoff j u v - b1A2LowDyadicCutoff (j + 1) u v)) :=
    (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))
  exact (contDiff_const.mul (contDiff_const.mul hDx)).mul
    (contDiff_partialX (contDiff_partialX hχ))

/-- Euclidean shell-radius consequence of the first angular Riesz estimate. -/
lemma norm_b1A2LocalRieszDx_le_of_mem_annulus {μ : ℝ} (hμ : 0 < μ)
    {j : ℕ} {x y : ℝ} (hxc : |x| ≤ (1 / 2 : ℝ)) (hyc : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖b1A2LocalRieszDx μ x y‖ ≤ (2 * Real.pi) ^ 2 /
      b1A2UncutRieszSingularRadius j := by
  have hρ0 : 0 ≤ b1A2LowCutoffRho x y := by unfold b1A2LowCutoffRho; positivity
  have hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ) := by
    calc
      _ ≤ (4 : ℝ) ^ j * b1A2LowCutoffRho x y := by
        have hone : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      _ ≤ _ := hm.1
  have hD := b1A2LocalDenominator_support_lower hμ hxc hyc hρ
  have hL := l1Radius_mul_norm_b1A2LocalRieszDx_le_of_denominator hμ hD
  obtain ⟨hqlo, _⟩ := quadratic_bounds_of_mem_b1A2LowModelZeroDyadicAnnulus hxc hyc hm
  have hbpos := b1A2UncutRieszSingularRadius_pos j
  have hb : b1A2UncutRieszSingularRadius j ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
    apply (Real.le_sqrt hbpos.le (by positivity)).2
    rw [b1A2UncutRieszSingularRadius_sq]
    exact hqlo
  have hs : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y,
      mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  apply (le_div_iff₀ hbpos).2
  calc
    ‖b1A2LocalRieszDx μ x y‖ * b1A2UncutRieszSingularRadius j ≤
        (|x| + |y|) * ‖b1A2LocalRieszDx μ x y‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hb.trans hs) (norm_nonneg _)
    _ ≤ (2 * Real.pi) ^ 2 := hL

/-- Pointwise mass-uniform bound for the literal second cutoff residual. -/
theorem norm_b1A2SecondCutoffCorrectionXXXDyadicResidual_le {C1 C2 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hμ : 0 < μ) (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j) (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖b1A2SecondCutoffCorrectionXXXDyadicResidual μ j x y‖ ≤
      240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        ((2 : ℝ) ^ j) ^ 3 := by
  by_cases hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · have hxc := hx.trans (b1A2LowCoreAreaRadius_le_half j)
    have hyc := hy.trans (b1A2LowCoreAreaRadius_le_half j)
    have hR := norm_b1A2LocalRieszDx_le_of_mem_annulus hμ hxc hyc hm
    have hδ := norm_partialXX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
      hC10 hC20 hC1 hC2 j hm
    unfold b1A2SecondCutoffCorrectionXXXDyadicResidual
    calc
      _ = 6 * ‖b1A2LocalRieszDx μ x y‖ *
          ‖partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
            b1A2LowDyadicCutoff (j + 1) u v)) x y‖ := by
        simp only [norm_mul, norm_ofNat]
        ring
      _ ≤ 6 * ((2 * Real.pi) ^ 2 / b1A2UncutRieszSingularRadius j) *
          (5 * (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j) := by
        have hbpos := b1A2UncutRieszSingularRadius_pos j
        gcongr
      _ = 240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
          ((2 : ℝ) ^ j) ^ 3 := by
        rw [b1A2UncutRieszSingularRadius, four_pow_eq_two_pow_sq]
        have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
        field_simp [Real.pi_ne_zero, hq]
        ring
  · rw [b1A2SecondCutoffCorrectionXXXDyadicResidual_eq_zero_of_not_mem_annulus μ j hm,
      norm_zero]
    positivity

/-- Mass- and shell-uniform `L1` bound for the second cutoff correction. -/
theorem periodicL1Norm_b1A2SecondCutoffCorrectionXXXDyadicResidual_le {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (b1A2SecondCutoffCorrectionXXXDyadicResidual μ j) ≤
      240 * (48 * b1A2SmoothTransitionSecondDerivBound +
        16 * b1A2SmoothTransitionDerivBound) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        (2 : ℝ) ^ j := by
  let C : ℝ := 240 * (48 * b1A2SmoothTransitionSecondDerivBound +
    16 * b1A2SmoothTransitionDerivBound) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
      ((2 : ℝ) ^ j) ^ 3
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hp := smoothPeriodicLow_b1A2SecondCutoffCorrectionXXXDyadicResidual_periodic hμ j
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := b1A2SecondCutoffCorrectionXXXDyadicResidual μ j) hp.1 hp.2
    (b1A2LowCoreAreaRadius_pos j).le (b1A2LowCoreAreaRadius_le_half j)
    (fun _ _ hx hxc => eq_zero_of_radius_le_x_of_zero_off_annulus _ j
      (fun h => b1A2SecondCutoffCorrectionXXXDyadicResidual_eq_zero_of_not_mem_annulus μ j h)
      hx hxc)
    (fun _ _ hy hyc => eq_zero_of_radius_le_y_of_zero_off_annulus _ j
      (fun h => b1A2SecondCutoffCorrectionXXXDyadicResidual_eq_zero_of_not_mem_annulus μ j h)
      hy hyc)
    (fun _ _ hx hy => norm_b1A2SecondCutoffCorrectionXXXDyadicResidual_le
      b1A2SmoothTransitionDerivBound_nonneg b1A2SmoothTransitionSecondDerivBound_nonneg
      abs_deriv_b1A2SmoothTransition_le abs_iteratedDeriv_two_smoothTransition_le hμ j hx hy)
  calc
    _ ≤ 4 * C * r ^ 2 := h
    _ = _ := by
      dsimp [C, r, b1A2LowCoreAreaRadius]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [hq]
      ring


lemma partialXXX_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus
    (j : ℕ) {x y : ℝ} (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    partialX (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) x y = 0 := by
  by_cases ho : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
  · have hi : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y < (1 / 16 : ℝ) :=
      lt_of_not_ge (fun hi => hx ⟨ho, hi⟩)
    let U : Set (ℝ × ℝ) := {p |
      (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho p.1 p.2 < (1 / 16 : ℝ)}
    have hU : IsOpen U := isOpen_lt (continuous_const.mul
      (contDiff_b1A2LowCutoffRho.continuous)) continuous_const
    apply partialX_zero_congr_phase
    filter_upwards [hU.mem_nhds hi] with p hp
    exact partialXX_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus j
      (fun hm => (not_lt_of_ge hm.2) hp)
  · have ho' : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y := lt_of_not_ge ho
    let U : Set (ℝ × ℝ) := {p |
      (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho p.1 p.2}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul
      (contDiff_b1A2LowCutoffRho.continuous))
    apply partialX_zero_congr_phase
    filter_upwards [hU.mem_nhds ho'] with p hp
    exact partialXX_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus j
      (fun hm => (not_lt_of_ge hm.1) hp)

/-- Literal residual summand with three cutoff derivatives. -/
def b1A2ThirdCutoffCorrectionXXXDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRiesz μ x y) *
    partialX (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) x y

lemma b1A2ThirdCutoffCorrectionXXXDyadicResidual_eq_zero_of_not_mem_annulus
    (μ : ℝ) (j : ℕ) {x y : ℝ}
    (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    b1A2ThirdCutoffCorrectionXXXDyadicResidual μ j x y = 0 := by
  rw [b1A2ThirdCutoffCorrectionXXXDyadicResidual,
    partialXXX_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus j hx, mul_zero]

lemma smoothPeriodicLow_b1A2ThirdCutoffCorrectionXXXDyadicResidual_periodic
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    (∀ y, Function.Periodic
      (fun x => b1A2ThirdCutoffCorrectionXXXDyadicResidual μ j x y) 1) ∧
    (∀ x, Function.Periodic
      (b1A2ThirdCutoffCorrectionXXXDyadicResidual μ j x) 1) := by
  have hχ : ContDiff ℝ ∞ (Function.uncurry (fun u v =>
      b1A2LowDyadicCutoff j u v - b1A2LowDyadicCutoff (j + 1) u v)) :=
    (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))
  have hχ1 := contDiff_partialX hχ
  have hχ2 := contDiff_partialX hχ1
  have hp0x (z : ℝ) : Function.Periodic (fun u =>
      b1A2LowDyadicCutoff j u z - b1A2LowDyadicCutoff (j + 1) u z) 1 :=
    periodicLow_sub (periodic_x_b1A2LowDyadicCutoff j z)
      (periodic_x_b1A2LowDyadicCutoff (j + 1) z)
  have hp0y (z : ℝ) : Function.Periodic (fun v =>
      b1A2LowDyadicCutoff j z v - b1A2LowDyadicCutoff (j + 1) z v) 1 :=
    periodicLow_sub (periodic_y_b1A2LowDyadicCutoff j z)
      (periodic_y_b1A2LowDyadicCutoff (j + 1) z)
  have hp1x := periodicX_partialX (hχ.differentiable (by simp)) hp0x
  have hp1y := periodicY_partialX (hχ.differentiable (by simp)) hp0y
  have hp2x := periodicX_partialX (hχ1.differentiable (by simp)) hp1x
  have hp2y := periodicY_partialX (hχ1.differentiable (by simp)) hp1y
  have hp3x := periodicX_partialX (hχ2.differentiable (by simp)) hp2x
  have hp3y := periodicY_partialX (hχ2.differentiable (by simp)) hp2y
  constructor
  · intro y
    exact (periodicLow_mul (periodicLow_const 2)
      (periodic_x_b1A2LocalRiesz μ y)).mul (hp3x y)
  · intro x
    exact (periodicLow_mul (periodicLow_const 2)
      (periodic_y_b1A2LocalRiesz μ x)).mul (hp3y x)

lemma contDiff_b1A2ThirdCutoffCorrectionXXXDyadicResidual {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) : ContDiff ℝ ∞ (Function.uncurry
      (b1A2ThirdCutoffCorrectionXXXDyadicResidual μ j)) := by
  have hχ : ContDiff ℝ ∞ (Function.uncurry (fun u v =>
      b1A2LowDyadicCutoff j u v - b1A2LowDyadicCutoff (j + 1) u v)) :=
    (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))
  exact (contDiff_const.mul (contDiff_b1A2LocalRiesz hμ)).mul
    (contDiff_partialX (contDiff_partialX (contDiff_partialX hχ)))

/-- Pointwise mass-uniform bound for the literal third cutoff residual. -/
theorem norm_b1A2ThirdCutoffCorrectionXXXDyadicResidual_le {C1 C2 C3 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (hμ : 0 < μ) (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j) (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖b1A2ThirdCutoffCorrectionXXXDyadicResidual μ j x y‖ ≤
      18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3 := by
  by_cases hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · have hR := norm_b1A2LocalRiesz_le_one hμ x y
    have hδ := norm_partialXXX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
      hC10 hC20 hC30 hC1 hC2 hC3 j hm
    unfold b1A2ThirdCutoffCorrectionXXXDyadicResidual
    calc
      _ = 2 * ‖b1A2LocalRiesz μ x y‖ *
          ‖partialX (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
            b1A2LowDyadicCutoff (j + 1) u v))) x y‖ := by
        simp only [norm_mul, norm_ofNat]
      _ ≤ 2 * 1 * (9 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 *
          Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3) := by gcongr
      _ = _ := by ring
  · rw [b1A2ThirdCutoffCorrectionXXXDyadicResidual_eq_zero_of_not_mem_annulus μ j hm,
      norm_zero]
    positivity

/-- Mass- and shell-uniform `L1` bound for the third cutoff correction. -/
theorem periodicL1Norm_b1A2ThirdCutoffCorrectionXXXDyadicResidual_le {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (b1A2ThirdCutoffCorrectionXXXDyadicResidual μ j) ≤
      18 * (192 * b1A2SmoothTransitionThirdDerivBound +
        192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
        Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j := by
  let C : ℝ := 18 * (192 * b1A2SmoothTransitionThirdDerivBound +
    192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
      Real.sqrt 3 * Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hp := smoothPeriodicLow_b1A2ThirdCutoffCorrectionXXXDyadicResidual_periodic hμ j
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := b1A2ThirdCutoffCorrectionXXXDyadicResidual μ j) hp.1 hp.2
    (b1A2LowCoreAreaRadius_pos j).le (b1A2LowCoreAreaRadius_le_half j)
    (fun _ _ hx hxc => eq_zero_of_radius_le_x_of_zero_off_annulus _ j
      (fun h => b1A2ThirdCutoffCorrectionXXXDyadicResidual_eq_zero_of_not_mem_annulus μ j h)
      hx hxc)
    (fun _ _ hy hyc => eq_zero_of_radius_le_y_of_zero_off_annulus _ j
      (fun h => b1A2ThirdCutoffCorrectionXXXDyadicResidual_eq_zero_of_not_mem_annulus μ j h)
      hy hyc)
    (fun _ _ hx hy => norm_b1A2ThirdCutoffCorrectionXXXDyadicResidual_le
      b1A2SmoothTransitionDerivBound_nonneg b1A2SmoothTransitionSecondDerivBound_nonneg
      b1A2SmoothTransitionThirdDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le
      abs_iteratedDeriv_two_smoothTransition_le abs_iteratedDeriv_three_smoothTransition_le
      hμ j hx hy)
  calc
    _ ≤ 4 * C * r ^ 2 := h
    _ = _ := by
      dsimp [C, r, b1A2LowCoreAreaRadius]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [hq]
      ring

/-- The accepted first summand and the two new summands are exactly the full
literal cutoff correction. -/
theorem b1A2CutoffCorrectionXXXDyadicResidual_eq_first_second_third
    (μ : ℝ) (j : ℕ) (x y : ℝ) :
    b1A2CutoffCorrectionXXXDyadicResidual μ j x y =
      b1A2FirstCutoffCorrectionXXXDyadicResidual μ j x y +
      b1A2SecondCutoffCorrectionXXXDyadicResidual μ j x y +
      b1A2ThirdCutoffCorrectionXXXDyadicResidual μ j x y := by
  rw [b1A2CutoffCorrectionXXXDyadicResidual_eq_first_add_remaining]
  unfold b1A2SecondCutoffCorrectionXXXDyadicResidual
    b1A2ThirdCutoffCorrectionXXXDyadicResidual
  ring

/-- Second cutoff residual after the literal third oscillation. -/
theorem norm_periodicKernel2_b1A2SecondCutoffCorrectionXXXDyadicResidual_div_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 0 ≠ 0) (hscale : R ≤ |(n 0 : ℝ)|) :
    ‖periodicKernel2 (b1A2SecondCutoffCorrectionXXXDyadicResidual μ j) n /
        (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3‖ ≤
      30 * (48 * b1A2SmoothTransitionSecondDerivBound +
        16 * b1A2SmoothTransitionDerivBound) * (2 * Real.pi) ^ 2 *
        (2 : ℝ) ^ j / R ^ 3 := by
  have hnum := (norm_periodicKernel2_le_periodicL1Norm
    (contDiff_b1A2SecondCutoffCorrectionXXXDyadicResidual hμ j).continuous n).trans
      (periodicL1Norm_b1A2SecondCutoffCorrectionXXXDyadicResidual_le hμ j)
  rw [norm_div, norm_pow, norm_fourier_denominator]
  calc
    _ ≤ (240 * (48 * b1A2SmoothTransitionSecondDerivBound +
        16 * b1A2SmoothTransitionDerivBound) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        (2 : ℝ) ^ j) / (2 * Real.pi * |(n 0 : ℝ)|) ^ 3 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (240 * (48 * b1A2SmoothTransitionSecondDerivBound +
        16 * b1A2SmoothTransitionDerivBound) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        (2 : ℝ) ^ j) / (2 * Real.pi * R) ^ 3 := by
      apply div_le_div_of_nonneg_left (by
        have h1 := b1A2SmoothTransitionDerivBound_nonneg
        have h2 := b1A2SmoothTransitionSecondDerivBound_nonneg
        positivity) (by positivity)
      gcongr
    _ = _ := by
      field_simp [Real.pi_ne_zero, hR.ne']
      ring

/-- Third cutoff residual after the literal third oscillation. -/
theorem norm_periodicKernel2_b1A2ThirdCutoffCorrectionXXXDyadicResidual_div_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 0 ≠ 0) (hscale : R ≤ |(n 0 : ℝ)|) :
    ‖periodicKernel2 (b1A2ThirdCutoffCorrectionXXXDyadicResidual μ j) n /
        (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3‖ ≤
      (9 / 4 : ℝ) * (192 * b1A2SmoothTransitionThirdDerivBound +
        192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
        Real.sqrt 3 * (2 : ℝ) ^ j / R ^ 3 := by
  have hnum := (norm_periodicKernel2_le_periodicL1Norm
    (contDiff_b1A2ThirdCutoffCorrectionXXXDyadicResidual hμ j).continuous n).trans
      (periodicL1Norm_b1A2ThirdCutoffCorrectionXXXDyadicResidual_le hμ j)
  rw [norm_div, norm_pow, norm_fourier_denominator]
  calc
    _ ≤ (18 * (192 * b1A2SmoothTransitionThirdDerivBound +
        192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
        Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j) /
        (2 * Real.pi * |(n 0 : ℝ)|) ^ 3 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (18 * (192 * b1A2SmoothTransitionThirdDerivBound +
        192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
        Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j) / (2 * Real.pi * R) ^ 3 := by
      apply div_le_div_of_nonneg_left (by
        have h1 := b1A2SmoothTransitionDerivBound_nonneg
        have h2 := b1A2SmoothTransitionSecondDerivBound_nonneg
        have h3 := b1A2SmoothTransitionThirdDerivBound_nonneg
        positivity) (by positivity)
      gcongr
    _ = _ := by
      field_simp [Real.pi_ne_zero, hR.ne']
      ring


/-- Pointwise control of the full literal pure-outer third residual. -/
theorem norm_partialXXX_b1A2LowModelZeroDyadicShell_le {C1 C2 C3 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (hμ : 0 < μ) (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j) (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖partialX (partialX (partialX (b1A2LowModelZeroDyadicShell μ j))) x y‖ ≤
      52 * (2 * Real.pi) ^ 3 / (b1A2UncutRieszSingularRadius j) ^ 3 +
      11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
        (4 : ℝ) ^ j * (2 : ℝ) ^ j +
      240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        ((2 : ℝ) ^ j) ^ 3 +
      18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3 := by
  have hU := norm_b1A2UncutRieszXXXDyadicResidual_le hμ j hx hy
  have hF := norm_b1A2FirstCutoffCorrectionXXXDyadicResidual_le hC10 hC1 hμ j hx hy
  have hS := norm_b1A2SecondCutoffCorrectionXXXDyadicResidual_le
    hC10 hC20 hC1 hC2 hμ j hx hy
  have hT := norm_b1A2ThirdCutoffCorrectionXXXDyadicResidual_le
    hC10 hC20 hC30 hC1 hC2 hC3 hμ j hx hy
  rw [b1A2LowModelZeroDyadicShell_third_outer_eq_uncut_add_correction hμ j]
  change ‖b1A2UncutRieszXXXDyadicResidual μ j x y +
    b1A2CutoffCorrectionXXXDyadicResidual μ j x y‖ ≤ _
  rw [b1A2CutoffCorrectionXXXDyadicResidual_eq_first_second_third]
  have h0 := norm_add_le (b1A2UncutRieszXXXDyadicResidual μ j x y)
    (b1A2FirstCutoffCorrectionXXXDyadicResidual μ j x y +
      b1A2SecondCutoffCorrectionXXXDyadicResidual μ j x y +
      b1A2ThirdCutoffCorrectionXXXDyadicResidual μ j x y)
  have h1 := norm_add_le
    (b1A2FirstCutoffCorrectionXXXDyadicResidual μ j x y +
      b1A2SecondCutoffCorrectionXXXDyadicResidual μ j x y)
    (b1A2ThirdCutoffCorrectionXXXDyadicResidual μ j x y)
  have h2 := norm_add_le (b1A2FirstCutoffCorrectionXXXDyadicResidual μ j x y)
    (b1A2SecondCutoffCorrectionXXXDyadicResidual μ j x y)
  linarith

/-- **Full pure-outer third-residual `L1` estimate.**  Every summand is the
literal one from the product rule, and every constant is explicit. -/
theorem periodicL1Norm_partialXXX_b1A2LowModelZeroDyadicShell_le {C1 C2 C3 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (partialX (partialX (partialX
      (b1A2LowModelZeroDyadicShell μ j)))) ≤
      26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
      11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * (2 : ℝ) ^ j +
      240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * (2 : ℝ) ^ j +
      18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j := by
  let C : ℝ := 52 * (2 * Real.pi) ^ 3 / (b1A2UncutRieszSingularRadius j) ^ 3 +
    11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
      (4 : ℝ) ^ j * (2 : ℝ) ^ j +
    240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
      ((2 : ℝ) ^ j) ^ 3 +
    18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
      ((2 : ℝ) ^ j) ^ 3
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hp := smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j
  have h1 := contDiff_partialX hp.smooth
  have h2 := contDiff_partialX h1
  have hp1x := periodicX_partialX (hp.smooth.differentiable (by simp)) hp.periodic_x
  have hp1y := periodicY_partialX (hp.smooth.differentiable (by simp)) hp.periodic_y
  have hp2x := periodicX_partialX (h1.differentiable (by simp)) hp1x
  have hp2y := periodicY_partialX (h1.differentiable (by simp)) hp1y
  have hp3x := periodicX_partialX (h2.differentiable (by simp)) hp2x
  have hp3y := periodicY_partialX (h2.differentiable (by simp)) hp2y
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := partialX (partialX (partialX (b1A2LowModelZeroDyadicShell μ j))))
    hp3x hp3y (b1A2LowCoreAreaRadius_pos j).le (b1A2LowCoreAreaRadius_le_half j)
    (fun _ _ hx hxc => eq_zero_of_radius_le_x_of_zero_off_annulus _ j
      (fun hz => (b1A2LowModelZeroDyadicShell_third_support μ j hz).1) hx hxc)
    (fun _ _ hy hyc => eq_zero_of_radius_le_y_of_zero_off_annulus _ j
      (fun hz => (b1A2LowModelZeroDyadicShell_third_support μ j hz).1) hy hyc)
    (fun _ _ hx hy => norm_partialXXX_b1A2LowModelZeroDyadicShell_le
      hC10 hC20 hC30 hC1 hC2 hC3 hμ j hx hy)
  calc
    _ ≤ 4 * C * r ^ 2 := h
    _ = _ := by
      dsimp [C, r, b1A2LowCoreAreaRadius, b1A2UncutRieszSingularRadius]
      rw [four_pow_eq_two_pow_sq]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      ring

/-- **Full pure-outer shell after third oscillation.** -/
theorem norm_periodicKernel2_partialXXX_b1A2LowModelZeroDyadicShell_div_le
    {C1 C2 C3 μ R : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 0 ≠ 0) (hscale : R ≤ |(n 0 : ℝ)|) :
    ‖periodicKernel2 (partialX (partialX (partialX
      (b1A2LowModelZeroDyadicShell μ j)))) n /
        (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3‖ ≤
      (3328 * (2 * Real.pi) ^ 3 +
        1440 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * C1 +
        30 * (48 * C2 + 16 * C1) * (2 * Real.pi) ^ 2 +
        (9 / 4 : ℝ) * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3) *
        (2 : ℝ) ^ j / R ^ 3 := by
  have hnum := (norm_periodicKernel2_le_periodicL1Norm
    (contDiff_partialX (contDiff_partialX (contDiff_partialX
      (smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j).smooth))).continuous n).trans
    (periodicL1Norm_partialXXX_b1A2LowModelZeroDyadicShell_le
      hC10 hC20 hC30 hC1 hC2 hC3 hμ j)
  rw [norm_div, norm_pow, norm_fourier_denominator]
  calc
    _ ≤ (26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
        11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * (2 : ℝ) ^ j +
        240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * (2 : ℝ) ^ j +
        18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j) /
          (2 * Real.pi * |(n 0 : ℝ)|) ^ 3 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
        11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * (2 : ℝ) ^ j +
        240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * (2 : ℝ) ^ j +
        18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j) /
          (2 * Real.pi * R) ^ 3 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
    _ = _ := by
      field_simp [Real.pi_ne_zero, hR.ne']
      ring


/-- Specialization of the full shell estimate to the three proved global
compactness majorants.  The only remaining parameter is the positive mass. -/
theorem periodicL1Norm_partialXXX_b1A2LowModelZeroDyadicShell_le_proved
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (partialX (partialX (partialX
      (b1A2LowModelZeroDyadicShell μ j)))) ≤
      26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
      11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j +
      240 * (48 * b1A2SmoothTransitionSecondDerivBound +
        16 * b1A2SmoothTransitionDerivBound) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        (2 : ℝ) ^ j +
      18 * (192 * b1A2SmoothTransitionThirdDerivBound +
        192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
        Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j := by
  exact periodicL1Norm_partialXXX_b1A2LowModelZeroDyadicShell_le
    b1A2SmoothTransitionDerivBound_nonneg b1A2SmoothTransitionSecondDerivBound_nonneg
    b1A2SmoothTransitionThirdDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le
    abs_iteratedDeriv_two_smoothTransition_le abs_iteratedDeriv_three_smoothTransition_le
    hμ j

end
end SquareIce.MassiveMultiplier
