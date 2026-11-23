import SquareIce.Analysis.B1A2LowModelZeroSpatialFourth
import SquareIce.Analysis.B1A2LowModelZeroSpatialDifference
import SquareIce.Analysis.B1A2LowModelZeroCutoffHigher

/-!
# Recombined fourth oscillation of the uncut third residual

After the three outer integrations by parts used for the uncut Riesz residual,
the spatial coefficient difference is integrated by parts once more.  Its
literal derivative has a phase channel, the pure fourth residual of
`SpatialFourth`, and the mixed channel `Dxxx R * Dx (Delta chi)` introduced
below.  Nothing is claimed here about the other three physical derivative
channels or about a complete CZ estimate.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Smoothness of the one-coordinate complex Fourier phase. -/
lemma contDiff_periodicPhase_spatialFourth (k : ℤ) :
    ContDiff ℝ ∞ (periodicPhase k) := by
  let A : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
  change ContDiff ℝ ∞ (fun x : ℝ => Complex.exp (A * (x : ℂ)))
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

/-- Smoothness of the two-coordinate phase as a function on `ℝ × ℝ`. -/
lemma contDiff_periodicPhasePair_spatialFourth (k : TwoIndex) :
    ContDiff ℝ ∞ (Function.uncurry (periodicPhasePair k)) :=
  (((contDiff_periodicPhase_spatialFourth (k 0)).comp contDiff_fst).mul
    ((contDiff_periodicPhase_spatialFourth (k 1)).comp contDiff_snd))

/-- The sign of the derivative is the one induced by `periodicPhase`'s negative
Fourier exponent. -/
lemma hasDerivAt_periodicPhase_spatialFourth (k : ℤ) (x : ℝ) :
    HasDerivAt (periodicPhase k)
      ((-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * periodicPhase k x) x := by
  let A : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
  have hlin : HasDerivAt (fun t : ℝ => A * (t : ℂ)) A x := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul A
  have h := hlin.cexp
  dsimp [A] at h ⊢
  unfold periodicPhase
  convert h using 1 <;> ring

/-- Exact outer derivative of the two-coordinate Fourier phase. -/
lemma hasDerivAt_periodicPhasePair_spatialFourth (k : TwoIndex) (x y : ℝ) :
    HasDerivAt (fun t => periodicPhasePair k t y)
      ((-2 * (Real.pi : ℂ) * Complex.I * ((k 0 : ℤ) : ℂ)) *
        periodicPhasePair k x y) x := by
  have h := (hasDerivAt_periodicPhase_spatialFourth (k 0) x).mul_const
    (periodicPhase (k 1) y)
  simpa only [periodicPhasePair, mul_assoc] using h

/-- Functional form of the preceding derivative formula. -/
lemma partialX_periodicPhasePair_spatialFourth (k : TwoIndex) :
    partialX (periodicPhasePair k) = fun x y =>
      (-2 * (Real.pi : ℂ) * Complex.I * ((k 0 : ℤ) : ℂ)) *
        periodicPhasePair k x y := by
  funext x y
  rw [partialX_eq_deriv
    ((contDiff_periodicPhasePair_spatialFourth k).differentiable (by simp))]
  exact (hasDerivAt_periodicPhasePair_spatialFourth k x y).deriv

/-- The mixed term produced when the extra derivative falls once on the
literal cutoff difference and three derivatives remain on the Riesz factor. -/
def b1A2UncutRieszXXXDerivCutoffDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRieszDxxx μ x y) *
    partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y

lemma contDiff_b1A2UncutRieszXXXDerivCutoffDyadicResidual
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry
      (b1A2UncutRieszXXXDerivCutoffDyadicResidual μ j)) := by
  have hχ : ContDiff ℝ ∞ (Function.uncurry (fun u v =>
      b1A2LowDyadicCutoff j u v - b1A2LowDyadicCutoff (j + 1) u v)) :=
    (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))
  exact (contDiff_const.mul (contDiff_b1A2LocalRieszDxxx' hμ)).mul
    (contDiff_partialX hχ)

lemma b1A2UncutRieszXXXDerivCutoffDyadicResidual_eq_zero_of_not_mem_annulus
    (μ : ℝ) (j : ℕ) {x y : ℝ}
    (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    b1A2UncutRieszXXXDerivCutoffDyadicResidual μ j x y = 0 := by
  rw [b1A2UncutRieszXXXDerivCutoffDyadicResidual,
    partialX_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus j hx, mul_zero]

lemma smoothPeriodicLow_b1A2UncutRieszXXXDerivCutoffDyadicResidual
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    SmoothPeriodicLow (b1A2UncutRieszXXXDerivCutoffDyadicResidual μ j) := by
  have hχ : ContDiff ℝ ∞ (Function.uncurry (fun u v =>
      b1A2LowDyadicCutoff j u v - b1A2LowDyadicCutoff (j + 1) u v)) :=
    (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))
  have hpx : ∀ y, Function.Periodic (fun x =>
      b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y) 1 :=
    fun y => periodicLow_sub (periodic_x_b1A2LowDyadicCutoff j y)
      (periodic_x_b1A2LowDyadicCutoff (j + 1) y)
  have hpy : ∀ x, Function.Periodic (fun y =>
      b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y) 1 :=
    fun x => periodicLow_sub (periodic_y_b1A2LowDyadicCutoff j x)
      (periodic_y_b1A2LowDyadicCutoff (j + 1) x)
  refine ⟨contDiff_b1A2UncutRieszXXXDerivCutoffDyadicResidual hμ j, ?_, ?_⟩
  · intro y
    exact (periodicLow_mul (periodicLow_const 2)
      (periodic_x_b1A2LocalRieszDxxx hμ y)).mul
      (periodicX_partialX (hχ.differentiable (by simp)) hpx y)
  · intro x
    exact (periodicLow_mul (periodicLow_const 2)
      (periodic_y_b1A2LocalRieszDxxx hμ x)).mul
      (periodicY_partialX (hχ.differentiable (by simp)) hpy x)

/-- The extra derivative of the literal uncut third residual is exactly the
pure fourth term plus the mixed cutoff channel. -/
lemma partialX_b1A2UncutRieszXXXDyadicResidual_eq_fourth_add_derivCutoff
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    partialX (b1A2UncutRieszXXXDyadicResidual μ j) = fun x y =>
      b1A2UncutRieszXXXXDyadicResidual μ j x y +
        b1A2UncutRieszXXXDerivCutoffDyadicResidual μ j x y := by
  have hR : ContDiff ℝ ∞ (Function.uncurry
      (fun x y => 2 * b1A2LocalRieszDxxx μ x y)) :=
    contDiff_const.mul (contDiff_b1A2LocalRieszDxxx' hμ)
  have hχ : ContDiff ℝ ∞ (Function.uncurry (fun u v =>
      b1A2LowDyadicCutoff j u v - b1A2LowDyadicCutoff (j + 1) u v)) :=
    (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))
  unfold b1A2UncutRieszXXXDyadicResidual b1A2UncutRieszXXXXDyadicResidual
    b1A2UncutRieszXXXDerivCutoffDyadicResidual
  rw [partialX_mul_high hR hχ, Product.partialX_two
    (contDiff_b1A2LocalRieszDxxx' hμ), partialX_b1A2LocalRieszDxxx hμ]

end

end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Pointwise shell control of the extra mixed channel.  Its amplitude grows
as `2^(4j)`: three powers come from `Dxxx R` and one from the cutoff. -/
theorem norm_b1A2UncutRieszXXXDerivCutoffDyadicResidual_le {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j)
    (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖b1A2UncutRieszXXXDerivCutoffDyadicResidual μ j x y‖ ≤
      159744 * Real.sqrt 3 * Real.pi ^ 4 * (2 * Real.pi) ^ 3 *
        b1A2SmoothTransitionDerivBound * (4 : ℝ) ^ j * (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
  by_cases hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · have hxc : |x| ≤ (1 / 2 : ℝ) := hx.trans (b1A2LowCoreAreaRadius_le_half j)
    have hyc : |y| ≤ (1 / 2 : ℝ) := hy.trans (b1A2LowCoreAreaRadius_le_half j)
    have hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ) := by
      have hρ0 : 0 ≤ b1A2LowCutoffRho x y := by
        unfold b1A2LowCutoffRho
        positivity
      calc
        b1A2LowCutoffRho x y ≤ (4 : ℝ) ^ j * b1A2LowCutoffRho x y := by
          have hone : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          nlinarith
        _ ≤ (3 / 16 : ℝ) := hm.1
    have hD := b1A2LocalDenominator_support_lower hμ hxc hyc hρ
    have hq : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have hx2 : x ^ 2 ≤ (1 / 4 : ℝ) := by
      have hprod : 0 ≤ (1 / 2 - |x|) * (1 / 2 + |x|) :=
        mul_nonneg (by linarith) (by positivity)
      nlinarith [sq_abs x]
    have hy2 : y ^ 2 ≤ (1 / 4 : ℝ) := by
      have hprod : 0 ≤ (1 / 2 - |y|) * (1 / 2 + |y|) :=
        mul_nonneg (by linarith) (by positivity)
      nlinarith [sq_abs y]
    have hq1 : x ^ 2 + y ^ 2 ≤ 1 := by linarith
    have hcubic := cubic_mul_norm_b1A2LocalRieszDxxx_le_of_denominator
      hμ hq hq1 hD
    obtain ⟨hqlo, _⟩ := quadratic_bounds_of_mem_b1A2LowModelZeroDyadicAnnulus
      hxc hyc hm
    have hbpos := b1A2UncutRieszSingularRadius_pos j
    have hb : b1A2UncutRieszSingularRadius j ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
      apply (Real.le_sqrt hbpos.le hq).2
      rw [b1A2UncutRieszSingularRadius_sq]
      exact hqlo
    have hb3 : (b1A2UncutRieszSingularRadius j) ^ 3 ≤
        (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 := pow_le_pow_left₀ hbpos.le hb 3
    have hqpos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := hbpos.trans_le hb
    have hn : ‖b1A2LocalRieszDxxx μ x y‖ ≤
        13 * (2 * Real.pi) ^ 3 / (b1A2UncutRieszSingularRadius j) ^ 3 := by
      calc
        ‖b1A2LocalRieszDxxx μ x y‖ ≤
            13 * (2 * Real.pi) ^ 3 / (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 := by
          apply (le_div_iff₀ (pow_pos hqpos 3)).2
          simpa only [mul_comm] using hcubic
        _ ≤ 13 * (2 * Real.pi) ^ 3 / (b1A2UncutRieszSingularRadius j) ^ 3 := by
          exact div_le_div_of_nonneg_left (by positivity) (pow_pos hbpos 3) hb3
    have hδ := norm_partialX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
      b1A2SmoothTransitionDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le j hm
    unfold b1A2UncutRieszXXXDerivCutoffDyadicResidual
    calc
      ‖(2 * b1A2LocalRieszDxxx μ x y) *
          partialX (fun u v => b1A2LowDyadicCutoff j u v -
            b1A2LowDyadicCutoff (j + 1) u v) x y‖ =
          2 * ‖b1A2LocalRieszDxxx μ x y‖ *
            ‖partialX (fun u v => b1A2LowDyadicCutoff j u v -
              b1A2LowDyadicCutoff (j + 1) u v) x y‖ := by
        simp only [norm_mul, norm_ofNat]
      _ ≤ 2 * (13 * (2 * Real.pi) ^ 3 /
            (b1A2UncutRieszSingularRadius j) ^ 3) *
          (12 * Real.sqrt 3 * Real.pi * b1A2SmoothTransitionDerivBound *
            (2 : ℝ) ^ j) := by gcongr
      _ = 159744 * Real.sqrt 3 * Real.pi ^ 4 * (2 * Real.pi) ^ 3 *
          b1A2SmoothTransitionDerivBound * (4 : ℝ) ^ j * (2 : ℝ) ^ j *
            (2 : ℝ) ^ j := by
        rw [four_pow_eq_two_pow_sq]
        dsimp [b1A2UncutRieszSingularRadius]
        have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
        field_simp [Real.pi_ne_zero, hq]
        ring
  · rw [b1A2UncutRieszXXXDerivCutoffDyadicResidual_eq_zero_of_not_mem_annulus
      μ j hm, norm_zero]
    have hB := b1A2SmoothTransitionDerivBound_nonneg
    positivity

/-- Raw period-`L1` growth of the extra mixed channel is quartic-to-quadratic:
`2^(4j)` amplitude times the `2^(-2j)` support area gives `4^j`. -/
theorem periodicL1Norm_b1A2UncutRieszXXXDerivCutoffDyadicResidual_le
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (b1A2UncutRieszXXXDerivCutoffDyadicResidual μ j) ≤
      159744 * Real.sqrt 3 * Real.pi ^ 4 * (2 * Real.pi) ^ 3 *
        b1A2SmoothTransitionDerivBound * (4 : ℝ) ^ j := by
  let C : ℝ := 159744 * Real.sqrt 3 * Real.pi ^ 4 * (2 * Real.pi) ^ 3 *
    b1A2SmoothTransitionDerivBound * (4 : ℝ) ^ j * (2 : ℝ) ^ j * (2 : ℝ) ^ j
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hr : 0 ≤ r := (b1A2LowCoreAreaRadius_pos j).le
  have hp := smoothPeriodicLow_b1A2UncutRieszXXXDerivCutoffDyadicResidual hμ j
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := b1A2UncutRieszXXXDerivCutoffDyadicResidual μ j) hp.periodic_x hp.periodic_y
    hr (b1A2LowCoreAreaRadius_le_half j)
    (fun _ _ hx hxc => eq_zero_of_radius_le_x_of_zero_off_annulus _ j
      (b1A2UncutRieszXXXDerivCutoffDyadicResidual_eq_zero_of_not_mem_annulus μ j) hx hxc)
    (fun _ _ hy hyc => eq_zero_of_radius_le_y_of_zero_off_annulus _ j
      (b1A2UncutRieszXXXDerivCutoffDyadicResidual_eq_zero_of_not_mem_annulus μ j) hy hyc)
    (fun _ _ hx hy => norm_b1A2UncutRieszXXXDerivCutoffDyadicResidual_le hμ j hx hy)
  calc
    periodicL1Norm (b1A2UncutRieszXXXDerivCutoffDyadicResidual μ j) ≤
        4 * C * r ^ 2 := h
    _ = 159744 * Real.sqrt 3 * Real.pi ^ 4 * (2 * Real.pi) ^ 3 *
        b1A2SmoothTransitionDerivBound * (4 : ℝ) ^ j := by
      dsimp [C, r, b1A2LowCoreAreaRadius]
      rw [four_pow_eq_two_pow_sq]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      ring

end

end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Phase perturbation of the mixed cutoff channel. -/
def b1A2UncutRieszXXXDerivCutoffPhasePerturbation (n n' : TwoIndex)
    (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (periodicPhasePair (n - n') x y - 1) *
    b1A2UncutRieszXXXDerivCutoffDyadicResidual μ j x y

lemma smoothPeriodicLow_b1A2UncutRieszXXXDerivCutoffPhasePerturbation
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n n' : TwoIndex) :
    SmoothPeriodicLow (b1A2UncutRieszXXXDerivCutoffPhasePerturbation n n' μ j) := by
  have hV := smoothPeriodicLow_b1A2UncutRieszXXXDerivCutoffDyadicResidual hμ j
  refine ⟨((contDiff_periodicPhasePair_spatialFourth (n - n')).sub contDiff_const).mul
    (contDiff_b1A2UncutRieszXXXDerivCutoffDyadicResidual hμ j), ?_, ?_⟩
  · intro y
    exact ((periodic_phasePair_x (n - n') y).sub (periodicLow_const 1)).mul
      (hV.periodic_x y)
  · intro x
    exact ((periodic_phasePair_y (n - n') x).sub (periodicLow_const 1)).mul
      (hV.periodic_y x)

/-- Phase-`L1` control of the mixed cutoff channel.  The extra phase chord
contributes one inverse dyadic power, leaving growth `2^j`. -/
theorem periodicL1Norm_b1A2UncutRieszXXXDerivCutoffPhasePerturbation_le
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n n' : TwoIndex) :
    periodicL1Norm (b1A2UncutRieszXXXDerivCutoffPhasePerturbation n n' μ j) ≤
      319488 * Real.sqrt 3 * Real.pi ^ 5 * (2 * Real.pi) ^ 3 *
        b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j * dist n n' := by
  let r : ℝ := b1A2LowCoreAreaRadius j
  let C : ℝ := (4 * Real.pi * r * dist n n') *
    (159744 * Real.sqrt 3 * Real.pi ^ 4 * (2 * Real.pi) ^ 3 *
      b1A2SmoothTransitionDerivBound * (4 : ℝ) ^ j * (2 : ℝ) ^ j * (2 : ℝ) ^ j)
  have hr : 0 ≤ r := (b1A2LowCoreAreaRadius_pos j).le
  have hp := smoothPeriodicLow_b1A2UncutRieszXXXDerivCutoffPhasePerturbation hμ j n n'
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := b1A2UncutRieszXXXDerivCutoffPhasePerturbation n n' μ j)
    hp.periodic_x hp.periodic_y hr (b1A2LowCoreAreaRadius_le_half j)
    (by
      intro x y hx hxc
      unfold b1A2UncutRieszXXXDerivCutoffPhasePerturbation
      rw [eq_zero_of_radius_le_x_of_zero_off_annulus _ j
        (b1A2UncutRieszXXXDerivCutoffDyadicResidual_eq_zero_of_not_mem_annulus μ j)
        hx hxc, mul_zero])
    (by
      intro x y hy hyc
      unfold b1A2UncutRieszXXXDerivCutoffPhasePerturbation
      rw [eq_zero_of_radius_le_y_of_zero_off_annulus _ j
        (b1A2UncutRieszXXXDerivCutoffDyadicResidual_eq_zero_of_not_mem_annulus μ j)
        hy hyc, mul_zero])
    (C := C)
    (by
      intro x y hx hy
      have hphase := norm_periodicPhasePair_sub_one_le n n' hr hx hy
      have hres := norm_b1A2UncutRieszXXXDerivCutoffDyadicResidual_le hμ j hx hy
      change ‖(periodicPhasePair (n - n') x y - 1) *
        b1A2UncutRieszXXXDerivCutoffDyadicResidual μ j x y‖ ≤ C
      rw [norm_mul]
      apply mul_le_mul hphase hres (norm_nonneg _)
      have hB := b1A2SmoothTransitionDerivBound_nonneg
      positivity)
  calc
    periodicL1Norm (b1A2UncutRieszXXXDerivCutoffPhasePerturbation n n' μ j) ≤
        4 * C * r ^ 2 := h
    _ = 319488 * Real.sqrt 3 * Real.pi ^ 5 * (2 * Real.pi) ^ 3 *
        b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j * dist n n' := by
      dsimp [C, r, b1A2LowCoreAreaRadius]
      rw [four_pow_eq_two_pow_sq]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      ring

/-- Every mixed-channel phase coefficient has the same explicit `L1` bound. -/
theorem norm_periodicKernel2_b1A2UncutRieszXXXDerivCutoffPhasePerturbation_le
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n n' k : TwoIndex) :
    ‖periodicKernel2 (b1A2UncutRieszXXXDerivCutoffPhasePerturbation n n' μ j) k‖ ≤
      319488 * Real.sqrt 3 * Real.pi ^ 5 * (2 * Real.pi) ^ 3 *
        b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j * dist n n' := by
  exact (norm_periodicKernel2_le_periodicL1Norm
    (smoothPeriodicLow_b1A2UncutRieszXXXDerivCutoffPhasePerturbation hμ j n n').smooth.continuous
    k).trans (periodicL1Norm_b1A2UncutRieszXXXDerivCutoffPhasePerturbation_le hμ j n n')

end

end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- The original third phase perturbation is smooth and separately periodic.
This upgrades the continuity data in `SpatialDifference` without changing the
symbol. -/
lemma smoothPeriodicLow_b1A2UncutRieszXXXPhasePerturbation_spatialFourth
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n n' : TwoIndex) :
    SmoothPeriodicLow (b1A2UncutRieszXXXPhasePerturbation n n' μ j) := by
  refine ⟨((contDiff_periodicPhasePair_spatialFourth (n - n')).sub contDiff_const).mul
    (contDiff_b1A2UncutRieszXXXDyadicResidual hμ j),
    periodic_x_b1A2UncutRieszXXXPhasePerturbation hμ j n n',
    periodic_y_b1A2UncutRieszXXXPhasePerturbation hμ j n n'⟩

/-- Exact further derivative of the third phase perturbation.  The first term
is the derivative of phase, and the other two are the literal fourth and mixed
cutoff channels. -/
lemma partialX_b1A2UncutRieszXXXPhasePerturbation_eq_recombined
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n n' : TwoIndex) :
    partialX (b1A2UncutRieszXXXPhasePerturbation n n' μ j) = fun x y =>
      (-2 * (Real.pi : ℂ) * Complex.I * (((n - n') 0 : ℤ) : ℂ)) *
          (periodicPhasePair (n - n') x y *
            b1A2UncutRieszXXXDyadicResidual μ j x y) +
        b1A2UncutRieszXXXXPhasePerturbation n n' μ j x y +
        b1A2UncutRieszXXXDerivCutoffPhasePerturbation n n' μ j x y := by
  let Φ : ℝ → ℝ → ℂ := fun x y => periodicPhasePair (n - n') x y - 1
  have hΦ : ContDiff ℝ ∞ (Function.uncurry Φ) :=
    (contDiff_periodicPhasePair_spatialFourth (n - n')).sub contDiff_const
  have hU := contDiff_b1A2UncutRieszXXXDyadicResidual hμ j
  have hc : partialX (fun _ _ : ℝ => (1 : ℂ)) = fun _ _ => 0 := by
    funext x y
    change (fderiv ℝ (fun _ : ℝ × ℝ => (1 : ℂ)) (x, y)) (1, 0) = 0
    simp
  have hΦderiv : partialX Φ = fun x y =>
      -2 * (Real.pi : ℂ) * Complex.I * (((n - n') 0 : ℤ) : ℂ) *
        periodicPhasePair (n - n') x y := by
    dsimp [Φ]
    rw [partialX_sub_of_contDiff (contDiff_periodicPhasePair_spatialFourth (n - n'))
      contDiff_const, partialX_periodicPhasePair_spatialFourth, hc]
    funext x y
    simp
  unfold b1A2UncutRieszXXXPhasePerturbation
  change partialX (fun x y => Φ x y * b1A2UncutRieszXXXDyadicResidual μ j x y) = _
  rw [partialX_mul_high hΦ hU, hΦderiv,
    partialX_b1A2UncutRieszXXXDyadicResidual_eq_fourth_add_derivCutoff hμ j]
  funext x y
  simp only [b1A2UncutRieszXXXXPhasePerturbation,
    b1A2UncutRieszXXXDerivCutoffPhasePerturbation]
  dsimp [Φ]
  ring

/-- Fourier form of the three-channel derivative identity.  Phase shifting
turns its first summand into the third-residual coefficient at `n`, not at
`n'`; this is the recombination used in the normalized estimate. -/
theorem periodicKernel2_partialX_b1A2UncutRieszXXXPhasePerturbation_eq
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n n' : TwoIndex) :
    periodicKernel2 (partialX (b1A2UncutRieszXXXPhasePerturbation n n' μ j)) n' =
      (-2 * (Real.pi : ℂ) * Complex.I * (((n - n') 0 : ℤ) : ℂ)) *
          periodicKernel2 (b1A2UncutRieszXXXDyadicResidual μ j) n +
        periodicKernel2 (b1A2UncutRieszXXXXPhasePerturbation n n' μ j) n' +
        periodicKernel2 (b1A2UncutRieszXXXDerivCutoffPhasePerturbation n n' μ j) n' := by
  let A : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (((n - n') 0 : ℤ) : ℂ)
  let Q : ℝ → ℝ → ℂ := fun x y => periodicPhasePair (n - n') x y *
    b1A2UncutRieszXXXDyadicResidual μ j x y
  have hQ : ContDiff ℝ ∞ (Function.uncurry Q) :=
    (contDiff_periodicPhasePair_spatialFourth (n - n')).mul
      (contDiff_b1A2UncutRieszXXXDyadicResidual hμ j)
  have hA : Continuous (Function.uncurry (fun x y => A * Q x y)) :=
    (contDiff_const.mul hQ).continuous
  have hX := continuous_b1A2UncutRieszXXXXPhasePerturbation hμ j n n'
  have hV := (smoothPeriodicLow_b1A2UncutRieszXXXDerivCutoffPhasePerturbation
    hμ j n n').smooth.continuous
  have hAX : Continuous (Function.uncurry (fun x y => A * Q x y +
      b1A2UncutRieszXXXXPhasePerturbation n n' μ j x y)) := by
    exact hA.add hX
  change periodicKernel2 (partialX (b1A2UncutRieszXXXPhasePerturbation n n' μ j)) n' =
    A * periodicKernel2 (b1A2UncutRieszXXXDyadicResidual μ j) n + _ + _
  rw [partialX_b1A2UncutRieszXXXPhasePerturbation_eq_recombined hμ j]
  change periodicKernel2 (fun x y => A * Q x y +
    b1A2UncutRieszXXXXPhasePerturbation n n' μ j x y +
    b1A2UncutRieszXXXDerivCutoffPhasePerturbation n n' μ j x y) n' = _
  rw [SecondFamilyUniformHeatKernel.periodicKernel2_add_of_continuous
      hAX hV,
    SecondFamilyUniformHeatKernel.periodicKernel2_add_of_continuous hA hX,
    periodicKernel2_const_mul]
  have hs := periodicKernel2_periodicPhasePair_mul (n - n')
    (b1A2UncutRieszXXXDyadicResidual μ j) n'
  have hnn : n' + (n - n') = n := by abel
  rw [hnn] at hs
  exact congrArg (fun z => A * z +
    periodicKernel2 (b1A2UncutRieszXXXXPhasePerturbation n n' μ j) n' +
    periodicKernel2 (b1A2UncutRieszXXXDerivCutoffPhasePerturbation n n' μ j) n') hs

end

end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- The exact third-residual numerator difference after one further outer
integration by parts. -/
theorem periodicKernel2_b1A2UncutRieszXXXDyadicResidual_sub_eq_fourth_recombined
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n n' : TwoIndex) (hn' : n' 0 ≠ 0) :
    periodicKernel2 (b1A2UncutRieszXXXDyadicResidual μ j) n -
        periodicKernel2 (b1A2UncutRieszXXXDyadicResidual μ j) n' =
      (((-2 * (Real.pi : ℂ) * Complex.I * (((n - n') 0 : ℤ) : ℂ)) *
          periodicKernel2 (b1A2UncutRieszXXXDyadicResidual μ j) n +
        periodicKernel2 (b1A2UncutRieszXXXXPhasePerturbation n n' μ j) n' +
        periodicKernel2 (b1A2UncutRieszXXXDerivCutoffPhasePerturbation n n' μ j) n') /
        (2 * (Real.pi : ℂ) * Complex.I * (n' 0 : ℂ))) := by
  let F := b1A2UncutRieszXXXPhasePerturbation n n' μ j
  have hF := smoothPeriodicLow_b1A2UncutRieszXXXPhasePerturbation_spatialFourth
    hμ j n n'
  have hdata := periodicMixedThird_of_contDiff hF.smooth hF.periodic_x hF.periodic_y
  have hdiff := periodicKernel2_sub_eq_phasePerturbed_of_continuous
    (contDiff_b1A2UncutRieszXXXDyadicResidual hμ j).continuous n n'
  rw [← hdiff]
  change periodicKernel2 F n' = _
  rw [periodicKernel2_eq_first_outer_secondOrder hdata.continuous_m
    (contDiff_partialX hF.smooth).continuous hdata.periodic_x_m hdata.periodic_x_mx1
    hdata.deriv_x_m n' hn']
  rw [periodicKernel2_partialX_b1A2UncutRieszXXXPhasePerturbation_eq hμ j n n']

end

end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- **Full normalized fourth-oscillation recombination for the uncut third
contribution.**  The right side contains, in order, the derivative-of-phase
and reciprocal-cube channels (`26624 + 79872` times `pi^3`), the new
`Dxxx R * Dx(Delta chi)` channel, and the pure fourth residual channel. -/
theorem norm_b1A2UncutRieszXXXDyadicContribution_sub_le_fourth_recombined
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n n' : TwoIndex)
    (hn : n 0 ≠ 0) (hn' : n' 0 ≠ 0)
    (hscale : R ≤ |(n 0 : ℝ)|) (hscale' : R ≤ |(n' 0 : ℝ)|) :
    ‖b1A2UncutRieszXXXDyadicContribution μ j n -
      b1A2UncutRieszXXXDyadicContribution μ j n'‖ ≤
      (106496 * Real.pi ^ 3 +
        159744 * Real.sqrt 3 * Real.pi ^ 4 * b1A2SmoothTransitionDerivBound +
        1966080 * Real.pi ^ 5) * (2 : ℝ) ^ j * dist n n' / R ^ 4 := by
  let P : TwoIndex → ℂ := fun k =>
    periodicKernel2 (b1A2UncutRieszXXXDyadicResidual μ j) k
  let D : TwoIndex → ℂ := fun k =>
    2 * (Real.pi : ℂ) * Complex.I * (k 0 : ℂ)
  let A : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (((n - n') 0 : ℤ) : ℂ)
  let X : ℂ := periodicKernel2 (b1A2UncutRieszXXXXPhasePerturbation n n' μ j) n'
  let V : ℂ := periodicKernel2
    (b1A2UncutRieszXXXDerivCutoffPhasePerturbation n n' μ j) n'
  let S : ℂ := A * P n + X + V
  have hB := b1A2SmoothTransitionDerivBound_nonneg
  have hDn : D n ≠ 0 := by
    dsimp [D]
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, false_or]
    exact hn
  have hDn' : D n' ≠ 0 := by
    dsimp [D]
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, false_or]
    exact hn'
  have hdecomp :
      P n / D n ^ 3 - P n' / D n' ^ 3 =
        (P n - P n') / D n ^ 3 +
          P n' * ((D n)⁻¹ ^ 3 - (D n')⁻¹ ^ 3) := by
    rw [inv_pow, inv_pow]
    field_simp [hDn, hDn']
    ring
  have hDsub : D n - D n' =
      2 * (Real.pi : ℂ) * Complex.I * (((n - n') 0 : ℤ) : ℂ) := by
    dsimp [D]
    push_cast
    ring
  have hdiffD : ‖D n - D n'‖ ≤ 2 * Real.pi * dist n n' := by
    rw [hDsub, norm_fourier_denominator]
    have hd : |(((n - n') 0 : ℤ) : ℝ)| ≤ dist n n' := by
      calc
        |(((n - n') 0 : ℤ) : ℝ)| = |(n 0 : ℝ) - (n' 0 : ℝ)| := by
          simp only [Pi.sub_apply, Int.cast_sub]
        _ = dist (n 0) (n' 0) := (Int.dist_eq _ _).symm
        _ ≤ dist n n' := dist_le_pi_dist n n' 0
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hscaleD : 2 * Real.pi * R ≤ ‖D n‖ := by
    rw [show ‖D n‖ = 2 * Real.pi * |(n 0 : ℝ)| from norm_fourier_denominator (n 0)]
    exact mul_le_mul_of_nonneg_left hscale (by positivity)
  have hscaleD' : 2 * Real.pi * R ≤ ‖D n'‖ := by
    rw [show ‖D n'‖ = 2 * Real.pi * |(n' 0 : ℝ)| from norm_fourier_denominator (n' 0)]
    exact mul_le_mul_of_nonneg_left hscale' (by positivity)
  have hden : (2 * Real.pi * R) ^ 4 ≤ ‖D n'‖ * ‖D n‖ ^ 3 := by
    calc
      (2 * Real.pi * R) ^ 4 = (2 * Real.pi * R) * (2 * Real.pi * R) ^ 3 := by ring
      _ ≤ ‖D n'‖ * ‖D n‖ ^ 3 := by gcongr
  have hinv := norm_inv_pow_three_sub_le_of_norm_ge
    (a := D n) (b := D n') (R := 2 * Real.pi * R)
    (d := 2 * Real.pi * dist n n') (by positivity) (by positivity)
    hscaleD hscaleD' hdiffD
  have hA : ‖A‖ ≤ 2 * Real.pi * dist n n' := by
    have hAe : A = -(D n - D n') := by
      dsimp [A]
      rw [hDsub]
      simp only [Pi.sub_apply]
      push_cast
      ring
    rw [hAe, norm_neg]
    exact hdiffD
  have hPn := norm_periodicKernel2_b1A2UncutRieszXXXDyadicResidual_le hμ j n
  have hPn' := norm_periodicKernel2_b1A2UncutRieszXXXDyadicResidual_le hμ j n'
  change ‖P n‖ ≤ _ at hPn
  change ‖P n'‖ ≤ _ at hPn'
  have hAnum : ‖A * P n‖ ≤
      (2 * Real.pi * dist n n') *
        (26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j) := by
    rw [norm_mul]
    exact mul_le_mul hA hPn (norm_nonneg _) (by positivity)
  have hXnum : ‖X‖ ≤
      1966080 * Real.pi ^ 5 * (2 * Real.pi) ^ 4 * (2 : ℝ) ^ j * dist n n' := by
    dsimp [X]
    exact (norm_periodicKernel2_le_periodicL1Norm
      (continuous_b1A2UncutRieszXXXXPhasePerturbation hμ j n n') n').trans
      (periodicL1Norm_b1A2UncutRieszXXXXPhasePerturbation_le hμ j n n')
  have hVnum : ‖V‖ ≤
      319488 * Real.sqrt 3 * Real.pi ^ 5 * (2 * Real.pi) ^ 3 *
        b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j * dist n n' := by
    dsimp [V]
    exact norm_periodicKernel2_b1A2UncutRieszXXXDerivCutoffPhasePerturbation_le
      hμ j n n' n'
  have hS : ‖S‖ ≤
      (2 * Real.pi * dist n n') *
          (26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j) +
        1966080 * Real.pi ^ 5 * (2 * Real.pi) ^ 4 * (2 : ℝ) ^ j * dist n n' +
        319488 * Real.sqrt 3 * Real.pi ^ 5 * (2 * Real.pi) ^ 3 *
          b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j * dist n n' := by
    dsimp only [S]
    calc
      ‖A * P n + X + V‖ ≤ ‖A * P n + X‖ + ‖V‖ := norm_add_le _ _
      _ ≤ (‖A * P n‖ + ‖X‖) + ‖V‖ :=
        add_le_add_left (norm_add_le _ _) _
      _ ≤ ((2 * Real.pi * dist n n') *
            (26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j) +
          1966080 * Real.pi ^ 5 * (2 * Real.pi) ^ 4 * (2 : ℝ) ^ j * dist n n') +
          319488 * Real.sqrt 3 * Real.pi ^ 5 * (2 * Real.pi) ^ 3 *
            b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j * dist n n' :=
        add_le_add (add_le_add hAnum hXnum) hVnum
  have hPdiff : P n - P n' = S / D n' := by
    dsimp [P, D, S, A, X, V]
    exact periodicKernel2_b1A2UncutRieszXXXDyadicResidual_sub_eq_fourth_recombined
      hμ j n n' hn'
  have hnorm :
      P n / D n ^ 3 - P n' / D n' ^ 3 =
        S / (D n' * D n ^ 3) + P n' * ((D n)⁻¹ ^ 3 - (D n')⁻¹ ^ 3) := by
    rw [hdecomp, hPdiff]
    field_simp [hDn, hDn']
  have hrecip : ‖P n' * ((D n)⁻¹ ^ 3 - (D n')⁻¹ ^ 3)‖ ≤
      79872 * Real.pi ^ 3 * (2 : ℝ) ^ j * dist n n' / R ^ 4 := by
    calc
      ‖P n' * ((D n)⁻¹ ^ 3 - (D n')⁻¹ ^ 3)‖ =
          ‖P n'‖ * ‖(D n)⁻¹ ^ 3 - (D n')⁻¹ ^ 3‖ := norm_mul _ _
      _ ≤ (26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j) *
          (3 * (2 * Real.pi * dist n n') / (2 * Real.pi * R) ^ 4) :=
        mul_le_mul hPn' hinv (norm_nonneg _) (by positivity)
      _ = 79872 * Real.pi ^ 3 * (2 : ℝ) ^ j * dist n n' / R ^ 4 := by
        field_simp [Real.pi_ne_zero, hR.ne']
        ring
  change ‖P n / D n ^ 3 - P n' / D n' ^ 3‖ ≤ _
  rw [hnorm]
  calc
    ‖S / (D n' * D n ^ 3) + P n' * ((D n)⁻¹ ^ 3 - (D n')⁻¹ ^ 3)‖ ≤
        ‖S / (D n' * D n ^ 3)‖ + ‖P n' * ((D n)⁻¹ ^ 3 - (D n')⁻¹ ^ 3)‖ :=
      norm_add_le _ _
    _ = ‖S‖ / (‖D n'‖ * ‖D n‖ ^ 3) +
        ‖P n' * ((D n)⁻¹ ^ 3 - (D n')⁻¹ ^ 3)‖ := by
      rw [norm_div, norm_mul, norm_pow]
    _ ≤ (((2 * Real.pi * dist n n') *
            (26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j) +
          1966080 * Real.pi ^ 5 * (2 * Real.pi) ^ 4 * (2 : ℝ) ^ j * dist n n' +
          319488 * Real.sqrt 3 * Real.pi ^ 5 * (2 * Real.pi) ^ 3 *
            b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j * dist n n') /
          (2 * Real.pi * R) ^ 4) +
        ‖P n' * ((D n)⁻¹ ^ 3 - (D n')⁻¹ ^ 3)‖ := by
      exact add_le_add (div_le_div₀ (by positivity) hS (by positivity) hden) le_rfl
    _ ≤ (((2 * Real.pi * dist n n') *
            (26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j) +
          1966080 * Real.pi ^ 5 * (2 * Real.pi) ^ 4 * (2 : ℝ) ^ j * dist n n' +
          319488 * Real.sqrt 3 * Real.pi ^ 5 * (2 * Real.pi) ^ 3 *
            b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j * dist n n') /
          (2 * Real.pi * R) ^ 4) +
        79872 * Real.pi ^ 3 * (2 : ℝ) ^ j * dist n n' / R ^ 4 :=
      add_le_add_right hrecip _
    _ = (106496 * Real.pi ^ 3 +
          159744 * Real.sqrt 3 * Real.pi ^ 4 * b1A2SmoothTransitionDerivBound +
          1966080 * Real.pi ^ 5) * (2 : ℝ) ^ j * dist n n' / R ^ 4 := by
      field_simp [Real.pi_ne_zero, hR.ne']
      ring

end

end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- No-log geometric summation of the recombined uncut shells. -/
theorem norm_b1A2UncutRieszXXXDyadicBlockContribution_sub_le_fourth_recombined
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (N : ℕ) (n n' : TwoIndex)
    (hn : n 0 ≠ 0) (hn' : n' 0 ≠ 0)
    (hscale : R ≤ |(n 0 : ℝ)|) (hscale' : R ≤ |(n' 0 : ℝ)|) :
    ‖b1A2UncutRieszXXXDyadicBlockContribution μ N n -
      b1A2UncutRieszXXXDyadicBlockContribution μ N n'‖ ≤
      (106496 * Real.pi ^ 3 +
        159744 * Real.sqrt 3 * Real.pi ^ 4 * b1A2SmoothTransitionDerivBound +
        1966080 * Real.pi ^ 5) * ((2 : ℝ) ^ N - 1) * dist n n' / R ^ 4 := by
  let C : ℝ := 106496 * Real.pi ^ 3 +
    159744 * Real.sqrt 3 * Real.pi ^ 4 * b1A2SmoothTransitionDerivBound +
    1966080 * Real.pi ^ 5
  let B : ℝ := C * dist n n' / R ^ 4
  have hsingle (j : ℕ) :=
    norm_b1A2UncutRieszXXXDyadicContribution_sub_le_fourth_recombined
      hμ hR j n n' hn hn' hscale hscale'
  have hsecond : (∑ j ∈ Finset.range N, B * (2 : ℝ) ^ j) =
      B * ((2 : ℝ) ^ N - 1) := by
    calc
      (∑ j ∈ Finset.range N, B * (2 : ℝ) ^ j) =
          B * ∑ j ∈ Finset.range N, (2 : ℝ) ^ j := by rw [Finset.mul_sum]
      _ = B * ((2 : ℝ) ^ N - 1) := by rw [sum_two_pow_range_sub_one]
  change ‖(∑ j ∈ Finset.range N, b1A2UncutRieszXXXDyadicContribution μ j n) -
    ∑ j ∈ Finset.range N, b1A2UncutRieszXXXDyadicContribution μ j n'‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ j ∈ Finset.range N,
        (b1A2UncutRieszXXXDyadicContribution μ j n -
          b1A2UncutRieszXXXDyadicContribution μ j n')‖ ≤
        ∑ j ∈ Finset.range N, ‖b1A2UncutRieszXXXDyadicContribution μ j n -
          b1A2UncutRieszXXXDyadicContribution μ j n'‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range N, B * (2 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      exact (hsingle j).trans_eq (by dsimp [B, C]; ring)
    _ = (106496 * Real.pi ^ 3 +
          159744 * Real.sqrt 3 * Real.pi ^ 4 * b1A2SmoothTransitionDerivBound +
          1966080 * Real.pi ^ 5) * ((2 : ℝ) ^ N - 1) * dist n n' / R ^ 4 := by
      rw [hsecond]
      dsimp [B, C]
      ring

/-- At the dyadic spatial scale used by the no-log argument, the finite uncut
block already has the cubic coefficient-difference form required by the CZ
kernel estimate.  This theorem says nothing about the other physical channels,
the central core, or shells above `N`. -/
theorem norm_b1A2UncutRieszXXXDyadicBlockContribution_sub_le_cubic_of_scale
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) {N : ℕ} (n n' : TwoIndex)
    (hn : n 0 ≠ 0) (hn' : n' 0 ≠ 0)
    (hscale : R ≤ |(n 0 : ℝ)|) (hscale' : R ≤ |(n' 0 : ℝ)|)
    (hRN : R ≤ (2 : ℝ) ^ N) (hNR : (2 : ℝ) ^ N ≤ 2 * R) :
    ‖b1A2UncutRieszXXXDyadicBlockContribution μ N n -
      b1A2UncutRieszXXXDyadicBlockContribution μ N n'‖ ≤
      2 * (106496 * Real.pi ^ 3 +
        159744 * Real.sqrt 3 * Real.pi ^ 4 * b1A2SmoothTransitionDerivBound +
        1966080 * Real.pi ^ 5) * dist n n' / R ^ 3 := by
  let C : ℝ := 106496 * Real.pi ^ 3 +
    159744 * Real.sqrt 3 * Real.pi ^ 4 * b1A2SmoothTransitionDerivBound +
    1966080 * Real.pi ^ 5
  let B : ℝ := C * dist n n' / R ^ 4
  have hB : 0 ≤ B := by
    dsimp [B, C]
    have hBd := b1A2SmoothTransitionDerivBound_nonneg
    positivity
  have hblock := norm_b1A2UncutRieszXXXDyadicBlockContribution_sub_le_fourth_recombined
    hμ hR N n n' hn hn' hscale hscale'
  change _ ≤ 2 * C * dist n n' / R ^ 3
  calc
    ‖b1A2UncutRieszXXXDyadicBlockContribution μ N n -
      b1A2UncutRieszXXXDyadicBlockContribution μ N n'‖ ≤
        B * ((2 : ℝ) ^ N - 1) := by
      convert hblock using 1 <;> dsimp [B, C] <;> ring
    _ ≤ B * (2 * R) := by
      apply mul_le_mul_of_nonneg_left _ hB
      have hq : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      linarith
    _ = 2 * C * dist n n' / R ^ 3 := by
      dsimp [B]
      field_simp [hR.ne']

end

end SquareIce.MassiveMultiplier
