import SquareIce.Analysis.B1A2LowModelZeroSpatialDifference
import SquareIce.Analysis.B1A2LowModelZeroCutoffHigher
import SquareIce.Analysis.B1A2LowModelZeroInnerYYY
import SquareIce.Analysis.B1A2LowModelZeroMixedYXX
import SquareIce.Analysis.B1A2LowModelZeroMixedXYY
import SquareIce.Analysis.B1A2LowModelZeroCZ
import SquareIce.Analysis.SecondOrderPeriodicKernel

/-!
# No-log spatial shell/core assembly for the zero low model

Lower dyadic shells are estimated by their normalized third oscillation.  The
remaining core uses its genuine phase/support estimate.  Optimizing the split
gives a quarter-Hölder spatial bound, rather than the logarithmic loss from
summing the old uncut third-residual estimate at a fixed split.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

/-- Split a shell/core sum at a dyadic scale `q ≃ S`. -/ 
lemma norm_dyadic_shells_add_core_le_split
    {a : ℕ → ℂ} {z : ℂ} {R δ C D S q : ℝ} {N : ℕ}
    (hR : 0 < R) (hδ : 0 < δ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hS : 0 < S) (hSq : S ≤ q) (hqS : q ≤ 2 * S)
    (hqdef : q = (2 : ℝ) ^ N) (hshell : ∀ j < N, ‖a j‖ ≤ C * (2 : ℝ) ^ j / R ^ 3)
    (hcore : ‖z‖ ≤ D * δ / q ^ 3) :
    ‖(∑ j ∈ Finset.range N, a j) + z‖ ≤
      2 * C * S / R ^ 3 + D * δ / S ^ 3 := by
  have hq : 0 < q := hS.trans_le hSq
  have hsum : (∑ j ∈ Finset.range N, ‖a j‖) ≤
      (C / R ^ 3) * (q - 1) := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, C * (2 : ℝ) ^ j / R ^ 3 := by
        apply Finset.sum_le_sum
        intro j hj
        exact hshell j (Finset.mem_range.mp hj)
      _ = (C / R ^ 3) * (q - 1) := by
        simp_rw [show ∀ j : ℕ, C * (2 : ℝ) ^ j / R ^ 3 =
          (C / R ^ 3) * (2 : ℝ) ^ j by intro j; ring]
        rw [← Finset.mul_sum, sum_two_pow_range_sub_one, hqdef]
  have hsum' : (∑ j ∈ Finset.range N, ‖a j‖) ≤ 2 * C * S / R ^ 3 := by
    calc
      _ ≤ (C / R ^ 3) * (q - 1) := hsum
      _ ≤ (C / R ^ 3) * (2 * S) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hC (pow_pos hR 3).le)
        linarith
      _ = 2 * C * S / R ^ 3 := by ring
  have hcore' : ‖z‖ ≤ D * δ / S ^ 3 := by
    apply hcore.trans
    exact div_le_div_of_nonneg_left (mul_nonneg hD hδ.le)
      (pow_pos hS 3) (pow_le_pow_left₀ hS.le hSq 3)
  calc
    ‖(∑ j ∈ Finset.range N, a j) + z‖ ≤
        (∑ j ∈ Finset.range N, ‖a j‖) + ‖z‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    _ ≤ 2 * C * S / R ^ 3 + D * δ / S ^ 3 := add_le_add hsum' hcore'

/-- The exact fourth-root optimization of the dyadic split.  The hypotheses
are the normalized third-oscillation shell bound and the phase/support core
bound, both in their literal normalizations. -/ 
theorem exists_dyadic_shells_add_core_le_quarter_holder
    {a : ℕ → ℂ} {z : ℕ → ℂ} {R δ C D : ℝ}
    (hR : 1 ≤ R) (hδ : 1 ≤ δ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hshell : ∀ j, ‖a j‖ ≤ C * (2 : ℝ) ^ j / R ^ 3)
    (hcore : ∀ N, ‖z N‖ ≤ D * δ / ((2 : ℝ) ^ N) ^ 3) :
    ∃ N, ‖(∑ j ∈ Finset.range N, a j) + z N‖ ≤
      (2 * C + D) * (δ ^ ((4 : ℝ)⁻¹)) / (R ^ ((4 : ℝ)⁻¹)) ^ 9 := by
  let r : ℝ := R ^ ((4 : ℝ)⁻¹)
  let d : ℝ := δ ^ ((4 : ℝ)⁻¹)
  let S : ℝ := d * r ^ 3
  have hR0 : 0 < R := by linarith
  have hδ0 : 0 < δ := by linarith
  have hr : 0 < r := Real.rpow_pos_of_pos hR0 _
  have hd : 0 < d := Real.rpow_pos_of_pos hδ0 _
  have hr4 : r ^ 4 = R := by
    dsimp [r]
    simpa only [Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow hR0.le (by norm_num : (4 : ℕ) ≠ 0))
  have hd4 : d ^ 4 = δ := by
    dsimp [d]
    simpa only [Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow hδ0.le (by norm_num : (4 : ℕ) ≠ 0))
  have hr1 : 1 ≤ r := by
    dsimp [r]
    simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hR
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
  have hd1 : 1 ≤ d := by
    dsimp [d]
    simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hδ
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
  have hS1 : 1 ≤ S := by
    have hm := mul_le_mul_of_nonneg_left (one_le_pow₀ hr1 : (1 : ℝ) ≤ r ^ 3) hd.le
    dsimp [S]
    nlinarith
  obtain ⟨N, hSq, hqS⟩ := exists_nat_two_pow_spatial_scale
    (R := S) (by linarith : (1 / 2 : ℝ) ≤ S)
  refine ⟨N, ?_⟩
  have hsplit := norm_dyadic_shells_add_core_le_split
    (a := a) (z := z N) (R := R) (δ := δ) (C := C) (D := D)
    (S := S) (q := (2 : ℝ) ^ N) (N := N)
    hR0 hδ0 hC hD (by dsimp [S]; positivity) hSq hqS rfl
    (fun j hj => hshell j) (hcore N)
  change ‖(∑ j ∈ Finset.range N, a j) + z N‖ ≤ (2 * C + D) * d / r ^ 9
  calc
    _ ≤ 2 * C * S / R ^ 3 + D * δ / S ^ 3 := hsplit
    _ = 2 * C * (d * r ^ 3) / (r ^ 4) ^ 3 +
        D * d ^ 4 / (d * r ^ 3) ^ 3 := by
      dsimp [S]
      rw [hr4, hd4]
    _ = (2 * C + D) * d / r ^ 9 := by
      field_simp [hr.ne', hd.ne']

/-- Convert the optimized real bound to the Carleson quarter-Hölder shape. -/ 
lemma quarter_holder_shape {R δ C : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    C * δ ^ ((4 : ℝ)⁻¹) / (R ^ ((4 : ℝ)⁻¹)) ^ 9 =
      C * ((δ / R) ^ ((4 : ℝ)⁻¹)) / R ^ 2 := by
  have hr : 0 < R ^ ((4 : ℝ)⁻¹) := Real.rpow_pos_of_pos hR _
  have hr4 : (R ^ ((4 : ℝ)⁻¹)) ^ 4 = R :=
    Real.rpow_inv_natCast_pow hR.le (by norm_num : (4 : ℕ) ≠ 0)
  rw [Real.div_rpow hδ.le hR.le]
  calc
    C * δ ^ ((4 : ℝ)⁻¹) / (R ^ ((4 : ℝ)⁻¹)) ^ 9 =
        C * (δ ^ ((4 : ℝ)⁻¹) / R ^ ((4 : ℝ)⁻¹)) /
          ((R ^ ((4 : ℝ)⁻¹)) ^ 4) ^ 2 := by
      field_simp [hr.ne']
    _ = C * (δ ^ ((4 : ℝ)⁻¹) / R ^ ((4 : ℝ)⁻¹)) / R ^ 2 := by rw [hr4]

/-- The literal additional constant in the proved full XXX normalized bound. -/ 
noncomputable def b1A2ZeroModelOuterThirdConstant : ℝ :=
  3328 * (2 * Real.pi) ^ 3 +
    1440 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * b1A2SmoothTransitionDerivBound +
    30 * (48 * b1A2SmoothTransitionSecondDerivBound +
      16 * b1A2SmoothTransitionDerivBound) * (2 * Real.pi) ^ 2 +
    (9 / 4 : ℝ) * (192 * b1A2SmoothTransitionThirdDerivBound +
      192 * b1A2SmoothTransitionSecondDerivBound +
      16 * b1A2SmoothTransitionDerivBound) * Real.sqrt 3

lemma b1A2ZeroModelOuterThirdConstant_nonneg :
    0 ≤ b1A2ZeroModelOuterThirdConstant := by
  unfold b1A2ZeroModelOuterThirdConstant
  have h1 := b1A2SmoothTransitionDerivBound_nonneg
  have h2 := b1A2SmoothTransitionSecondDerivBound_nonneg
  have h3 := b1A2SmoothTransitionThirdDerivBound_nonneg
  positivity

/-- Full shell coefficient bound obtained from the literal outer third
oscillation, including every cutoff correction. -/ 
theorem norm_periodicKernel2_zeroModelShell_outer_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 0 ≠ 0) (hscale : R ≤ |(n 0 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n‖ ≤
      b1A2ZeroModelOuterThirdConstant * (2 : ℝ) ^ j / R ^ 3 := by
  rw [periodicKernel2_b1A2LowModelZeroDyadicShell_third_outer hμ j n hn]
  apply norm_periodicKernel2_partialXXX_b1A2LowModelZeroDyadicShell_div_le
    b1A2SmoothTransitionDerivBound_nonneg b1A2SmoothTransitionSecondDerivBound_nonneg
    b1A2SmoothTransitionThirdDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le
    abs_iteratedDeriv_two_smoothTransition_le abs_iteratedDeriv_three_smoothTransition_le
    hμ hR j n hn hscale

/-- Spatial difference of the full XXX shell coefficients.  No phase-only
cancellation is used: this is the triangle bound for the next shell/core
assembly. -/ 
lemma norm_zeroModelShell_sub_outer_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n n' : TwoIndex)
    (hn : n 0 ≠ 0) (hn' : n' 0 ≠ 0)
    (hscale : R ≤ |(n 0 : ℝ)|) (hscale' : R ≤ |(n' 0 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n -
      periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n'‖ ≤
        (2 * b1A2ZeroModelOuterThirdConstant) * (2 : ℝ) ^ j / R ^ 3 := by
  calc
    _ ≤ ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n‖ +
        ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n'‖ := norm_sub_le _ _
    _ ≤ b1A2ZeroModelOuterThirdConstant * (2 : ℝ) ^ j / R ^ 3 +
        b1A2ZeroModelOuterThirdConstant * (2 : ℝ) ^ j / R ^ 3 :=
      add_le_add (norm_periodicKernel2_zeroModelShell_outer_le hμ hR j n hn hscale)
        (norm_periodicKernel2_zeroModelShell_outer_le hμ hR j n' hn' hscale')
    _ = (2 * b1A2ZeroModelOuterThirdConstant) * (2 : ℝ) ^ j / R ^ 3 := by ring


/-- **Literal zero-model spatial difference from any normalized full-shell
bound.**  The split is chosen from `dist n n'`; neither a logarithmic block
loss nor a non-straddling substitution into a zero denominator is used. -/ 
theorem norm_periodicKernel2_zeroModel_sub_of_shell_bound
    {μ R : ℝ} (hμ : 0 < μ) (hR : 1 ≤ R) {δ : ℝ} (hδ : 1 ≤ δ)
    {C : ℝ} (hC : 0 ≤ C) (n n' : TwoIndex)
    (hshell : ∀ j, ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n -
      periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n'‖ ≤
        (2 * C) * (2 : ℝ) ^ j / R ^ 3)
    (hd : dist n n' = δ) :
    ‖periodicKernel2 (b1A2LowModelZero μ) n -
      periodicKernel2 (b1A2LowModelZero μ) n'‖ ≤
        (4 * C + 4 * Real.pi) * (δ / R) ^ ((4 : ℝ)⁻¹) / R ^ 2 := by
  let a : ℕ → ℂ := fun j =>
    periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n -
      periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n'
  let z : ℕ → ℂ := fun N =>
    periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n -
      periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n'
  obtain ⟨N, hN⟩ := exists_dyadic_shells_add_core_le_quarter_holder
    (a := a) (z := z) (R := R) (δ := δ)
    (C := 2 * C) (D := 4 * Real.pi)
    hR hδ (mul_nonneg (by norm_num) hC)
    (by positivity)
    (by
      intro j
      exact hshell j)
    (by
      intro M
      simpa only [z, hd] using
        norm_periodicKernel2_b1A2LowModelZeroDyadicCore_sub_le hμ M n n')
  have ht := periodicKernel2_b1A2LowModelZero_dyadic_telescope hμ N n
  have ht' := periodicKernel2_b1A2LowModelZero_dyadic_telescope hμ N n'
  rw [ht, ht']
  have hid :
      (∑ j ∈ Finset.range N, periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n) +
          periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n -
        ((∑ j ∈ Finset.range N, periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n') +
          periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n') =
      (∑ j ∈ Finset.range N, a j) + z N := by
    dsimp [a, z]
    rw [Finset.sum_sub_distrib]
    ring
  rw [hid]
  have hR0 : 0 < R := by linarith
  have hδ0 : 0 < δ := by linarith
  calc
    _ ≤ (2 * (2 * C) + 4 * Real.pi) *
        δ ^ ((4 : ℝ)⁻¹) / (R ^ ((4 : ℝ)⁻¹)) ^ 9 := hN
    _ = (4 * C + 4 * Real.pi) *
        δ ^ ((4 : ℝ)⁻¹) / (R ^ ((4 : ℝ)⁻¹)) ^ 9 := by ring
    _ = _ := quarter_holder_shape hR0 hδ0


/-- Outer-third specialization of the literal spatial assembly. -/ 
theorem norm_periodicKernel2_zeroModel_sub_outer_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 1 ≤ R) {δ : ℝ} (hδ : 1 ≤ δ)
    (n n' : TwoIndex) (hn : n 0 ≠ 0) (hn' : n' 0 ≠ 0)
    (hscale : R ≤ |(n 0 : ℝ)|) (hscale' : R ≤ |(n' 0 : ℝ)|)
    (hd : dist n n' = δ) :
    ‖periodicKernel2 (b1A2LowModelZero μ) n -
      periodicKernel2 (b1A2LowModelZero μ) n'‖ ≤
        (4 * b1A2ZeroModelOuterThirdConstant + 4 * Real.pi) *
          (δ / R) ^ ((4 : ℝ)⁻¹) / R ^ 2 :=
  norm_periodicKernel2_zeroModel_sub_of_shell_bound hμ hR hδ
    b1A2ZeroModelOuterThirdConstant_nonneg n n'
    (fun j => norm_zeroModelShell_sub_outer_le hμ (by linarith) j n n'
      hn hn' hscale hscale') hd


/-- Two outer followed by one inner integration by parts. -/
theorem periodicKernel2_two_outer_one_inner_of_smoothPeriodicLow
    {m : ℝ → ℝ → ℂ} (h : SmoothPeriodicLow m) (n : TwoIndex)
    (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0) :
    periodicKernel2 m n = periodicKernel2 (partialY (partialX (partialX m))) n /
      ((2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 2 *
        (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ))) := by
  have hx := contDiff_partialX h.smooth
  have hxx := contDiff_partialX hx
  have hpx1 := periodicX_partialX (h.smooth.differentiable (by simp)) h.periodic_x
  have hpx2 := periodicX_partialX (hx.differentiable (by simp)) hpx1
  have hpy1 := periodicY_partialX (h.smooth.differentiable (by simp)) h.periodic_y
  have hpy2 := periodicY_partialX (hx.differentiable (by simp)) hpy1
  rw [periodicKernel2_eq_second_outer_secondOrder
    h.smooth.continuous hx.continuous hxx.continuous
    h.periodic_x hpx1 hpx2
    (hasDerivAt_partialX (h.smooth.differentiable (by simp)))
    (hasDerivAt_partialX (hx.differentiable (by simp))) n hn0]
  rw [periodicKernel2_eq_first_inner_secondOrder hpy2
    (hasDerivAt_partialY (hxx.differentiable (by simp)))
    (fun x => continuous_right (contDiff_partialY hxx).continuous x) n hn1]
  ring

/-- Two inner followed by one outer integration by parts. -/
theorem periodicKernel2_one_outer_two_inner_of_smoothPeriodicLow
    {m : ℝ → ℝ → ℂ} (h : SmoothPeriodicLow m) (n : TwoIndex)
    (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0) :
    periodicKernel2 m n = periodicKernel2 (partialX (partialY (partialY m))) n /
      ((2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) *
        (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 2) := by
  have hy := contDiff_partialY h.smooth
  have hyy := contDiff_partialY hy
  have hpy1 := periodicY_partialY (h.smooth.differentiable (by simp)) h.periodic_y
  have hpy2 := periodicY_partialY (hy.differentiable (by simp)) hpy1
  have hpx1 := periodicX_partialY (h.smooth.differentiable (by simp)) h.periodic_x
  have hpx2 := periodicX_partialY (hy.differentiable (by simp)) hpx1
  have hpx3 := periodicX_partialX (hyy.differentiable (by simp)) hpx2
  rw [periodicKernel2_eq_second_inner_secondOrder
    h.periodic_y hpy1
    (hasDerivAt_partialY (h.smooth.differentiable (by simp)))
    (hasDerivAt_partialY (hy.differentiable (by simp)))
    (fun x => continuous_right hyy.continuous x) n hn1]
  rw [periodicKernel2_eq_first_outer_secondOrder
    hyy.continuous (contDiff_partialX hyy).continuous hpx2 hpx3
    (hasDerivAt_partialX (hyy.differentiable (by simp))) n hn0]
  ring

/-- The full inner third constant has the same proved expression as XXX. -/
noncomputable def b1A2ZeroModelInnerThirdConstant : ℝ :=
  b1A2ZeroModelOuterThirdConstant

lemma b1A2ZeroModelInnerThirdConstant_nonneg :
    0 ≤ b1A2ZeroModelInnerThirdConstant :=
  b1A2ZeroModelOuterThirdConstant_nonneg

/-- Full shell coefficient bound through the literal inner third channel. -/
theorem norm_periodicKernel2_zeroModelShell_inner_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 1 ≠ 0) (hscale : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n‖ ≤
      b1A2ZeroModelInnerThirdConstant * (2 : ℝ) ^ j / R ^ 3 := by
  rw [periodicKernel2_b1A2LowModelZeroDyadicShell_third_inner hμ j n hn]
  exact norm_periodicKernel2_partialYYY_b1A2LowModelZeroDyadicShell_div_le_proved
    hμ hR j n hn hscale

lemma norm_zeroModelShell_sub_inner_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n n' : TwoIndex)
    (hn : n 1 ≠ 0) (hn' : n' 1 ≠ 0)
    (hscale : R ≤ |(n 1 : ℝ)|) (hscale' : R ≤ |(n' 1 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n -
      periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n'‖ ≤
        (2 * b1A2ZeroModelInnerThirdConstant) * (2 : ℝ) ^ j / R ^ 3 := by
  calc
    _ ≤ ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n‖ +
        ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n'‖ := norm_sub_le _ _
    _ ≤ b1A2ZeroModelInnerThirdConstant * (2 : ℝ) ^ j / R ^ 3 +
        b1A2ZeroModelInnerThirdConstant * (2 : ℝ) ^ j / R ^ 3 :=
      add_le_add (norm_periodicKernel2_zeroModelShell_inner_le hμ hR j n hn hscale)
        (norm_periodicKernel2_zeroModelShell_inner_le hμ hR j n' hn' hscale')
    _ = _ := by ring

/-- Inner-third specialization of the literal spatial assembly. -/
theorem norm_periodicKernel2_zeroModel_sub_inner_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 1 ≤ R) {δ : ℝ} (hδ : 1 ≤ δ)
    (n n' : TwoIndex) (hn : n 1 ≠ 0) (hn' : n' 1 ≠ 0)
    (hscale : R ≤ |(n 1 : ℝ)|) (hscale' : R ≤ |(n' 1 : ℝ)|)
    (hd : dist n n' = δ) :
    ‖periodicKernel2 (b1A2LowModelZero μ) n -
      periodicKernel2 (b1A2LowModelZero μ) n'‖ ≤
        (4 * b1A2ZeroModelInnerThirdConstant + 4 * Real.pi) *
          (δ / R) ^ ((4 : ℝ)⁻¹) / R ^ 2 :=
  norm_periodicKernel2_zeroModel_sub_of_shell_bound hμ hR hδ
    b1A2ZeroModelInnerThirdConstant_nonneg n n'
    (fun j => norm_zeroModelShell_sub_inner_le hμ (by linarith) j n n'
      hn hn' hscale hscale') hd

/-- Proved constant in the complete YXX normalized estimate. -/
noncomputable def b1A2ZeroModelYXXThirdConstant : ℝ :=
  2432 * (2 * Real.pi) ^ 3 +
    480 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * b1A2SmoothTransitionDerivBound +
    1152 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * b1A2SmoothTransitionDerivBound +
    30 * (48 * b1A2SmoothTransitionSecondDerivBound +
      16 * b1A2SmoothTransitionDerivBound) * (2 * Real.pi) ^ 2 +
    (9 / 4 : ℝ) * (192 * b1A2SmoothTransitionThirdDerivBound +
      192 * b1A2SmoothTransitionSecondDerivBound +
      16 * b1A2SmoothTransitionDerivBound) * Real.sqrt 3

lemma b1A2ZeroModelYXXThirdConstant_nonneg : 0 ≤ b1A2ZeroModelYXXThirdConstant := by
  unfold b1A2ZeroModelYXXThirdConstant
  have h1 := b1A2SmoothTransitionDerivBound_nonneg
  have h2 := b1A2SmoothTransitionSecondDerivBound_nonneg
  have h3 := b1A2SmoothTransitionThirdDerivBound_nonneg
  positivity

/-- Proved constant in the complete XYY normalized estimate. -/
noncomputable def b1A2ZeroModelXYYThirdConstant : ℝ :=
  2432 * (2 * Real.pi) ^ 3 +
    480 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * b1A2SmoothTransitionDerivBound +
    1152 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * b1A2SmoothTransitionDerivBound +
    960 * b1A2SmoothTransitionSecondDerivBound * (2 * Real.pi) ^ 2 +
    10 * (48 * b1A2SmoothTransitionSecondDerivBound +
      16 * b1A2SmoothTransitionDerivBound) * (2 * Real.pi) ^ 2 +
    (9 / 4 : ℝ) * (192 * b1A2SmoothTransitionThirdDerivBound +
      64 * b1A2SmoothTransitionSecondDerivBound) * Real.sqrt 3

lemma b1A2ZeroModelXYYThirdConstant_nonneg : 0 ≤ b1A2ZeroModelXYYThirdConstant := by
  unfold b1A2ZeroModelXYYThirdConstant
  have h1 := b1A2SmoothTransitionDerivBound_nonneg
  have h2 := b1A2SmoothTransitionSecondDerivBound_nonneg
  have h3 := b1A2SmoothTransitionThirdDerivBound_nonneg
  positivity

/-- Full shell bound through YXX, retaining denominator `n₀² n₁`. -/
theorem norm_periodicKernel2_zeroModelShell_YXX_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0)
    (hscale0 : R ≤ |(n 0 : ℝ)|) (hscale1 : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n‖ ≤
      b1A2ZeroModelYXXThirdConstant * (2 : ℝ) ^ j / R ^ 3 := by
  rw [periodicKernel2_two_outer_one_inner_of_smoothPeriodicLow
    (smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j) n hn0 hn1]
  exact norm_periodicKernel2_partialYXX_b1A2LowModelZeroDyadicShell_div_le_proved
    hμ hR j n hn0 hn1 hscale0 hscale1

/-- Full shell bound through XYY, retaining denominator `n₀ n₁²`. -/
theorem norm_periodicKernel2_zeroModelShell_XYY_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0)
    (hscale0 : R ≤ |(n 0 : ℝ)|) (hscale1 : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n‖ ≤
      b1A2ZeroModelXYYThirdConstant * (2 : ℝ) ^ j / R ^ 3 := by
  rw [periodicKernel2_one_outer_two_inner_of_smoothPeriodicLow
    (smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j) n hn0 hn1]
  exact XYY.norm_periodicKernel2_partialXYY_shell_div_le_proved
    hμ hR j n hn0 hn1 hscale0 hscale1

lemma norm_zeroModelShell_sub_YXX_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n n' : TwoIndex)
    (hn0 : n 0 ≠ 0) (hn0' : n' 0 ≠ 0) (hn1 : n 1 ≠ 0) (hn1' : n' 1 ≠ 0)
    (hscale0 : R ≤ |(n 0 : ℝ)|) (hscale0' : R ≤ |(n' 0 : ℝ)|)
    (hscale1 : R ≤ |(n 1 : ℝ)|) (hscale1' : R ≤ |(n' 1 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n -
      periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n'‖ ≤
        (2 * b1A2ZeroModelYXXThirdConstant) * (2 : ℝ) ^ j / R ^ 3 := by
  calc
    _ ≤ ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n‖ +
        ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n'‖ := norm_sub_le _ _
    _ ≤ b1A2ZeroModelYXXThirdConstant * (2 : ℝ) ^ j / R ^ 3 +
        b1A2ZeroModelYXXThirdConstant * (2 : ℝ) ^ j / R ^ 3 :=
      add_le_add
        (norm_periodicKernel2_zeroModelShell_YXX_le hμ hR j n hn0 hn1 hscale0 hscale1)
        (norm_periodicKernel2_zeroModelShell_YXX_le hμ hR j n' hn0' hn1' hscale0' hscale1')
    _ = _ := by ring

lemma norm_zeroModelShell_sub_XYY_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n n' : TwoIndex)
    (hn0 : n 0 ≠ 0) (hn0' : n' 0 ≠ 0) (hn1 : n 1 ≠ 0) (hn1' : n' 1 ≠ 0)
    (hscale0 : R ≤ |(n 0 : ℝ)|) (hscale0' : R ≤ |(n' 0 : ℝ)|)
    (hscale1 : R ≤ |(n 1 : ℝ)|) (hscale1' : R ≤ |(n' 1 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n -
      periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n'‖ ≤
        (2 * b1A2ZeroModelXYYThirdConstant) * (2 : ℝ) ^ j / R ^ 3 := by
  calc
    _ ≤ ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n‖ +
        ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n'‖ := norm_sub_le _ _
    _ ≤ b1A2ZeroModelXYYThirdConstant * (2 : ℝ) ^ j / R ^ 3 +
        b1A2ZeroModelXYYThirdConstant * (2 : ℝ) ^ j / R ^ 3 :=
      add_le_add
        (norm_periodicKernel2_zeroModelShell_XYY_le hμ hR j n hn0 hn1 hscale0 hscale1)
        (norm_periodicKernel2_zeroModelShell_XYY_le hμ hR j n' hn0' hn1' hscale0' hscale1')
    _ = _ := by ring

/-- Spatial assembly through YXX under its actual two-axis scale hypotheses. -/
theorem norm_periodicKernel2_zeroModel_sub_YXX_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 1 ≤ R) {δ : ℝ} (hδ : 1 ≤ δ)
    (n n' : TwoIndex)
    (hn0 : n 0 ≠ 0) (hn0' : n' 0 ≠ 0) (hn1 : n 1 ≠ 0) (hn1' : n' 1 ≠ 0)
    (hscale0 : R ≤ |(n 0 : ℝ)|) (hscale0' : R ≤ |(n' 0 : ℝ)|)
    (hscale1 : R ≤ |(n 1 : ℝ)|) (hscale1' : R ≤ |(n' 1 : ℝ)|)
    (hd : dist n n' = δ) :
    ‖periodicKernel2 (b1A2LowModelZero μ) n -
      periodicKernel2 (b1A2LowModelZero μ) n'‖ ≤
        (4 * b1A2ZeroModelYXXThirdConstant + 4 * Real.pi) *
          (δ / R) ^ ((4 : ℝ)⁻¹) / R ^ 2 :=
  norm_periodicKernel2_zeroModel_sub_of_shell_bound hμ hR hδ
    b1A2ZeroModelYXXThirdConstant_nonneg n n'
    (fun j => norm_zeroModelShell_sub_YXX_le hμ (by linarith) j n n'
      hn0 hn0' hn1 hn1' hscale0 hscale0' hscale1 hscale1') hd

/-- Spatial assembly through XYY under its actual two-axis scale hypotheses. -/
theorem norm_periodicKernel2_zeroModel_sub_XYY_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 1 ≤ R) {δ : ℝ} (hδ : 1 ≤ δ)
    (n n' : TwoIndex)
    (hn0 : n 0 ≠ 0) (hn0' : n' 0 ≠ 0) (hn1 : n 1 ≠ 0) (hn1' : n' 1 ≠ 0)
    (hscale0 : R ≤ |(n 0 : ℝ)|) (hscale0' : R ≤ |(n' 0 : ℝ)|)
    (hscale1 : R ≤ |(n 1 : ℝ)|) (hscale1' : R ≤ |(n' 1 : ℝ)|)
    (hd : dist n n' = δ) :
    ‖periodicKernel2 (b1A2LowModelZero μ) n -
      periodicKernel2 (b1A2LowModelZero μ) n'‖ ≤
        (4 * b1A2ZeroModelXYYThirdConstant + 4 * Real.pi) *
          (δ / R) ^ ((4 : ℝ)⁻¹) / R ^ 2 :=
  norm_periodicKernel2_zeroModel_sub_of_shell_bound hμ hR hδ
    b1A2ZeroModelXYYThirdConstant_nonneg n n'
    (fun j => norm_zeroModelShell_sub_XYY_le hμ (by linarith) j n n'
      hn0 hn0' hn1 hn1' hscale0 hscale0' hscale1 hscale1') hd


/-- Replacing the spatial scale by half costs at most eight in the
quarter-Hölder normalization. -/
lemma quarter_holder_half_scale {R δ A : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hA : 0 ≤ A) :
    A * (δ / (R / 2)) ^ ((4 : ℝ)⁻¹) / (R / 2) ^ 2 ≤
      (8 * A) * (δ / R) ^ ((4 : ℝ)⁻¹) / R ^ 2 := by
  have hfactor : (2 : ℝ) ^ ((4 : ℝ)⁻¹) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : ((4 : ℝ)⁻¹) ≤ 1)
  have hbase : δ / (R / 2) = 2 * (δ / R) := by
    field_simp [hR.ne']
  have hden : (R / 2) ^ 2 = R ^ 2 / 4 := by ring
  rw [hbase, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
    (div_nonneg hδ.le hR.le), hden]
  have hshape : 0 ≤ (δ / R) ^ ((4 : ℝ)⁻¹) / R ^ 2 := by positivity
  calc
    A * ((2 : ℝ) ^ ((4 : ℝ)⁻¹) * (δ / R) ^ ((4 : ℝ)⁻¹)) / (R ^ 2 / 4) =
        (4 * A * (2 : ℝ) ^ ((4 : ℝ)⁻¹)) *
          ((δ / R) ^ ((4 : ℝ)⁻¹) / R ^ 2) := by
      field_simp [hR.ne']
    _ ≤ (8 * A) * ((δ / R) ^ ((4 : ℝ)⁻¹) / R ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ hshape
      nlinarith [mul_le_mul_of_nonneg_left hfactor hA]
    _ = (8 * A) * (δ / R) ^ ((4 : ℝ)⁻¹) / R ^ 2 := by ring

/-- **Uniform non-straddling spatial Hölder estimate for the literal zero
model.**  An attaining coordinate supplies the third derivative.  The
non-straddling hypothesis proves both that its two denominators are nonzero
and that both have scale at least half the full lattice distance. -/
theorem norm_periodicKernel2_zeroModel_sub_nonStraddling
    {μ : ℝ} (hμ : 0 < μ) {n n' : TwoIndex} (hn : n ≠ 0)
    (hsep : 2 * dist n n' ≤ dist n 0) :
    ‖periodicKernel2 (b1A2LowModelZero μ) n -
      periodicKernel2 (b1A2LowModelZero μ) n'‖ ≤
        (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) *
          (dist n n' / dist n 0) ^ ((4 : ℝ)⁻¹) / (dist n 0) ^ 2 := by
  by_cases hnn' : n = n'
  · subst n'
    simp only [sub_self, norm_zero, dist_self, zero_div]
    have hC := b1A2ZeroModelOuterThirdConstant_nonneg
    have hR : 0 < dist n 0 := dist_pos.mpr hn
    positivity
  let R : ℝ := dist n 0
  let δ : ℝ := dist n n'
  have hR1 : 1 ≤ R := one_le_twoIndex_dist hn
  have hδ1 : 1 ≤ δ := one_le_twoIndex_dist hnn'
  have hR0 : 0 < R := by dsimp [R]; positivity
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hsep' : 2 * δ ≤ R := hsep
  obtain ⟨⟨i, hi⟩, hall⟩ := (dist_pi_eq_iff hR0).mp (rfl : dist n 0 = R)
  have hcoord : dist (n i) ((0 : TwoIndex) i) = R := hi
  have habs : |(n i : ℝ)| = R := by
    simpa [Int.dist_eq, Int.norm_eq_abs] using hcoord
  have hn_i : n i ≠ 0 := by
    intro hz
    rw [hz] at habs
    norm_num at habs
    linarith
  have hnear : dist (n i) (n' i) ≤ δ := by
    calc
      _ ≤ dist n n' := dist_le_pi_dist n n' i
      _ = δ := rfl
  have htriangle := dist_triangle (n i) (n' i) ((0 : TwoIndex) i)
  rw [hcoord] at htriangle
  have hfar' : R / 2 ≤ dist (n' i) ((0 : TwoIndex) i) := by
    have hdist : dist (n' i) ((0 : TwoIndex) i) = |(n' i : ℝ)| := by
      simp [Int.dist_eq, Int.norm_eq_abs]
    rw [hdist]
    have habs' := habs
    rw [← habs'] at htriangle
    nlinarith
  have hn_i' : n' i ≠ 0 := by
    intro hz
    rw [hz] at hfar'
    norm_num at hfar'
    have : 0 < R / 2 := by positivity
    linarith
  have habs' : |(n' i : ℝ)| = dist (n' i) ((0 : TwoIndex) i) := by
    simp [Int.dist_eq, Int.norm_eq_abs]
  have hscale : R / 2 ≤ |(n i : ℝ)| := by
    rw [habs]
    have : 0 ≤ R := hR0.le
    linarith
  have hscale' : R / 2 ≤ |(n' i : ℝ)| := by
    rw [habs']
    exact hfar'
  have hS1 : 1 ≤ R / 2 := by linarith
  have hmain (C : ℝ) (hC : 0 ≤ C)
      (hbound : ‖periodicKernel2 (b1A2LowModelZero μ) n -
        periodicKernel2 (b1A2LowModelZero μ) n'‖ ≤
          (4 * C + 4 * Real.pi) * (δ / (R / 2)) ^ ((4 : ℝ)⁻¹) / (R / 2) ^ 2) :
      ‖periodicKernel2 (b1A2LowModelZero μ) n -
        periodicKernel2 (b1A2LowModelZero μ) n'‖ ≤
        (32 * C + 32 * Real.pi) * (δ / R) ^ ((4 : ℝ)⁻¹) / R ^ 2 := by
    have hh := quarter_holder_half_scale
      (R := R) (δ := δ) (A := 4 * C + 4 * Real.pi)
      hR0 hδ0 (by positivity)
    have hc : 8 * (4 * C + 4 * Real.pi) = 32 * C + 32 * Real.pi := by ring
    rw [hc] at hh
    exact hbound.trans hh
  fin_cases i
  · have hout := norm_periodicKernel2_zeroModel_sub_outer_le
      hμ hS1 hδ1 n n' hn_i hn_i' hscale hscale' rfl
    exact hmain b1A2ZeroModelOuterThirdConstant
      b1A2ZeroModelOuterThirdConstant_nonneg hout
  · have hinn := norm_periodicKernel2_zeroModel_sub_inner_le
      hμ hS1 hδ1 n n' hn_i hn_i' hscale hscale' rfl
    have heq : b1A2ZeroModelInnerThirdConstant = b1A2ZeroModelOuterThirdConstant := rfl
    rw [heq] at hinn
    exact hmain b1A2ZeroModelOuterThirdConstant
      b1A2ZeroModelOuterThirdConstant_nonneg hinn


/-- No-log size from any normalized full-shell bound. -/
theorem norm_periodicKernel2_zeroModel_of_shell_bound
    {μ R : ℝ} (hμ : 0 < μ) (hR : 1 ≤ R) {C : ℝ} (hC : 0 ≤ C)
    (n : TwoIndex)
    (hshell : ∀ j, ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n‖ ≤
      C * (2 : ℝ) ^ j / R ^ 3) :
    ‖periodicKernel2 (b1A2LowModelZero μ) n‖ ≤ 3 * (C + 2) / R ^ 2 := by
  have hR0 : 0 < R := by linarith
  obtain ⟨N, hRN, hNR⟩ := exists_nat_two_pow_spatial_scale
    (R := R) (by linarith : (1 / 2 : ℝ) ≤ R)
  rw [periodicKernel2_b1A2LowModelZero_dyadic_telescope hμ N n]
  apply norm_dyadic_shells_add_core_le_three
    (a := fun j => periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n)
    (z := periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n)
    (C := C + 2) hR0 (by positivity) hRN hNR
  · intro j hj
    apply (hshell j).trans
    have hpow : 0 ≤ (2 : ℝ) ^ j / R ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_right (show C ≤ C + 2 by linarith) hpow
    convert hmul using 1 <;> ring
  · apply (norm_periodicKernel2_b1A2LowModelZeroDyadicCore_le_two_div hμ N n).trans
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem norm_periodicKernel2_zeroModel_outer_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 1 ≤ R)
    (n : TwoIndex) (hn : n 0 ≠ 0) (hscale : R ≤ |(n 0 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZero μ) n‖ ≤
      3 * (b1A2ZeroModelOuterThirdConstant + 2) / R ^ 2 :=
  norm_periodicKernel2_zeroModel_of_shell_bound hμ hR
    b1A2ZeroModelOuterThirdConstant_nonneg n
    (fun j => norm_periodicKernel2_zeroModelShell_outer_le hμ (by linarith) j n hn hscale)

theorem norm_periodicKernel2_zeroModel_inner_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 1 ≤ R)
    (n : TwoIndex) (hn : n 1 ≠ 0) (hscale : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZero μ) n‖ ≤
      3 * (b1A2ZeroModelInnerThirdConstant + 2) / R ^ 2 :=
  norm_periodicKernel2_zeroModel_of_shell_bound hμ hR
    b1A2ZeroModelInnerThirdConstant_nonneg n
    (fun j => norm_periodicKernel2_zeroModelShell_inner_le hμ (by linarith) j n hn hscale)

/-- Mass-uniform no-log size for every nonzero lattice coefficient. -/
theorem norm_periodicKernel2_zeroModel_ne_zero_le
    {μ : ℝ} (hμ : 0 < μ) {n : TwoIndex} (hn : n ≠ 0) :
    ‖periodicKernel2 (b1A2LowModelZero μ) n‖ ≤
      3 * (b1A2ZeroModelOuterThirdConstant + 2) / (dist n 0) ^ 2 := by
  let R := dist n 0
  have hR1 : 1 ≤ R := one_le_twoIndex_dist hn
  have hR0 : 0 < R := by dsimp [R]; positivity
  obtain ⟨⟨i, hi⟩, hall⟩ := (dist_pi_eq_iff hR0).mp (rfl : dist n 0 = R)
  have hcoord : dist (n i) ((0 : TwoIndex) i) = R := hi
  have habs : |(n i : ℝ)| = R := by
    simpa [Int.norm_eq_abs] using hcoord
  have hn_i : n i ≠ 0 := by
    intro hz
    rw [hz] at habs
    norm_num at habs
    linarith
  have hscale : R ≤ |(n i : ℝ)| := le_of_eq habs.symm
  fin_cases i
  · exact norm_periodicKernel2_zeroModel_outer_le hμ hR1 n hn_i hscale
  · have h := norm_periodicKernel2_zeroModel_inner_le hμ hR1 n hn_i hscale
    exact h

lemma b1A2ZeroModelSpatialBase_nonneg :
    0 ≤ 32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi := by
  have h := b1A2ZeroModelOuterThirdConstant_nonneg
  nlinarith [Real.pi_pos]

lemma b1A2ZeroModelSizeCZConstant_nonneg :
    0 ≤ 27 * (b1A2ZeroModelOuterThirdConstant + 2) := by
  have h := b1A2ZeroModelOuterThirdConstant_nonneg
  nlinarith

lemma b1A2ZeroModelSpatialCZConstant_nonneg :
    0 ≤ 9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) :=
  mul_nonneg (by norm_num) b1A2ZeroModelSpatialBase_nonneg

/-- Real ball-volume comparison in the form used to turn coefficient decay
into the Carleson reciprocal-volume normalization. -/
lemma one_div_dist_sq_le_nine_div_realVol {x y : TwoIndex} (hxy : x ≠ y) :
    1 / (dist x y) ^ 2 ≤ 9 / Real.vol x y := by
  have hpos : 0 < dist x y ^ 2 := sq_pos_of_pos (dist_pos.mpr hxy)
  have hVpos := twoIndex_realVol_pos hxy
  apply (div_le_div_iff₀ hpos hVpos).2
  simpa using twoIndex_realVol_le_nine_dist_sq hxy

/-- **Literal zero-model off-diagonal size in Carleson normalization.** -/
theorem norm_convolutionCZKernel_zeroModel_le
    {μ : ℝ} (hμ : 0 < μ) (x y : TwoIndex) :
    ‖convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x y‖ ≤
      (27 * (b1A2ZeroModelOuterThirdConstant + 2)) / Real.vol x y := by
  by_cases hxy : x = y
  · subst y
    rw [convolutionCZKernel_eq_zero_of_eq, norm_zero]
    exact div_nonneg b1A2ZeroModelSizeCZConstant_nonneg measureReal_nonneg
  have hn : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hr : dist (x - y) 0 = dist x y := by
    rw [dist_eq_norm, sub_zero, ← dist_eq_norm]
  rw [convolutionCZKernel_of_ne _ hxy]
  have hsize := norm_periodicKernel2_zeroModel_ne_zero_le hμ hn
  rw [hr] at hsize
  have hv := one_div_dist_sq_le_nine_div_realVol (x := x) (y := y) hxy
  have hC : 0 ≤ 3 * (b1A2ZeroModelOuterThirdConstant + 2) := by
    have h := b1A2ZeroModelOuterThirdConstant_nonneg
    nlinarith
  calc
    _ ≤ 3 * (b1A2ZeroModelOuterThirdConstant + 2) / (dist x y) ^ 2 := hsize
    _ = (3 * (b1A2ZeroModelOuterThirdConstant + 2)) * (1 / (dist x y) ^ 2) := by ring
    _ ≤ (3 * (b1A2ZeroModelOuterThirdConstant + 2)) * (9 / Real.vol x y) :=
      mul_le_mul_of_nonneg_left hv hC
    _ = (27 * (b1A2ZeroModelOuterThirdConstant + 2)) / Real.vol x y := by ring

/-- Literal right-variable spatial estimate in Carleson normalization. -/
theorem norm_convolutionCZKernel_zeroModel_sub_le
    {μ : ℝ} (hμ : 0 < μ) {x y y' : TwoIndex}
    (hsep : 2 * dist y y' ≤ dist x y) :
    ‖convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x y -
      convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x y'‖ ≤
      (9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi)) *
        (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) / Real.vol x y := by
  by_cases hxy : x = y
  · subst x
    have hyy' : y = y' := by
      apply dist_eq_zero.mp
      have hd : dist y y' = 0 := by
        have hn := dist_nonneg (x := y) (y := y')
        simp only [dist_self] at hsep
        nlinarith
      exact hd
    subst y'
    simp only [sub_self, norm_zero, dist_self, zero_div,
      Real.zero_rpow (by norm_num : ((4 : ℝ)⁻¹) ≠ 0), mul_zero, zero_div]
    exact le_rfl
  have hxy' : x ≠ y' := by
    intro h
    subst y'
    have hd : dist x y = 0 := by
      have hn := dist_nonneg (x := x) (y := y)
      rw [dist_comm y x] at hsep
      nlinarith
    exact hxy (dist_eq_zero.mp hd)
  have hn : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hn' : x - y' ≠ 0 := sub_ne_zero.mpr hxy'
  have hnr : dist (x - y) 0 = dist x y := by
    rw [dist_eq_norm, sub_zero, ← dist_eq_norm]
  have hdn : dist (x - y) (x - y') = dist y y' := dist_sub_left x y y'
  have hcoef : 2 * dist (x - y) (x - y') ≤ dist (x - y) 0 := by
    rw [hdn, hnr]
    exact hsep
  have h := norm_periodicKernel2_zeroModel_sub_nonStraddling hμ hn hcoef
  rw [hdn, hnr] at h
  rw [convolutionCZKernel_of_ne _ hxy, convolutionCZKernel_of_ne _ hxy']
  have hv := one_div_dist_sq_le_nine_div_realVol (x := x) (y := y) hxy
  have hfactor : 0 ≤ (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) := by positivity
  have hC : 0 ≤ 32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi :=
    b1A2ZeroModelSpatialBase_nonneg
  calc
    _ ≤ (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) *
        (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) / (dist x y) ^ 2 := h
    _ = ((32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) *
        (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹)) * (1 / (dist x y) ^ 2) := by ring
    _ ≤ ((32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) *
        (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹)) * (9 / Real.vol x y) := by
      apply mul_le_mul_of_nonneg_left hv
      exact mul_nonneg hC hfactor
    _ = (9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi)) *
        (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) / Real.vol x y := by ring

/-- Literal left-variable spatial estimate in Carleson normalization. -/
theorem norm_convolutionCZKernel_zeroModel_left_sub_le
    {μ : ℝ} (hμ : 0 < μ) {x x' y : TwoIndex}
    (hsep : 2 * dist x x' ≤ dist x y) :
    ‖convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x y -
      convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x' y‖ ≤
      (9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi)) *
        (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) / Real.vol x y := by
  by_cases hxy : x = y
  · subst y
    have hxx' : x = x' := by
      apply dist_eq_zero.mp
      have hd : dist x x' = 0 := by
        have hn := dist_nonneg (x := x) (y := x')
        simp only [dist_self] at hsep
        nlinarith
      exact hd
    subst x'
    simp only [sub_self, norm_zero, dist_self, zero_div,
      Real.zero_rpow (by norm_num : ((4 : ℝ)⁻¹) ≠ 0), mul_zero, zero_div]
    exact le_rfl
  have hx'y : x' ≠ y := by
    intro h
    subst x'
    have hd : dist x y = 0 := by
      have hn := dist_nonneg (x := x) (y := y)
      nlinarith
    exact hxy (dist_eq_zero.mp hd)
  have hn : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hn' : x' - y ≠ 0 := sub_ne_zero.mpr hx'y
  have hnr : dist (x - y) 0 = dist x y := by
    rw [dist_eq_norm, sub_zero, ← dist_eq_norm]
  have hdn : dist (x - y) (x' - y) = dist x x' := dist_sub_right x x' y
  have hcoef : 2 * dist (x - y) (x' - y) ≤ dist (x - y) 0 := by
    rw [hdn, hnr]
    exact hsep
  have h := norm_periodicKernel2_zeroModel_sub_nonStraddling hμ hn hcoef
  rw [hdn, hnr] at h
  rw [convolutionCZKernel_of_ne _ hxy, convolutionCZKernel_of_ne _ hx'y]
  have hv := one_div_dist_sq_le_nine_div_realVol (x := x) (y := y) hxy
  have hC : 0 ≤ 32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi :=
    b1A2ZeroModelSpatialBase_nonneg
  have hprod : 0 ≤ (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) *
      (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) :=
    mul_nonneg b1A2ZeroModelSpatialBase_nonneg (by positivity)
  calc
    _ ≤ (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) *
        (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) / (dist x y) ^ 2 := h
    _ = ((32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) *
        (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹)) * (1 / (dist x y) ^ 2) := by ring
    _ ≤ ((32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) *
        (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹)) * (9 / Real.vol x y) :=
      mul_le_mul_of_nonneg_left hv hprod
    _ = (9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi)) *
        (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) / Real.vol x y := by ring

end
end SquareIce.MassiveMultiplier
