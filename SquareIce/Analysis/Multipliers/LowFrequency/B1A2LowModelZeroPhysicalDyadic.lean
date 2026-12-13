import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowModelZeroThirdAngular

/-!
# Physical dyadic decomposition of the zero low-model kernel

The periodic radial cutoff is refined by multiplying its argument by `4^j`.
This keeps one period and one singular well; dilating the sine coordinates
would instead create spurious repeated wells. We prove smoothness,
periodicity, support thresholds, the exact shell/core telescoping law, its
Fourier-kernel form, and third-integration-by-parts residuals for every piece.

The final real-analysis lemma is the two-geometric-series calculation used by
the physical route: larger shells use third-order oscillation, while the
central core uses its area. At spatial scale `R`, with `R ≤ 2^N ≤ 2R`, the
bound is `3*C/R^2`, with no logarithmic factor. Piecewise symbol budgets are
not assumed or asserted here.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- High radial cutoff at frequency scale `2⁻ʲ`. -/
def b1A2LowDyadicHighCutoffReal (j : ℕ) (x y : ℝ) : ℝ :=
  Real.smoothTransition (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))

/-- Low radial cutoff at frequency scale `2⁻ʲ`. -/
def b1A2LowDyadicCutoffReal (j : ℕ) (x y : ℝ) : ℝ :=
  1 - b1A2LowDyadicHighCutoffReal j x y

/-- Complex-valued dyadic low cutoff. -/
def b1A2LowDyadicCutoff (j : ℕ) (x y : ℝ) : ℂ :=
  (b1A2LowDyadicCutoffReal j x y : ℂ)

lemma contDiff_b1A2LowDyadicHighCutoffReal (j : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LowDyadicHighCutoffReal j)) := by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_b1A2LowCutoffRho).sub contDiff_const)

lemma contDiff_b1A2LowDyadicCutoffReal (j : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LowDyadicCutoffReal j)) :=
  contDiff_const.sub (contDiff_b1A2LowDyadicHighCutoffReal j)

lemma contDiff_b1A2LowDyadicCutoff (j : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LowDyadicCutoff j)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_b1A2LowDyadicCutoffReal j)

lemma periodic_x_b1A2LowDyadicHighCutoffReal (j : ℕ) (y : ℝ) :
    Function.Periodic (fun x => b1A2LowDyadicHighCutoffReal j x y) 1 := by
  intro x
  change Real.smoothTransition _ = Real.smoothTransition _
  rw [show b1A2LowCutoffRho (x + 1) y = b1A2LowCutoffRho x y from
    periodic_x_b1A2LowCutoffRho y x]

lemma periodic_y_b1A2LowDyadicHighCutoffReal (j : ℕ) (x : ℝ) :
    Function.Periodic (b1A2LowDyadicHighCutoffReal j x) 1 := by
  intro y
  change Real.smoothTransition _ = Real.smoothTransition _
  rw [show b1A2LowCutoffRho x (y + 1) = b1A2LowCutoffRho x y from
    periodic_y_b1A2LowCutoffRho x y]

lemma periodic_x_b1A2LowDyadicCutoffReal (j : ℕ) (y : ℝ) :
    Function.Periodic (fun x => b1A2LowDyadicCutoffReal j x y) 1 := by
  intro x
  change 1 - b1A2LowDyadicHighCutoffReal j (x + 1) y =
    1 - b1A2LowDyadicHighCutoffReal j x y
  rw [show b1A2LowDyadicHighCutoffReal j (x + 1) y =
    b1A2LowDyadicHighCutoffReal j x y from
      periodic_x_b1A2LowDyadicHighCutoffReal j y x]

lemma periodic_y_b1A2LowDyadicCutoffReal (j : ℕ) (x : ℝ) :
    Function.Periodic (b1A2LowDyadicCutoffReal j x) 1 := by
  intro y
  change 1 - b1A2LowDyadicHighCutoffReal j x (y + 1) =
    1 - b1A2LowDyadicHighCutoffReal j x y
  rw [show b1A2LowDyadicHighCutoffReal j x (y + 1) =
    b1A2LowDyadicHighCutoffReal j x y from
      periodic_y_b1A2LowDyadicHighCutoffReal j x y]

lemma periodic_x_b1A2LowDyadicCutoff (j : ℕ) (y : ℝ) :
    Function.Periodic (fun x => b1A2LowDyadicCutoff j x y) 1 := by
  intro x
  exact congrArg (fun r : ℝ => (r : ℂ)) (periodic_x_b1A2LowDyadicCutoffReal j y x)

lemma periodic_y_b1A2LowDyadicCutoff (j : ℕ) (x : ℝ) :
    Function.Periodic (b1A2LowDyadicCutoff j x) 1 := by
  intro y
  exact congrArg (fun r : ℝ => (r : ℂ)) (periodic_y_b1A2LowDyadicCutoffReal j x y)

/-- The zero-index dyadic cutoff is literally the original low cutoff. -/
lemma b1A2LowDyadicCutoffReal_zero (x y : ℝ) :
    b1A2LowDyadicCutoffReal 0 x y = b1A2LowCutoffReal x y := by
  unfold b1A2LowDyadicCutoffReal b1A2LowDyadicHighCutoffReal
  unfold b1A2LowCutoffReal b1A2LowHighCutoffReal
  norm_num

lemma b1A2LowDyadicCutoff_zero (x y : ℝ) :
    b1A2LowDyadicCutoff 0 x y = b1A2LowCutoff x y := by
  rw [b1A2LowDyadicCutoff, b1A2LowCutoff, b1A2LowDyadicCutoffReal_zero]

/-- Exact inner core of the dyadic cutoff. -/
lemma b1A2LowDyadicCutoffReal_eq_one {j : ℕ} {x y : ℝ}
    (h : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (1 / 16 : ℝ)) :
    b1A2LowDyadicCutoffReal j x y = 1 := by
  have hz : b1A2LowDyadicHighCutoffReal j x y = 0 :=
    Real.smoothTransition.zero_of_nonpos (by
      change 8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ) ≤ 0
      linarith)
  rw [b1A2LowDyadicCutoffReal, hz, sub_zero]

/-- Exact exterior support threshold of the dyadic cutoff. -/
lemma b1A2LowDyadicCutoffReal_eq_zero {j : ℕ} {x y : ℝ}
    (h : (3 / 16 : ℝ) ≤ (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    b1A2LowDyadicCutoffReal j x y = 0 := by
  have ho : b1A2LowDyadicHighCutoffReal j x y = 1 :=
    Real.smoothTransition.one_of_one_le (by
      change 1 ≤ 8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)
      linarith)
  rw [b1A2LowDyadicCutoffReal, ho, sub_self]

lemma four_pow_mul_rho_lt_of_b1A2LowDyadicCutoffReal_ne_zero {j : ℕ} {x y : ℝ}
    (h : b1A2LowDyadicCutoffReal j x y ≠ 0) :
    (4 : ℝ) ^ j * b1A2LowCutoffRho x y < (3 / 16 : ℝ) := by
  by_contra hn
  exact h (b1A2LowDyadicCutoffReal_eq_zero (le_of_not_gt hn))

/-- The shell between successive dyadic cores, based on the uncut local Riesz
symbol so that the zero-index shell telescope ends at the literal zero model. -/
def b1A2LowModelZeroDyadicShell (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRiesz μ x y) *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)

/-- The central core left after all larger shells have been removed. -/
def b1A2LowModelZeroDyadicCore (μ : ℝ) (N : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRiesz μ x y) * b1A2LowDyadicCutoff N x y

lemma smoothPeriodicLow_b1A2LowDyadicCutoff (j : ℕ) :
    SmoothPeriodicLow (b1A2LowDyadicCutoff j) :=
  ⟨contDiff_b1A2LowDyadicCutoff j, periodic_x_b1A2LowDyadicCutoff j,
    periodic_y_b1A2LowDyadicCutoff j⟩

lemma smoothPeriodicLow_two_b1A2LocalRiesz {μ : ℝ} (hμ : 0 < μ) :
    SmoothPeriodicLow (fun x y => 2 * b1A2LocalRiesz μ x y) := by
  refine ⟨contDiff_const.mul (contDiff_b1A2LocalRiesz hμ), ?_, ?_⟩
  · intro y
    exact periodicLow_mul (periodicLow_const 2) (periodic_x_b1A2LocalRiesz μ y)
  · intro x
    exact periodicLow_mul (periodicLow_const 2) (periodic_y_b1A2LocalRiesz μ x)

lemma smoothPeriodicLow_b1A2LowModelZeroDyadicShell {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    SmoothPeriodicLow (b1A2LowModelZeroDyadicShell μ j) := by
  have h0 := smoothPeriodicLow_b1A2LowDyadicCutoff j
  have h1 := smoothPeriodicLow_b1A2LowDyadicCutoff (j + 1)
  have hR := smoothPeriodicLow_two_b1A2LocalRiesz hμ
  refine ⟨hR.smooth.mul (h0.smooth.sub h1.smooth), ?_, ?_⟩
  · intro y
    exact periodicLow_mul (hR.periodic_x y)
      (periodicLow_sub (h0.periodic_x y) (h1.periodic_x y))
  · intro x
    exact periodicLow_mul (hR.periodic_y x)
      (periodicLow_sub (h0.periodic_y x) (h1.periodic_y x))

lemma smoothPeriodicLow_b1A2LowModelZeroDyadicCore {μ : ℝ} (hμ : 0 < μ) (N : ℕ) :
    SmoothPeriodicLow (b1A2LowModelZeroDyadicCore μ N) := by
  have h0 := smoothPeriodicLow_b1A2LowDyadicCutoff N
  have hR := smoothPeriodicLow_two_b1A2LocalRiesz hμ
  refine ⟨hR.smooth.mul h0.smooth, ?_, ?_⟩
  · intro y
    exact periodicLow_mul (hR.periodic_x y) (h0.periodic_x y)
  · intro x
    exact periodicLow_mul (hR.periodic_y x) (h0.periodic_y x)

/-- Pointwise telescoping: shells below `N` plus the central `N`-core are
exactly the original literal zero low model. -/
theorem b1A2LowModelZero_dyadic_telescope {μ : ℝ} (_hμ : 0 < μ) (N : ℕ) (x y : ℝ) :
    (∑ j ∈ Finset.range N, b1A2LowModelZeroDyadicShell μ j x y) +
        b1A2LowModelZeroDyadicCore μ N x y = b1A2LowModelZero μ x y := by
  simp_rw [b1A2LowModelZeroDyadicShell, mul_sub]
  rw [Finset.sum_range_sub']
  unfold b1A2LowModelZeroDyadicCore
  rw [b1A2LowDyadicCutoff_zero]
  unfold b1A2LowModelZero
  ring

/-- Three outer derivatives transfer through the period kernel for any smooth
periodic low symbol; this packages the existing literal IBP data. -/
theorem periodicKernel2_third_outer_of_smoothPeriodicLow {m : ℝ → ℝ → ℂ}
    (h : SmoothPeriodicLow m) (n : TwoIndex) (hn : n 0 ≠ 0) :
    periodicKernel2 m n =
      periodicKernel2 (partialX (partialX (partialX m))) n /
        (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3 := by
  have hdata := periodicMixedThird_of_contDiff h.smooth h.periodic_x h.periodic_y
  exact periodicKernel2_eq_third_outer hdata.continuous_m hdata.continuous_mx3
    hdata.periodic_x_m hdata.periodic_x_mx1 hdata.periodic_x_mx2
    hdata.deriv_x_m hdata.deriv_x_mx1 hdata.deriv_x_mx2
    hdata.continuous_x_mx2 hdata.continuous_x_mx3 n hn

/-- Inner counterpart of `periodicKernel2_third_outer_of_smoothPeriodicLow`. -/
theorem periodicKernel2_third_inner_of_smoothPeriodicLow {m : ℝ → ℝ → ℂ}
    (h : SmoothPeriodicLow m) (n : TwoIndex) (hn : n 1 ≠ 0) :
    periodicKernel2 m n =
      periodicKernel2 (partialY (partialY (partialY m))) n /
        (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 3 := by
  have hdata := periodicMixedThird_of_contDiff h.smooth h.periodic_x h.periodic_y
  exact periodicKernel2_eq_third_inner hdata.periodic_y_m hdata.periodic_y_my1
    hdata.periodic_y_my2 hdata.deriv_y_m hdata.deriv_y_my1 hdata.deriv_y_my2
    hdata.continuous_y_my2 hdata.continuous_y_my3 n hn

/-- Exact outer third-order residual for every actual dyadic shell. -/
theorem periodicKernel2_b1A2LowModelZeroDyadicShell_third_outer {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) (n : TwoIndex) (hn : n 0 ≠ 0) :
    periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n =
      periodicKernel2 (partialX (partialX (partialX
        (b1A2LowModelZeroDyadicShell μ j)))) n /
          (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3 :=
  periodicKernel2_third_outer_of_smoothPeriodicLow
    (smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j) n hn

/-- Exact inner third-order residual for every actual dyadic shell. -/
theorem periodicKernel2_b1A2LowModelZeroDyadicShell_third_inner {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) (n : TwoIndex) (hn : n 1 ≠ 0) :
    periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n =
      periodicKernel2 (partialY (partialY (partialY
        (b1A2LowModelZeroDyadicShell μ j)))) n /
          (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 3 :=
  periodicKernel2_third_inner_of_smoothPeriodicLow
    (smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j) n hn

/-- Exact outer third-order residual for the actual central core. -/
theorem periodicKernel2_b1A2LowModelZeroDyadicCore_third_outer {μ : ℝ}
    (hμ : 0 < μ) (N : ℕ) (n : TwoIndex) (hn : n 0 ≠ 0) :
    periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n =
      periodicKernel2 (partialX (partialX (partialX
        (b1A2LowModelZeroDyadicCore μ N)))) n /
          (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3 :=
  periodicKernel2_third_outer_of_smoothPeriodicLow
    (smoothPeriodicLow_b1A2LowModelZeroDyadicCore hμ N) n hn

/-- Exact inner third-order residual for the actual central core. -/
theorem periodicKernel2_b1A2LowModelZeroDyadicCore_third_inner {μ : ℝ}
    (hμ : 0 < μ) (N : ℕ) (n : TwoIndex) (hn : n 1 ≠ 0) :
    periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n =
      periodicKernel2 (partialY (partialY (partialY
        (b1A2LowModelZeroDyadicCore μ N)))) n /
          (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 3 :=
  periodicKernel2_third_inner_of_smoothPeriodicLow
    (smoothPeriodicLow_b1A2LowModelZeroDyadicCore hμ N) n hn

/-- Finite additivity of the actual period-kernel map. -/
lemma periodicKernel2_sum_of_continuous {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (Function.uncurry (f i)))
    (n : TwoIndex) :
    periodicKernel2 (fun x y => ∑ i ∈ s, f i x y) n =
      ∑ i ∈ s, periodicKernel2 (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [periodicKernel2_eq_iterated]
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [periodicKernel2_add_low]
      · rw [ih]
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      · exact hf a (Finset.mem_insert_self a s)
      · exact continuous_finsetSum _ (fun i hi =>
          hf i (Finset.mem_insert_of_mem hi))

/-- The exact physical lattice-kernel shell/core decomposition. -/
theorem periodicKernel2_b1A2LowModelZero_dyadic_telescope {μ : ℝ} (hμ : 0 < μ)
    (N : ℕ) (n : TwoIndex) :
    periodicKernel2 (b1A2LowModelZero μ) n =
      (∑ j ∈ Finset.range N, periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n) +
        periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n := by
  calc
    periodicKernel2 (b1A2LowModelZero μ) n =
        periodicKernel2 (fun x y =>
          (∑ j ∈ Finset.range N, b1A2LowModelZeroDyadicShell μ j x y) +
            b1A2LowModelZeroDyadicCore μ N x y) n := by
      congr 1
      funext x y
      exact (b1A2LowModelZero_dyadic_telescope hμ N x y).symm
    _ = periodicKernel2 (fun x y =>
          ∑ j ∈ Finset.range N, b1A2LowModelZeroDyadicShell μ j x y) n +
        periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n := by
      apply periodicKernel2_add_low
      · exact continuous_finsetSum _ (fun j hj =>
          (smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j).smooth.continuous)
      · exact (smoothPeriodicLow_b1A2LowModelZeroDyadicCore hμ N).smooth.continuous
    _ = _ := by
      rw [periodicKernel2_sum_of_continuous]
      intro j hj
      exact (smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j).smooth.continuous

/-- A dyadic integer with the normalization used in the no-log estimate. -/
lemma exists_nat_two_pow_spatial_scale {R : ℝ} (hR : (1 / 2 : ℝ) ≤ R) :
    ∃ N : ℕ, R ≤ (2 : ℝ) ^ N ∧ (2 : ℝ) ^ N ≤ 2 * R := by
  obtain ⟨N, hlo, hhi⟩ := exists_nat_pow_near (x := 2 * R) (by linarith)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨N, ?_, hlo⟩
  rw [pow_succ] at hhi
  nlinarith

/-- Geometric sum controlling all shells below the central index. -/
lemma sum_two_pow_range_sub_one (N : ℕ) :
    (∑ j ∈ Finset.range N, (2 : ℝ) ^ j) = (2 : ℝ) ^ N - 1 := by
  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  norm_num only [sub_self, add_zero, ne_eq, OfNat.ofNat_ne_one,
    not_false_eq_true, sub_sub_cancel, div_one]

/-- **No-log physical dyadic summation.** The first `N` pieces are controlled
by third-order oscillation and the central piece by its area. At
`R ≤ 2^N ≤ 2R`, the increasing and decreasing geometric sums give `3*C/R²`.
This is a calculation about explicit piecewise bounds, not a claim that those
bounds have already been proved for the zero model. -/
theorem norm_dyadic_shells_add_core_le_three {a : ℕ → ℂ} {z : ℂ} {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) {N : ℕ}
    (hRN : R ≤ (2 : ℝ) ^ N) (hNR : (2 : ℝ) ^ N ≤ 2 * R)
    (hshell : ∀ j < N, ‖a j‖ ≤ C * (2 : ℝ) ^ j / R ^ 3)
    (hcore : ‖z‖ ≤ C / ((2 : ℝ) ^ N) ^ 2) :
    ‖(∑ j ∈ Finset.range N, a j) + z‖ ≤ 3 * C / R ^ 2 := by
  let q : ℝ := (2 : ℝ) ^ N
  have hq : 0 < q := by dsimp [q]; positivity
  have hR3 : 0 < R ^ 3 := pow_pos hR 3
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  have hsum : (∑ j ∈ Finset.range N, ‖a j‖) ≤ (C / R ^ 3) * (q - 1) := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, C * (2 : ℝ) ^ j / R ^ 3 := by
        apply Finset.sum_le_sum
        intro j hj
        exact hshell j (Finset.mem_range.mp hj)
      _ = (C / R ^ 3) * (q - 1) := by
        simp_rw [show ∀ j : ℕ, C * (2 : ℝ) ^ j / R ^ 3 =
          (C / R ^ 3) * (2 : ℝ) ^ j by intro j; ring]
        rw [← Finset.mul_sum, sum_two_pow_range_sub_one]
  have hqminus : q - 1 ≤ 2 * R := by dsimp [q]; linarith
  have hsum' : (∑ j ∈ Finset.range N, ‖a j‖) ≤ 2 * C / R ^ 2 := by
    calc
      _ ≤ (C / R ^ 3) * (q - 1) := hsum
      _ ≤ (C / R ^ 3) * (2 * R) :=
        mul_le_mul_of_nonneg_left hqminus (div_nonneg hC hR3.le)
      _ = 2 * C / R ^ 2 := by field_simp
  have hq2 : R ^ 2 ≤ q ^ 2 := by
    dsimp [q]
    exact pow_le_pow_left₀ hR.le hRN 2
  have hcore' : ‖z‖ ≤ C / R ^ 2 := by
    apply hcore.trans
    exact div_le_div_of_nonneg_left hC hR2 (by simpa [q] using hq2)
  calc
    ‖(∑ j ∈ Finset.range N, a j) + z‖ ≤
        (∑ j ∈ Finset.range N, ‖a j‖) + ‖z‖ := by
      exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    _ ≤ 2 * C / R ^ 2 + C / R ^ 2 := add_le_add hsum' hcore'
    _ = 3 * C / R ^ 2 := by ring

end
end SquareIce.MassiveMultiplier
