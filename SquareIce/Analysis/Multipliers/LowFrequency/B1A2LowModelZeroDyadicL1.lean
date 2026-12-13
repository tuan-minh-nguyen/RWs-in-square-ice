import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowModelZeroPhysicalDyadic
import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowModelZeroThirdCell
import SquareIce.Analysis.Multipliers.B1A2DenominatorL1

/-!
# Annular `L1` residuals for the zero-model dyadic shells

Exact transition-annulus support, support-wide denominator comparison and the
period `L1` numerator for the physical dyadic shell estimate.  No unweighted
supremum or CZ-class assumption is used.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

/-- Closed annulus containing the third-derivative support of shell `j`. -/
def b1A2LowModelZeroDyadicAnnulus (j : ℕ) : Set (ℝ × ℝ) :=
  {p | (4 : ℝ) ^ j * b1A2LowCutoffRho p.1 p.2 ≤ (3 / 16 : ℝ) ∧
    (1 / 16 : ℝ) ≤ (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho p.1 p.2}

lemma isClosed_b1A2LowModelZeroDyadicAnnulus (j : ℕ) :
    IsClosed (b1A2LowModelZeroDyadicAnnulus j) := by
  apply IsClosed.inter
  · exact isClosed_le (continuous_const.mul
      (contDiff_b1A2LowCutoffRho.continuous)) continuous_const
  · exact isClosed_le continuous_const (continuous_const.mul
      (contDiff_b1A2LowCutoffRho.continuous))

lemma measurableSet_b1A2LowModelZeroDyadicAnnulus (j : ℕ) :
    MeasurableSet (b1A2LowModelZeroDyadicAnnulus j) :=
  (isClosed_b1A2LowModelZeroDyadicAnnulus j).measurableSet

/-- All four third derivatives vanish on an open set where `f` is locally zero. -/
lemma third_derivatives_eq_zero_of_locally_zero_on_open {f : ℝ → ℝ → ℂ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ∀ p ∈ U, Function.uncurry f =ᶠ[𝓝 p] 0) {x y : ℝ}
    (hx : (x, y) ∈ U) :
    partialX (partialX (partialX f)) x y = 0 ∧
    partialY (partialY (partialY f)) x y = 0 ∧
    partialY (partialX (partialX f)) x y = 0 ∧
    partialX (partialY (partialY f)) x y = 0 := by
  have hxev (u v : ℝ) (hu : (u, v) ∈ U) :
      Function.uncurry (partialX f) =ᶠ[𝓝 (u, v)] 0 := by
    filter_upwards [hU.mem_nhds hu] with p hp
    exact partialX_zero_congr_phase (hf p hp)
  have hyev (u v : ℝ) (hu : (u, v) ∈ U) :
      Function.uncurry (partialY f) =ᶠ[𝓝 (u, v)] 0 := by
    filter_upwards [hU.mem_nhds hu] with p hp
    exact partialY_zero_congr_phase (hf p hp)
  have hxxev (u v : ℝ) (hu : (u, v) ∈ U) :
      Function.uncurry (partialX (partialX f)) =ᶠ[𝓝 (u, v)] 0 := by
    filter_upwards [hU.mem_nhds hu] with p hp
    exact partialX_zero_congr_phase (hxev p.1 p.2 hp)
  have hyyev (u v : ℝ) (hu : (u, v) ∈ U) :
      Function.uncurry (partialY (partialY f)) =ᶠ[𝓝 (u, v)] 0 := by
    filter_upwards [hU.mem_nhds hu] with p hp
    exact partialY_zero_congr_phase (hyev p.1 p.2 hp)
  exact ⟨partialX_zero_congr_phase (hxxev x y hx),
    partialY_zero_congr_phase (hyyev x y hx),
    partialY_zero_congr_phase (hxxev x y hx),
    partialX_zero_congr_phase (hyyev x y hx)⟩

lemma b1A2LowModelZeroDyadicShell_eq_zero_of_outer {μ : ℝ} (j : ℕ) {x y : ℝ}
    (h : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    b1A2LowModelZeroDyadicShell μ j x y = 0 := by
  have hj : b1A2LowDyadicCutoff j x y = 0 := by
    rw [b1A2LowDyadicCutoff, b1A2LowDyadicCutoffReal_eq_zero h.le]
    simp
  have hnext : (3 / 16 : ℝ) ≤ (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y := by
    have hρ : 0 ≤ b1A2LowCutoffRho x y := by unfold b1A2LowCutoffRho; positivity
    rw [pow_succ]
    nlinarith
  have hj1 : b1A2LowDyadicCutoff (j + 1) x y = 0 := by
    rw [b1A2LowDyadicCutoff, b1A2LowDyadicCutoffReal_eq_zero hnext]
    simp
  simp [b1A2LowModelZeroDyadicShell, hj, hj1]

lemma b1A2LowModelZeroDyadicShell_eq_zero_of_inner {μ : ℝ} (j : ℕ) {x y : ℝ}
    (h : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    b1A2LowModelZeroDyadicShell μ j x y = 0 := by
  have hj1 : b1A2LowDyadicCutoff (j + 1) x y = 1 := by
    rw [b1A2LowDyadicCutoff, b1A2LowDyadicCutoffReal_eq_one h.le]
    simp
  have hj : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (1 / 16 : ℝ) := by
    have hρ : 0 ≤ b1A2LowCutoffRho x y := by unfold b1A2LowCutoffRho; positivity
    have hρ4 : b1A2LowCutoffRho x y ≤ 4 * b1A2LowCutoffRho x y := by linarith
    calc
      (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤
          (4 : ℝ) ^ j * (4 * b1A2LowCutoffRho x y) :=
        mul_le_mul_of_nonneg_left hρ4 (by positivity)
      _ = (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y := by rw [pow_succ]; ring
      _ ≤ (1 / 16 : ℝ) := h.le
  have hj0 : b1A2LowDyadicCutoff j x y = 1 := by
    rw [b1A2LowDyadicCutoff, b1A2LowDyadicCutoffReal_eq_one hj]
    simp
  simp [b1A2LowModelZeroDyadicShell, hj0, hj1]

lemma b1A2LowModelZeroDyadicShell_locally_zero_outer (μ : ℝ) (j : ℕ) {x y : ℝ}
    (h : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    Function.uncurry (b1A2LowModelZeroDyadicShell μ j) =ᶠ[𝓝 (x, y)] 0 := by
  let U : Set (ℝ × ℝ) := {p |
    (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho p.1 p.2}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul
    (contDiff_b1A2LowCutoffRho.continuous))
  filter_upwards [hU.mem_nhds h] with p hp
  exact b1A2LowModelZeroDyadicShell_eq_zero_of_outer (μ := μ) j hp

lemma b1A2LowModelZeroDyadicShell_locally_zero_inner (μ : ℝ) (j : ℕ) {x y : ℝ}
    (h : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    Function.uncurry (b1A2LowModelZeroDyadicShell μ j) =ᶠ[𝓝 (x, y)] 0 := by
  let U : Set (ℝ × ℝ) := {p |
    (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho p.1 p.2 < (1 / 16 : ℝ)}
  have hU : IsOpen U := isOpen_lt (continuous_const.mul
    (contDiff_b1A2LowCutoffRho.continuous)) continuous_const
  filter_upwards [hU.mem_nhds h] with p hp
  exact b1A2LowModelZeroDyadicShell_eq_zero_of_inner (μ := μ) j hp

/-- The whole third-derivative residual tower has closed annular support. -/
theorem b1A2LowModelZeroDyadicShell_third_support (μ : ℝ) (j : ℕ) {x y : ℝ}
    (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    partialX (partialX (partialX (b1A2LowModelZeroDyadicShell μ j))) x y = 0 ∧
    partialY (partialY (partialY (b1A2LowModelZeroDyadicShell μ j))) x y = 0 ∧
    partialY (partialX (partialX (b1A2LowModelZeroDyadicShell μ j))) x y = 0 ∧
    partialX (partialY (partialY (b1A2LowModelZeroDyadicShell μ j))) x y = 0 := by
  by_cases ho : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
  · have hi : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y < (1 / 16 : ℝ) :=
      lt_of_not_ge (fun hi => hx ⟨ho, hi⟩)
    let U : Set (ℝ × ℝ) := {p |
      (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho p.1 p.2 < (1 / 16 : ℝ)}
    have hU : IsOpen U := isOpen_lt (continuous_const.mul
      (contDiff_b1A2LowCutoffRho.continuous)) continuous_const
    exact third_derivatives_eq_zero_of_locally_zero_on_open hU
      (fun p hp => b1A2LowModelZeroDyadicShell_locally_zero_inner μ j hp) hi
  · have ho' : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y := lt_of_not_ge ho
    let U : Set (ℝ × ℝ) := {p |
      (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho p.1 p.2}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul
      (contDiff_b1A2LowCutoffRho.continuous))
    exact third_derivatives_eq_zero_of_locally_zero_on_open hU
      (fun p hp => b1A2LowModelZeroDyadicShell_locally_zero_outer μ j hp) ho'

theorem partialXXX_b1A2LowModelZeroDyadicShell_eq_indicator (μ : ℝ) (j : ℕ) :
    Function.uncurry (partialX (partialX (partialX
      (b1A2LowModelZeroDyadicShell μ j)))) =
      (b1A2LowModelZeroDyadicAnnulus j).indicator
        (Function.uncurry (partialX (partialX (partialX
          (b1A2LowModelZeroDyadicShell μ j))))) := by
  funext p
  by_cases hp : p ∈ b1A2LowModelZeroDyadicAnnulus j
  · simp [Set.indicator_of_mem hp]
  · rw [Set.indicator_of_notMem hp]
    exact (b1A2LowModelZeroDyadicShell_third_support μ j hp).1

theorem partialYYY_b1A2LowModelZeroDyadicShell_eq_indicator (μ : ℝ) (j : ℕ) :
    Function.uncurry (partialY (partialY (partialY
      (b1A2LowModelZeroDyadicShell μ j)))) =
      (b1A2LowModelZeroDyadicAnnulus j).indicator
        (Function.uncurry (partialY (partialY (partialY
          (b1A2LowModelZeroDyadicShell μ j))))) := by
  funext p
  by_cases hp : p ∈ b1A2LowModelZeroDyadicAnnulus j
  · simp [Set.indicator_of_mem hp]
  · rw [Set.indicator_of_notMem hp]
    exact (b1A2LowModelZeroDyadicShell_third_support μ j hp).2.1

/-- Mass-uniform denominator comparison on the whole tight cutoff support. -/
theorem b1A2LocalDenominator_support_lower {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y := by
  have hsxρ : Real.sin (Real.pi * x) ^ 2 ≤ (3 / 16 : ℝ) := by
    unfold b1A2LowCutoffRho at hρ
    nlinarith [sq_nonneg (Real.sin (Real.pi * y))]
  have hsyρ : Real.sin (Real.pi * y) ^ 2 ≤ (3 / 16 : ℝ) := by
    unfold b1A2LowCutoffRho at hρ
    nlinarith [sq_nonneg (Real.sin (Real.pi * x))]
  have hx' := core_abs_sin_two_mul hx hsxρ
  have hy' := core_abs_sin_two_mul hy hsyρ
  have hx2 : 4 * x ^ 2 ≤ Real.sin (2 * Real.pi * x) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |x|) hx' 2
    nlinarith [sq_abs x, sq_abs (Real.sin (2 * Real.pi * x))]
  have hy2 : 4 * y ^ 2 ≤ Real.sin (2 * Real.pi * y) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |y|) hy' 2
    nlinarith [sq_abs y, sq_abs (Real.sin (2 * Real.pi * y))]
  unfold b1A2LocalDenominator b1A2LocalSine
  linarith

/-- Period-rectangle `L1` norm of a two-variable complex symbol. -/
noncomputable def periodicL1Norm (m : ℝ → ℝ → ℂ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖m x y‖

end
end SquareIce.MassiveMultiplier


namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin

/-- The period Fourier coefficient is dominated by the actual `L1` norm, not
by an unweighted supremum. -/
theorem norm_periodicKernel2_le_periodicL1Norm {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (n : TwoIndex) :
    ‖periodicKernel2 m n‖ ≤ periodicL1Norm m := by
  let f : ℝ → ℝ → ℂ := fun x y =>
    periodicPhase (n 0) x * (periodicPhase (n 1) y * m x y)
  have hfcont : Continuous (Function.uncurry f) := by
    apply Continuous.mul
    · exact (continuous_periodicPhase (n 0)).comp continuous_fst
    · apply Continuous.mul
      · exact (continuous_periodicPhase (n 1)).comp continuous_snd
      · exact hm
  have hInt : Integrable (Function.uncurry f)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod
        (volume.restrict (Set.uIoc (0 : ℝ) 1))) := by
    simp only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [Measure.prod_restrict]
    have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    have hInt' := ContinuousOn.integrableOn_compact (μ := volume) hK hfcont.continuousOn
    exact hInt'.mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hInt
  have heq : periodicKernel2 m n = ∫ x in Set.Ioc (0 : ℝ) 1,
      ∫ y in Set.Ioc (0 : ℝ) 1, f x y := by
    rw [periodicKernel2_eq_iterated]
    simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)      ]
    rfl
  rw [heq, MeasureTheory.integral_integral hInt]
  calc
    ‖∫ p, Function.uncurry f p ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) 1))‖ ≤
        ∫ p, ‖Function.uncurry f p‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Ioc (0 : ℝ) 1)) := norm_integral_le_integral_norm _
    _ = periodicL1Norm m := by
      have hnorm : Integrable (Function.uncurry (fun x y => ‖f x y‖))
          ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
            (volume.restrict (Set.Ioc (0 : ℝ) 1))) := hInt.norm
      change (∫ p, ‖f p.1 p.2‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) 1))) = periodicL1Norm m
      rw [← MeasureTheory.integral_integral hnorm]
      unfold periodicL1Norm
      simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)        ]
      apply integral_congr_ae
      filter_upwards with x
      apply integral_congr_ae
      filter_upwards with y
      simp only [f, norm_mul, norm_periodicPhase, one_mul]

/-- Outer third oscillation leaves exactly the period `L1` numerator for the
actual `j`-th shell. -/
theorem norm_periodicKernel2_b1A2LowModelZeroDyadicShell_third_outer_le_l1
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n : TwoIndex) (hn : n 0 ≠ 0) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n‖ ≤
      periodicL1Norm (partialX (partialX (partialX
        (b1A2LowModelZeroDyadicShell μ j)))) /
          (2 * Real.pi * |(n 0 : ℝ)|) ^ 3 := by
  rw [periodicKernel2_b1A2LowModelZeroDyadicShell_third_outer hμ j n hn,
    norm_div, norm_pow, norm_fourier_denominator]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply norm_periodicKernel2_le_periodicL1Norm
  exact (contDiff_partialX (contDiff_partialX (contDiff_partialX
    (smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j).smooth))).continuous

/-- Inner third oscillation leaves exactly the period `L1` numerator for the
actual `j`-th shell. -/
theorem norm_periodicKernel2_b1A2LowModelZeroDyadicShell_third_inner_le_l1
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n : TwoIndex) (hn : n 1 ≠ 0) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n‖ ≤
      periodicL1Norm (partialY (partialY (partialY
        (b1A2LowModelZeroDyadicShell μ j)))) /
          (2 * Real.pi * |(n 1 : ℝ)|) ^ 3 := by
  rw [periodicKernel2_b1A2LowModelZeroDyadicShell_third_inner hμ j n hn,
    norm_div, norm_pow, norm_fourier_denominator]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply norm_periodicKernel2_le_periodicL1Norm
  exact (contDiff_partialY (contDiff_partialY (contDiff_partialY
    (smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j).smooth))).continuous

lemma periodicL1Norm_nonneg (m : ℝ → ℝ → ℂ) : 0 ≤ periodicL1Norm m := by
  unfold periodicL1Norm
  exact intervalIntegral.integral_nonneg (by norm_num) (fun x _ =>
    intervalIntegral.integral_nonneg (by norm_num) (fun y _ => norm_nonneg _))

/-- Dominant outer sector: the denominator may be replaced by any positive
lower spatial scale `R`. -/
theorem norm_periodicKernel2_b1A2LowModelZeroDyadicShell_le_l1_of_outer_scale
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 0 ≠ 0) (hscale : R ≤ |(n 0 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n‖ ≤
      periodicL1Norm (partialX (partialX (partialX
        (b1A2LowModelZeroDyadicShell μ j)))) / (2 * Real.pi * R) ^ 3 := by
  apply (norm_periodicKernel2_b1A2LowModelZeroDyadicShell_third_outer_le_l1
    hμ j n hn).trans
  apply div_le_div_of_nonneg_left (periodicL1Norm_nonneg _)
  · positivity
  · gcongr

/-- Dominant inner sector counterpart. -/
theorem norm_periodicKernel2_b1A2LowModelZeroDyadicShell_le_l1_of_inner_scale
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 1 ≠ 0) (hscale : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n‖ ≤
      periodicL1Norm (partialY (partialY (partialY
        (b1A2LowModelZeroDyadicShell μ j)))) / (2 * Real.pi * R) ^ 3 := by
  apply (norm_periodicKernel2_b1A2LowModelZeroDyadicShell_third_inner_le_l1
    hμ j n hn).trans
  apply div_le_div_of_nonneg_left (periodicL1Norm_nonneg _)
  · positivity
  · gcongr

end
end SquareIce.MassiveMultiplier


namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin

/-- An `L1` norm with an explicit two-variable measurable mask. -/
noncomputable def periodicL1NormOn (S : Set (ℝ × ℝ)) (m : ℝ → ℝ → ℂ) : ℝ := by
  classical
  exact ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    if (x, y) ∈ S then ‖m x y‖ else 0

lemma periodicL1NormOn_nonneg (S : Set (ℝ × ℝ)) (m : ℝ → ℝ → ℂ) :
    0 ≤ periodicL1NormOn S m := by
  unfold periodicL1NormOn
  exact intervalIntegral.integral_nonneg (by norm_num) (fun x _ =>
    intervalIntegral.integral_nonneg (by norm_num) (fun y _ => by
      by_cases (x, y) ∈ S <;> simp_all))

/-- The outer third-residual budget needs integration only on the physical
annulus, with exactly the same normalization as the full-period budget. -/
theorem periodicL1Norm_partialXXX_b1A2LowModelZeroDyadicShell_eq_annulus
    (μ : ℝ) (j : ℕ) :
    periodicL1Norm (partialX (partialX (partialX
      (b1A2LowModelZeroDyadicShell μ j)))) =
      periodicL1NormOn (b1A2LowModelZeroDyadicAnnulus j)
        (partialX (partialX (partialX (b1A2LowModelZeroDyadicShell μ j)))) := by
  unfold periodicL1Norm periodicL1NormOn
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  change ‖partialX (partialX (partialX (b1A2LowModelZeroDyadicShell μ j))) x y‖ = _
  by_cases hp : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · simp [hp]
  · simp only [hp, if_false, (b1A2LowModelZeroDyadicShell_third_support μ j hp).1,
      norm_zero]

/-- Inner counterpart of the exact annular budget. -/
theorem periodicL1Norm_partialYYY_b1A2LowModelZeroDyadicShell_eq_annulus
    (μ : ℝ) (j : ℕ) :
    periodicL1Norm (partialY (partialY (partialY
      (b1A2LowModelZeroDyadicShell μ j)))) =
      periodicL1NormOn (b1A2LowModelZeroDyadicAnnulus j)
        (partialY (partialY (partialY (b1A2LowModelZeroDyadicShell μ j)))) := by
  unfold periodicL1Norm periodicL1NormOn
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  change ‖partialY (partialY (partialY (b1A2LowModelZeroDyadicShell μ j))) x y‖ = _
  by_cases hp : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · simp [hp]
  · simp only [hp, if_false, (b1A2LowModelZeroDyadicShell_third_support μ j hp).2.1,
      norm_zero]

/-- On the centered fundamental cell, the shell annulus is trapped between
two explicit quadratic scales.  In particular its area scale is `4⁻ʲ` and its
singular weight is at most `4^(3j/2)`. -/
theorem quadratic_bounds_of_mem_b1A2LowModelZeroDyadicAnnulus {j : ℕ} {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hxy : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    (1 / (64 * Real.pi ^ 2 * (4 : ℝ) ^ j) ≤ x ^ 2 + y ^ 2) ∧
      (x ^ 2 + y ^ 2 ≤ 3 / (64 * (4 : ℝ) ^ j)) := by
  rcases hxy with ⟨ho, hi⟩
  have hxs := centered_sin_two_abs_x_le hx
  have hys := centered_sin_two_abs_x_le hy
  have hx2 : 4 * x ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |x|) hxs 2
    nlinarith [sq_abs x, sq_abs (Real.sin (Real.pi * x))]
  have hy2 : 4 * y ^ 2 ≤ Real.sin (Real.pi * y) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |y|) hys 2
    nlinarith [sq_abs y, sq_abs (Real.sin (Real.pi * y))]
  have hxu : Real.sin (Real.pi * x) ^ 2 ≤ Real.pi ^ 2 * x ^ 2 := by
    calc
      _ ≤ (Real.pi * x) ^ 2 := Real.sin_sq_le_sq
      _ = Real.pi ^ 2 * x ^ 2 := by ring
  have hyu : Real.sin (Real.pi * y) ^ 2 ≤ Real.pi ^ 2 * y ^ 2 := by
    calc
      _ ≤ (Real.pi * y) ^ 2 := Real.sin_sq_le_sq
      _ = Real.pi ^ 2 * y ^ 2 := by ring
  have hρlo : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LowCutoffRho x y := by
    unfold b1A2LowCutoffRho
    linarith
  have hρhi : b1A2LowCutoffRho x y ≤ Real.pi ^ 2 * (x ^ 2 + y ^ 2) := by
    unfold b1A2LowCutoffRho
    nlinarith
  have hL : 0 < (4 : ℝ) ^ j := by positivity
  have hp2 : 0 < Real.pi ^ 2 := by positivity
  have hup : 64 * (4 : ℝ) ^ j * (x ^ 2 + y ^ 2) ≤ 3 := by
    calc
      64 * (4 : ℝ) ^ j * (x ^ 2 + y ^ 2) =
          16 * ((4 : ℝ) ^ j * (4 * (x ^ 2 + y ^ 2))) := by ring
      _ ≤ 16 * ((4 : ℝ) ^ j * b1A2LowCutoffRho x y) := by gcongr
      _ ≤ 16 * (3 / 16 : ℝ) := by gcongr
      _ = 3 := by norm_num
  have hdown : 1 ≤ 64 * Real.pi ^ 2 * (4 : ℝ) ^ j * (x ^ 2 + y ^ 2) := by
    have hh : (1 / 16 : ℝ) ≤
        (4 : ℝ) ^ (j + 1) * (Real.pi ^ 2 * (x ^ 2 + y ^ 2)) :=
      hi.trans (mul_le_mul_of_nonneg_left hρhi (by positivity))
    rw [pow_succ] at hh
    nlinarith
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 64 * Real.pi ^ 2 * (4 : ℝ) ^ j)).2
    nlinarith
  · apply (le_div_iff₀ (by positivity : 0 < 64 * (4 : ℝ) ^ j)).2
    nlinarith

end
end SquareIce.MassiveMultiplier


namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin

/-- Final outer residual budget: third oscillation and the exact physical
annular mask, with an arbitrary dominant positive spatial scale. -/
theorem norm_periodicKernel2_b1A2LowModelZeroDyadicShell_le_annulus_l1_outer
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 0 ≠ 0) (hscale : R ≤ |(n 0 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n‖ ≤
      periodicL1NormOn (b1A2LowModelZeroDyadicAnnulus j)
        (partialX (partialX (partialX (b1A2LowModelZeroDyadicShell μ j)))) /
          (2 * Real.pi * R) ^ 3 := by
  rw [← periodicL1Norm_partialXXX_b1A2LowModelZeroDyadicShell_eq_annulus]
  exact norm_periodicKernel2_b1A2LowModelZeroDyadicShell_le_l1_of_outer_scale
    hμ hR j n hn hscale

/-- Final inner residual budget, identical up to the coordinate direction. -/
theorem norm_periodicKernel2_b1A2LowModelZeroDyadicShell_le_annulus_l1_inner
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 1 ≠ 0) (hscale : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n‖ ≤
      periodicL1NormOn (b1A2LowModelZeroDyadicAnnulus j)
        (partialY (partialY (partialY (b1A2LowModelZeroDyadicShell μ j)))) /
          (2 * Real.pi * R) ^ 3 := by
  rw [← periodicL1Norm_partialYYY_b1A2LowModelZeroDyadicShell_eq_annulus]
  exact norm_periodicKernel2_b1A2LowModelZeroDyadicShell_le_l1_of_inner_scale
    hμ hR j n hn hscale

end
end SquareIce.MassiveMultiplier
