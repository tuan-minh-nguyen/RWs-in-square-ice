import SquareIce.Analysis.B1A2LowModelZeroSpatialFourthRecombination
import SquareIce.Analysis.ZeroModelSpatialAssembly

/-!
# Fourth recombination inside the literal zero-model shell/core API

The fourth-oscillation estimate applies only to the uncut XXX summand.  This
file inserts that summand into the *full* zero-model shell, retaining every
cutoff correction and the literal central core.  The resulting estimates are
valid at every finite dyadic stage, with no summation over the other physical
YYY/YXX/XYY channels and no claim that the cutoff corrections enjoy a fourth
oscillation estimate.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- The exact constant in the fourth-recombined uncut XXX estimate. -/
noncomputable def b1A2ZeroModelUncutFourthConstant : ℝ :=
  106496 * Real.pi ^ 3 +
    159744 * Real.sqrt 3 * Real.pi ^ 4 * b1A2SmoothTransitionDerivBound +
    1966080 * Real.pi ^ 5

lemma b1A2ZeroModelUncutFourthConstant_nonneg :
    0 ≤ b1A2ZeroModelUncutFourthConstant := by
  unfold b1A2ZeroModelUncutFourthConstant
  have hB := b1A2SmoothTransitionDerivBound_nonneg
  positivity

/-- The three literal XXX cutoff-correction constants, excluding the uncut
Riesz summand. -/
noncomputable def b1A2ZeroModelOuterCutoffThirdConstant : ℝ :=
  1440 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * b1A2SmoothTransitionDerivBound +
    30 * (48 * b1A2SmoothTransitionSecondDerivBound +
      16 * b1A2SmoothTransitionDerivBound) * (2 * Real.pi) ^ 2 +
    (9 / 4 : ℝ) * (192 * b1A2SmoothTransitionThirdDerivBound +
      192 * b1A2SmoothTransitionSecondDerivBound +
      16 * b1A2SmoothTransitionDerivBound) * Real.sqrt 3

lemma b1A2ZeroModelOuterCutoffThirdConstant_nonneg :
    0 ≤ b1A2ZeroModelOuterCutoffThirdConstant := by
  unfold b1A2ZeroModelOuterCutoffThirdConstant
  have h1 := b1A2SmoothTransitionDerivBound_nonneg
  have h2 := b1A2SmoothTransitionSecondDerivBound_nonneg
  have h3 := b1A2SmoothTransitionThirdDerivBound_nonneg
  positivity

/-- The accepted full third constant is exactly the uncut third constant plus
the three cutoff-correction constants used below. -/
lemma b1A2ZeroModelOuterThirdConstant_eq_uncutThird_add_cutoffThird :
    b1A2ZeroModelOuterThirdConstant =
      3328 * (2 * Real.pi) ^ 3 + b1A2ZeroModelOuterCutoffThirdConstant := by
  unfold b1A2ZeroModelOuterThirdConstant b1A2ZeroModelOuterCutoffThirdConstant
  ring

/-- Fourier coefficients split the complete cutoff correction into its three
literal product-rule summands. -/
theorem periodicKernel2_b1A2CutoffCorrectionXXXDyadicResidual_eq_three
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n : TwoIndex) :
    periodicKernel2 (b1A2CutoffCorrectionXXXDyadicResidual μ j) n =
      periodicKernel2 (b1A2FirstCutoffCorrectionXXXDyadicResidual μ j) n +
      periodicKernel2 (b1A2SecondCutoffCorrectionXXXDyadicResidual μ j) n +
      periodicKernel2 (b1A2ThirdCutoffCorrectionXXXDyadicResidual μ j) n := by
  have h1 := (contDiff_b1A2FirstCutoffCorrectionXXXDyadicResidual hμ j).continuous
  have h2 := (contDiff_b1A2SecondCutoffCorrectionXXXDyadicResidual hμ j).continuous
  have h3 := (contDiff_b1A2ThirdCutoffCorrectionXXXDyadicResidual hμ j).continuous
  have h12 : Continuous (Function.uncurry (fun x y =>
      b1A2FirstCutoffCorrectionXXXDyadicResidual μ j x y +
      b1A2SecondCutoffCorrectionXXXDyadicResidual μ j x y)) := h1.add h2
  have heq : b1A2CutoffCorrectionXXXDyadicResidual μ j = fun x y =>
      b1A2FirstCutoffCorrectionXXXDyadicResidual μ j x y +
      b1A2SecondCutoffCorrectionXXXDyadicResidual μ j x y +
      b1A2ThirdCutoffCorrectionXXXDyadicResidual μ j x y := by
    funext x y
    exact b1A2CutoffCorrectionXXXDyadicResidual_eq_first_second_third μ j x y
  rw [heq, SecondFamilyUniformHeatKernel.periodicKernel2_add_of_continuous h12 h3,
    SecondFamilyUniformHeatKernel.periodicKernel2_add_of_continuous h1 h2]

/-- The normalized complete XXX cutoff correction has its proved third-shell
bound.  No fourth-oscillation hypothesis is assigned to this term. -/
theorem norm_periodicKernel2_b1A2CutoffCorrectionXXXDyadicResidual_div_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 0 ≠ 0) (hscale : R ≤ |(n 0 : ℝ)|) :
    ‖periodicKernel2 (b1A2CutoffCorrectionXXXDyadicResidual μ j) n /
        (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3‖ ≤
      b1A2ZeroModelOuterCutoffThirdConstant * (2 : ℝ) ^ j / R ^ 3 := by
  rw [periodicKernel2_b1A2CutoffCorrectionXXXDyadicResidual_eq_three hμ j]
  rw [add_div, add_div]
  have h1 := norm_periodicKernel2_b1A2FirstCutoffCorrectionXXXDyadicResidual_div_le
    hμ hR j n hn hscale
  have h2 := norm_periodicKernel2_b1A2SecondCutoffCorrectionXXXDyadicResidual_div_le
    hμ hR j n hn hscale
  have h3 := norm_periodicKernel2_b1A2ThirdCutoffCorrectionXXXDyadicResidual_div_le
    hμ hR j n hn hscale
  calc
    _ ≤ ‖periodicKernel2 (b1A2FirstCutoffCorrectionXXXDyadicResidual μ j) n /
          (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3‖ +
        ‖periodicKernel2 (b1A2SecondCutoffCorrectionXXXDyadicResidual μ j) n /
          (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3‖ +
        ‖periodicKernel2 (b1A2ThirdCutoffCorrectionXXXDyadicResidual μ j) n /
          (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3‖ := by
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 1440 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * b1A2SmoothTransitionDerivBound *
          (2 : ℝ) ^ j / R ^ 3 +
        30 * (48 * b1A2SmoothTransitionSecondDerivBound +
          16 * b1A2SmoothTransitionDerivBound) * (2 * Real.pi) ^ 2 *
          (2 : ℝ) ^ j / R ^ 3 +
        (9 / 4 : ℝ) * (192 * b1A2SmoothTransitionThirdDerivBound +
          192 * b1A2SmoothTransitionSecondDerivBound +
          16 * b1A2SmoothTransitionDerivBound) * Real.sqrt 3 *
          (2 : ℝ) ^ j / R ^ 3 := add_le_add (add_le_add h1 h2) h3
    _ = _ := by
      dsimp only [b1A2ZeroModelOuterCutoffThirdConstant]
      ring

/-- Exact insertion of the uncut fourth contribution into the full literal
zero-model shell.  The two correction quotients have different denominators;
they are not replaced by a common denominator. -/
theorem periodicKernel2_b1A2LowModelZeroDyadicShell_sub_eq_uncut_add_correction
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n n' : TwoIndex)
    (hn : n 0 ≠ 0) (hn' : n' 0 ≠ 0) :
    periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n -
        periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n' =
      (b1A2UncutRieszXXXDyadicContribution μ j n -
        b1A2UncutRieszXXXDyadicContribution μ j n') +
      (periodicKernel2 (b1A2CutoffCorrectionXXXDyadicResidual μ j) n /
        (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3 -
       periodicKernel2 (b1A2CutoffCorrectionXXXDyadicResidual μ j) n' /
        (2 * (Real.pi : ℂ) * Complex.I * (n' 0 : ℂ)) ^ 3) := by
  rw [periodicKernel2_b1A2LowModelZeroDyadicShell_eq_contribution_add_correction
      hμ j n hn,
    periodicKernel2_b1A2LowModelZeroDyadicShell_eq_contribution_add_correction
      hμ j n' hn']
  ring

/-- Full XXX shell difference using the genuine fourth recombination on the
uncut part and the proved third bound on every cutoff-correction part. -/
theorem norm_periodicKernel2_zeroModelShell_sub_outer_fourth_recombined_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n n' : TwoIndex)
    (hn : n 0 ≠ 0) (hn' : n' 0 ≠ 0)
    (hscale : R ≤ |(n 0 : ℝ)|) (hscale' : R ≤ |(n' 0 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n -
        periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n'‖ ≤
      b1A2ZeroModelUncutFourthConstant * (2 : ℝ) ^ j * dist n n' / R ^ 4 +
        (2 * b1A2ZeroModelOuterCutoffThirdConstant) * (2 : ℝ) ^ j / R ^ 3 := by
  rw [periodicKernel2_b1A2LowModelZeroDyadicShell_sub_eq_uncut_add_correction
    hμ j n n' hn hn']
  have hU := norm_b1A2UncutRieszXXXDyadicContribution_sub_le_fourth_recombined
    hμ hR j n n' hn hn' hscale hscale'
  change ‖b1A2UncutRieszXXXDyadicContribution μ j n -
    b1A2UncutRieszXXXDyadicContribution μ j n'‖ ≤
      b1A2ZeroModelUncutFourthConstant * (2 : ℝ) ^ j * dist n n' / R ^ 4 at hU
  have hC := norm_periodicKernel2_b1A2CutoffCorrectionXXXDyadicResidual_div_le
    hμ hR j n hn hscale
  have hC' := norm_periodicKernel2_b1A2CutoffCorrectionXXXDyadicResidual_div_le
    hμ hR j n' hn' hscale'
  calc
    _ ≤ ‖b1A2UncutRieszXXXDyadicContribution μ j n -
          b1A2UncutRieszXXXDyadicContribution μ j n'‖ +
        (‖periodicKernel2 (b1A2CutoffCorrectionXXXDyadicResidual μ j) n /
          (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3‖ +
         ‖periodicKernel2 (b1A2CutoffCorrectionXXXDyadicResidual μ j) n' /
          (2 * (Real.pi : ℂ) * Complex.I * (n' 0 : ℂ)) ^ 3‖) := by
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ b1A2ZeroModelUncutFourthConstant * (2 : ℝ) ^ j * dist n n' / R ^ 4 +
        (b1A2ZeroModelOuterCutoffThirdConstant * (2 : ℝ) ^ j / R ^ 3 +
         b1A2ZeroModelOuterCutoffThirdConstant * (2 : ℝ) ^ j / R ^ 3) :=
      add_le_add hU (add_le_add hC hC')
    _ = _ := by ring

/-- Finite full-shell block with the actual fourth-recombined scale and the
unmodified cutoff-correction scale.  There is no extra logarithmic factor. -/
theorem norm_zeroModelShellBlock_sub_outer_fourth_recombined_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (N : ℕ) (n n' : TwoIndex)
    (hn : n 0 ≠ 0) (hn' : n' 0 ≠ 0)
    (hscale : R ≤ |(n 0 : ℝ)|) (hscale' : R ≤ |(n' 0 : ℝ)|) :
    ‖(∑ j ∈ Finset.range N, periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n) -
        ∑ j ∈ Finset.range N, periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n'‖ ≤
      b1A2ZeroModelUncutFourthConstant * ((2 : ℝ) ^ N - 1) * dist n n' / R ^ 4 +
        (2 * b1A2ZeroModelOuterCutoffThirdConstant) * ((2 : ℝ) ^ N - 1) / R ^ 3 := by
  let A : ℝ := b1A2ZeroModelUncutFourthConstant * dist n n' / R ^ 4
  let B : ℝ := (2 * b1A2ZeroModelOuterCutoffThirdConstant) / R ^ 3
  have hsingle (j : ℕ) := norm_periodicKernel2_zeroModelShell_sub_outer_fourth_recombined_le
    hμ hR j n n' hn hn' hscale hscale'
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range N,
        ‖periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n -
          periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n'‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range N, (A + B) * (2 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      exact (hsingle j).trans_eq (by dsimp [A, B]; ring)
    _ = (A + B) * ∑ j ∈ Finset.range N, (2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ = (A + B) * ((2 : ℝ) ^ N - 1) := by rw [sum_two_pow_range_sub_one]
    _ = _ := by
      dsimp [A, B]
      ring

/-- **All-stage zero-model estimate with fourth recombination.**  This is the
literal mass-uniform zero-model coefficient, not just an uncut shell.  The
three terms are respectively the uncut fourth block, the full XXX cutoff block
and the genuine phase/support core. -/
theorem norm_periodicKernel2_zeroModel_sub_outer_fourth_recombined_allStages_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (N : ℕ) (n n' : TwoIndex)
    (hn : n 0 ≠ 0) (hn' : n' 0 ≠ 0)
    (hscale : R ≤ |(n 0 : ℝ)|) (hscale' : R ≤ |(n' 0 : ℝ)|) :
    ‖periodicKernel2 (b1A2LowModelZero μ) n -
        periodicKernel2 (b1A2LowModelZero μ) n'‖ ≤
      b1A2ZeroModelUncutFourthConstant * ((2 : ℝ) ^ N - 1) * dist n n' / R ^ 4 +
        (2 * b1A2ZeroModelOuterCutoffThirdConstant) * ((2 : ℝ) ^ N - 1) / R ^ 3 +
        4 * Real.pi * dist n n' / ((2 : ℝ) ^ N) ^ 3 := by
  rw [periodicKernel2_b1A2LowModelZero_dyadic_telescope hμ N n,
    periodicKernel2_b1A2LowModelZero_dyadic_telescope hμ N n']
  have hblock := norm_zeroModelShellBlock_sub_outer_fourth_recombined_le
    hμ hR N n n' hn hn' hscale hscale'
  have hcore := norm_periodicKernel2_b1A2LowModelZeroDyadicCore_sub_le hμ N n n'
  have hid :
      (∑ j ∈ Finset.range N, periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n) +
          periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n -
        ((∑ j ∈ Finset.range N, periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n') +
          periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n') =
      ((∑ j ∈ Finset.range N, periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n) -
        ∑ j ∈ Finset.range N, periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n') +
      (periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n -
        periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n') := by ring
  rw [hid]
  calc
    _ ≤ ‖(∑ j ∈ Finset.range N, periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n) -
          ∑ j ∈ Finset.range N, periodicKernel2 (b1A2LowModelZeroDyadicShell μ j) n'‖ +
        ‖periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n -
          periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n'‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hblock hcore

end

end SquareIce.MassiveMultiplier
