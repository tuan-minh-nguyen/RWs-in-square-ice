import SquareIce.Analysis.ReciprocalSheetUniformRowApproximation
import SquareIce.Analysis.FirstFamilyLpBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Operator-norm obstruction for sharp reciprocal cutoffs

Strong approximation on bounded-row-energy inputs does not imply operator-norm
convergence. Explicit phase-modulated finite test blocks give a uniform lower
bound for the difference of cutoffs `N` and `3N`. This isolates the remaining
raw/phase obstruction without asserting a norm limit.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawNormObstruction

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetGlobalApproximation
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated

noncomputable section

set_option maxHeartbeats 800000

private def inputBlock (N : ℕ) : Finset ℤ := Finset.Icc 0 ((N : ℤ) - 1)

private def outputBlock (N : ℕ) : Finset ℤ :=
  Finset.Icc (2 * (N : ℤ) + 1) (3 * (N : ℤ))

private def phaseCoefficient (N : ℕ) (n : ℤ) : ℂ :=
  (Real.sqrt N : ℂ)⁻¹ * Complex.exp (((n : ℝ) / (4 * (N : ℝ)) : ℝ) * Complex.I)

private def inputVector (N : ℕ) : RowLp :=
  finiteSupportVector (inputBlock N) (phaseCoefficient N)

private def outputVector (N : ℕ) : RowLp :=
  finiteSupportVector (outputBlock N) (phaseCoefficient N)

private lemma inputBlock_card (N : ℕ) : (inputBlock N).card = N := by
  simp [inputBlock, Int.card_Icc]

private lemma outputBlock_card (N : ℕ) : (outputBlock N).card = N := by
  simp only [outputBlock, Int.card_Icc]
  ring_nf
  rw [Int.toNat_natCast]

private lemma norm_phaseCoefficient_sq {N : ℕ} (hN : 0 < N) (n : ℤ) :
    ‖phaseCoefficient N n‖ ^ 2 = (N : ℝ)⁻¹ := by
  rw [phaseCoefficient, norm_mul, norm_inv, Complex.norm_real,
    Complex.norm_exp_ofReal_mul_I, mul_pow, inv_pow, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N)]
  simp

private lemma norm_inputVector {N : ℕ} (hN : 0 < N) : ‖inputVector N‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [inputVector, norm_finiteSupportVector_sq]
  simp_rw [norm_phaseCoefficient_sq hN]
  rw [Finset.sum_const, inputBlock_card, nsmul_eq_mul, one_pow]
  field_simp

private lemma norm_outputVector {N : ℕ} (hN : 0 < N) : ‖outputVector N‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [outputVector, norm_finiteSupportVector_sq]
  simp_rw [norm_phaseCoefficient_sq hN]
  rw [Finset.sum_const, outputBlock_card, nsmul_eq_mul, one_pow]
  field_simp

private lemma band_of_mem_blocks {N : ℕ} {m n : ℤ}
    (hm : m ∈ inputBlock N) (hn : n ∈ outputBlock N) :
    (N : ℤ) < n - m ∧ n - m ≤ 3 * (N : ℤ) := by
  rw [inputBlock, Finset.mem_Icc] at hm
  rw [outputBlock, Finset.mem_Icc] at hn
  omega

private lemma cutoff_difference_of_mem_blocks {N : ℕ} {m n : ℤ}
    (hm : m ∈ inputBlock N) (hn : n ∈ outputBlock N) :
    truncatedReciprocalKernel (3 * N) (n - m) - truncatedReciprocalKernel N (n - m) =
      (reciprocalKernel (n - m) : ℂ) := by
  obtain ⟨hlo, hhi⟩ := band_of_mem_blocks hm hn
  have h3 : n - m ∈ frequencyWindow (3 * N) := by
    rw [frequencyWindow, Finset.mem_Icc]
    constructor <;> omega
  have hN : n - m ∉ frequencyWindow N := by
    rw [frequencyWindow, Finset.mem_Icc]
    omega
  rw [truncatedReciprocalKernel, if_pos h3, truncatedReciprocalKernel, if_neg hN, sub_zero]

private lemma reciprocalKernel_of_mem_blocks {N : ℕ} {m n : ℤ}
    (hm : m ∈ inputBlock N) (hn : n ∈ outputBlock N) :
    (reciprocalKernel (n - m) : ℂ) = (((n - m : ℤ) : ℝ)⁻¹ : ℂ) := by
  have hk : n - m ≠ 0 := by have := (band_of_mem_blocks hm hn).1; omega
  rw [reciprocalKernel_of_ne_zero hk]
  norm_cast

private lemma phase_pair_re {N : ℕ} (hN : 0 < N) (m n : ℤ) :
    (conj (phaseCoefficient N n) * phaseCoefficient N m *
      (((n - m : ℤ) : ℝ)⁻¹ : ℂ)).re =
      (N : ℝ)⁻¹ * Real.cos (((n - m : ℤ) : ℝ) / (4 * (N : ℝ))) *
        (((n - m : ℤ) : ℝ)⁻¹) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [phaseCoefficient, phaseCoefficient]
  simp only [map_mul, map_inv₀, Complex.conj_ofReal]
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, mul_neg, Complex.conj_ofReal]
  have hcomm :
      ((Real.sqrt N : ℂ)⁻¹ *
          Complex.exp (-(((n : ℝ) / (4 * (N : ℝ)) : ℝ) * Complex.I))) *
        ((Real.sqrt N : ℂ)⁻¹ *
          Complex.exp (((m : ℝ) / (4 * (N : ℝ)) : ℝ) * Complex.I)) *
        (((n - m : ℤ) : ℝ)⁻¹ : ℂ) =
      ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
        (Complex.exp (-(((n : ℝ) / (4 * (N : ℝ)) : ℝ) * Complex.I)) *
          Complex.exp (((m : ℝ) / (4 * (N : ℝ)) : ℝ) * Complex.I)) *
        (((n - m : ℤ) : ℝ)⁻¹ : ℂ) := by ring
  rw [hcomm, ← Complex.exp_add]
  have harg : -(((n : ℝ) / (4 * (N : ℝ)) : ℝ) * Complex.I) +
      (((m : ℝ) / (4 * (N : ℝ)) : ℝ) * Complex.I) =
      (((m - n : ℤ) : ℝ) / (4 * (N : ℝ)) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  rw [show ((m - n : ℤ) : ℝ) / (4 * (N : ℝ)) =
    -(((n - m : ℤ) : ℝ) / (4 * (N : ℝ))) by push_cast; ring]
  have hs : (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹ = ((N : ℝ)⁻¹ : ℂ) := by
    rw [← mul_inv_rev, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  rw [hs]
  simp only [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  push_cast
  ring

private lemma cos_band_le {N : ℕ} (hN : 0 < N) {m n : ℤ}
    (hm : m ∈ inputBlock N) (hn : n ∈ outputBlock N) :
    (1 : ℝ) / 2 ≤ Real.cos (((n - m : ℤ) : ℝ) / (4 * (N : ℝ))) := by
  obtain ⟨hlo, hhi⟩ := band_of_mem_blocks hm hn
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hx0 : 0 ≤ ((n - m : ℤ) : ℝ) / (4 * (N : ℝ)) := by
    have hx : (0 : ℝ) ≤ ((n - m : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ n - m by omega)
    positivity
  have hx1 : ((n - m : ℤ) : ℝ) / (4 * (N : ℝ)) ≤ 3 / 4 := by
    have hx : ((n - m : ℤ) : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hhi
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * N)]
    nlinarith
  have hb := Real.one_sub_sq_div_two_le_cos
    (x := ((n - m : ℤ) : ℝ) / (4 * (N : ℝ)))
  have hs : (((n - m : ℤ) : ℝ) / (4 * (N : ℝ))) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (((n - m : ℤ) : ℝ) / (4 * (N : ℝ)))]
  linarith

private lemma inner_cutoff_difference {N : ℕ} :
    inner ℂ (outputVector N)
      ((partialReciprocalOperator (3 * N) - partialReciprocalOperator N) (inputVector N)) =
    ∑ n ∈ outputBlock N, ∑ m ∈ inputBlock N,
      conj (phaseCoefficient N n) * phaseCoefficient N m *
        (reciprocalKernel (n - m) : ℂ) := by
  classical
  simp only [outputVector, inputVector, finiteSupportVector, map_sum,
    sub_apply, lp.coeFn_sub, Pi.sub_apply,
    map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    lp.inner_single_left, RCLike.inner_apply, map_one,
    partialReciprocalOperator_single, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro m hm
  rw [cutoff_difference_of_mem_blocks hm hn]
  ring

private lemma inner_cutoff_difference_re {N : ℕ} (hN : 0 < N) :
    (inner ℂ (outputVector N)
      ((partialReciprocalOperator (3 * N) - partialReciprocalOperator N)
        (inputVector N))).re =
    ∑ n ∈ outputBlock N, ∑ m ∈ inputBlock N,
      (N : ℝ)⁻¹ * Real.cos (((n - m : ℤ) : ℝ) / (4 * (N : ℝ))) *
        (((n - m : ℤ) : ℝ)⁻¹) := by
  rw [inner_cutoff_difference, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [reciprocalKernel_of_mem_blocks hm hn, phase_pair_re hN]

private lemma one_div_six_le_inner_cutoff_difference_re {N : ℕ} (hN : 0 < N) :
    (1 : ℝ) / 6 ≤ (inner ℂ (outputVector N)
      ((partialReciprocalOperator (3 * N) - partialReciprocalOperator N)
        (inputVector N))).re := by
  rw [inner_cutoff_difference_re hN]
  let C : ℝ := (N : ℝ)⁻¹ * (1 / 2) * (3 * (N : ℝ))⁻¹
  have hcard : (1 : ℝ) / 6 =
      ∑ _n ∈ outputBlock N, ∑ _m ∈ inputBlock N, C := by
    simp only [Finset.sum_const, outputBlock_card, inputBlock_card, nsmul_eq_mul]
    dsimp [C]
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
    ring
  rw [hcard]
  apply Finset.sum_le_sum
  intro n hn
  apply Finset.sum_le_sum
  intro m hm
  obtain ⟨hlo, hhi⟩ := band_of_mem_blocks hm hn
  have hk : (0 : ℝ) < ((n - m : ℤ) : ℝ) := by exact_mod_cast (show 0 < n - m by omega)
  have hk' : ((n - m : ℤ) : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hhi
  have hinv : (3 * (N : ℝ))⁻¹ ≤ (((n - m : ℤ) : ℝ)⁻¹) := by
    simpa only [one_div] using one_div_le_one_div_of_le hk hk'
  have hc := cos_band_le hN hm hn
  dsimp [C]
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hc0 : (0 : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
  have hcos0 : 0 ≤ Real.cos (((n - m : ℤ) : ℝ) / (4 * (N : ℝ))) := hc0.trans hc
  calc
    (N : ℝ)⁻¹ * (1 / 2) * (3 * (N : ℝ))⁻¹ ≤
        (N : ℝ)⁻¹ * Real.cos (((n - m : ℤ) : ℝ) / (4 * (N : ℝ))) *
          (3 * (N : ℝ))⁻¹ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc hN0) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * Real.cos (((n - m : ℤ) : ℝ) / (4 * (N : ℝ))) *
        (((n - m : ℤ) : ℝ)⁻¹) := by
      exact mul_le_mul_of_nonneg_left hinv
        (mul_nonneg hN0 hcos0)

/-- Explicit positive lower bound for the separated sharp cutoffs. -/
theorem one_div_six_le_norm_partialReciprocalOperator_three_mul_sub {N : ℕ} (hN : 0 < N) :
    (1 : ℝ) / 6 ≤ ‖partialReciprocalOperator (3 * N) - partialReciprocalOperator N‖ := by
  have hre : (inner ℂ (outputVector N)
      ((partialReciprocalOperator (3 * N) - partialReciprocalOperator N)
        (inputVector N))).re ≤
      ‖partialReciprocalOperator (3 * N) - partialReciprocalOperator N‖ := by
    calc
      (inner ℂ (outputVector N)
        ((partialReciprocalOperator (3 * N) - partialReciprocalOperator N)
          (inputVector N))).re ≤
        ‖inner ℂ (outputVector N)
          ((partialReciprocalOperator (3 * N) - partialReciprocalOperator N)
            (inputVector N))‖ := Complex.re_le_norm _
      _ ≤ ‖outputVector N‖ * ‖(partialReciprocalOperator (3 * N) -
          partialReciprocalOperator N) (inputVector N)‖ := norm_inner_le_norm _ _
      _ = ‖(partialReciprocalOperator (3 * N) - partialReciprocalOperator N)
          (inputVector N)‖ := by rw [norm_outputVector hN, one_mul]
      _ ≤ ‖partialReciprocalOperator (3 * N) - partialReciprocalOperator N‖ *
          ‖inputVector N‖ :=
        (partialReciprocalOperator (3 * N) - partialReciprocalOperator N).le_opNorm _
      _ = ‖partialReciprocalOperator (3 * N) - partialReciprocalOperator N‖ := by
        rw [norm_inputVector hN, mul_one]
  exact (one_div_six_le_inner_cutoff_difference_re hN).trans hre

/-- Sharp reciprocal cutoffs are not operator-norm Cauchy. -/
theorem not_cauchySeq_partialReciprocalOperator :
    ¬ CauchySeq partialReciprocalOperator := by
  intro hc
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hc (1 / 12 : ℝ) (by norm_num)
  let N := K + 1
  have hN : 0 < N := Nat.succ_pos _
  have hsmall := hK (3 * N) (by omega) N (by omega)
  rw [dist_eq_norm] at hsmall
  have hlarge := one_div_six_le_norm_partialReciprocalOperator_three_mul_sub hN
  linarith

end

end DiscreteMikhlin.SingularSheetRawNormObstruction
