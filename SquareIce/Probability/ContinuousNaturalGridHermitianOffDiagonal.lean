/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ContinuousNaturalGridHermitianPositivity
import Mathlib.Algebra.QuadraticDiscriminant

set_option maxHeartbeats 1000000

/-!
# Off-diagonal control for continuous-natural-grid Hermitian covariation

The positive Hermitian forms on the actual continuous corrected path give an
almost-everywhere conjugate-symmetry law and an explicit off-diagonal bound in
terms of the two diagonal covariation entries.  The proofs use the literal
finite-grid entries; all same-block and unfinished/current terms remain inside
those entries.  No mesh limit or continuous-time bracket is constructed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.JointNormalizedCovariation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment

/-- Coefficients `1` at `i` and `u` at `j` (added when `i = j`). -/
private def hermitianAxisTest (i j : Axis) (u : ℂ) : Axis → ℂ :=
  fun k => (if k = i then 1 else 0) + u * (if k = j then 1 else 0)

private lemma hermitianForm_axisTest
    (i j : Axis) (u : ℂ) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s δ : ℝ≥0) (n : ℕ) (z : QuenchedSpace) :
    continuousWindowGridHermitianForm (hermitianAxisTest i j u) F ω start s δ n z =
      continuousWindowGridCovariation i i F ω start s δ n z +
        continuousWindowGridCovariation i j F ω start s δ n z * u +
        conj u * continuousWindowGridCovariation j i F ω start s δ n z +
        (Complex.normSq u : ℂ) * continuousWindowGridCovariation j j F ω start s δ n z := by
  fin_cases i <;> fin_cases j <;>
    simp [continuousWindowGridHermitianForm, hermitianAxisTest, Fin.sum_univ_two,
      ← Complex.mul_conj] <;> ring

/-- Swapping the actual grid-covariation coordinates conjugates the entry. -/
theorem continuousWindowGridCovariation_conj_swap
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    continuousWindowGridCovariation j i F ω start s δ n =ᵐ[
      independentQuenchedLaw ω start]
      fun z => conj (continuousWindowGridCovariation i j F ω start s δ n z) := by
  have hpos (c : Axis → ℂ) := continuousWindowGridHermitianForm_real_nonneg
    c F ω start s δ n
  filter_upwards [hpos (hermitianAxisTest i j 1), hpos (hermitianAxisTest i j Complex.I),
    hpos (hermitianAxisTest i i 0), hpos (hermitianAxisTest j j 0)]
    with z hone hI hAi hAj
  rw [hermitianForm_axisTest] at hone hI hAi hAj
  simp [Complex.normSq_apply] at hone hI hAi hAj
  apply Complex.ext
  · change (continuousWindowGridCovariation j i F ω start s δ n z).re =
      (continuousWindowGridCovariation i j F ω start s δ n z).re
    have h := hI.2
    have hi := hAi.2
    have hj := hAj.2
    linarith
  · change (continuousWindowGridCovariation j i F ω start s δ n z).im =
      -(continuousWindowGridCovariation i j F ω start s δ n z).im
    have h := hone.2
    have hi := hAi.2
    have hj := hAj.2
    linarith

/-- Every actual diagonal grid-covariation entry is AE real and nonnegative. -/
theorem continuousWindowGridCovariation_diag_real_nonneg
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      0 ≤ (continuousWindowGridCovariation i i F ω start s δ n z).re ∧
        (continuousWindowGridCovariation i i F ω start s δ n z).im = 0 := by
  filter_upwards [continuousWindowGridHermitianForm_real_nonneg
    (hermitianAxisTest i i 0) F ω start s δ n] with z hz
  rw [hermitianForm_axisTest] at hz
  simpa using hz

private lemma sq_le_mul_of_rat_quadratic_nonneg {A B C : ℝ}
    (h : ∀ r : ℚ, 0 ≤ A + 2 * (r : ℝ) * C + (r : ℝ) ^ 2 * B) :
    C ^ 2 ≤ A * B := by
  have hreal : ∀ x : ℝ, 0 ≤ B * (x * x) + (2 * C) * x + A := by
    intro x
    refine Rat.denseRange_cast.induction_on
      (p := fun x : ℝ => 0 ≤ B * (x * x) + (2 * C) * x + A) x ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · intro r
      convert h r using 1
      ring
  have hd := discrim_le_zero (a := B) (b := 2 * C) (c := A) hreal
  simp only [discrim] at hd
  nlinarith

/-- The squared magnitude of an off-diagonal entry is controlled by the two
literal diagonal entries, with the explicit constant two. -/
theorem normSq_continuousWindowGridCovariation_le_two
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    (fun z => Complex.normSq (continuousWindowGridCovariation i j F ω start s δ n z)) ≤ᵐ[
      independentQuenchedLaw ω start]
    fun z => 2 * (continuousWindowGridCovariation i i F ω start s δ n z).re *
      (continuousWindowGridCovariation j j F ω start s δ n z).re := by
  have hpos (c : Axis → ℂ) := continuousWindowGridHermitianForm_real_nonneg
    c F ω start s δ n
  filter_upwards [continuousWindowGridCovariation_diag_real_nonneg i F ω start s δ n,
    continuousWindowGridCovariation_diag_real_nonneg j F ω start s δ n,
    continuousWindowGridCovariation_conj_swap i j F ω start s δ n,
    ae_all_iff.mpr fun r : ℚ => hpos (hermitianAxisTest i j (r : ℂ)),
    ae_all_iff.mpr fun r : ℚ => hpos (hermitianAxisTest i j ((r : ℂ) * Complex.I))]
    with z hAi hAj hswap hr hri
  let A := continuousWindowGridCovariation i i F ω start s δ n z
  let B := continuousWindowGridCovariation j j F ω start s δ n z
  let C := continuousWindowGridCovariation i j F ω start s δ n z
  let D := continuousWindowGridCovariation j i F ω start s δ n z
  change 0 ≤ A.re ∧ A.im = 0 at hAi
  change 0 ≤ B.re ∧ B.im = 0 at hAj
  change D = conj C at hswap
  have hreal : ∀ r : ℚ, 0 ≤ A.re + 2 * (r : ℝ) * C.re + (r : ℝ) ^ 2 * B.re := by
    intro r
    have hz := (hr r).1
    rw [hermitianForm_axisTest] at hz
    change 0 ≤ (A + C * (r : ℂ) + conj (r : ℂ) * D +
      (Complex.normSq (r : ℂ) : ℂ) * B).re at hz
    simp [hAj.2, hswap, Complex.normSq_apply] at hz
    nlinarith
  have himag : ∀ r : ℚ, 0 ≤ A.re - 2 * (r : ℝ) * C.im + (r : ℝ) ^ 2 * B.re := by
    intro r
    have hz := (hri r).1
    rw [hermitianForm_axisTest] at hz
    change 0 ≤ (A + C * ((r : ℂ) * Complex.I) + conj ((r : ℂ) * Complex.I) * D +
      (Complex.normSq ((r : ℂ) * Complex.I) : ℂ) * B).re at hz
    simp [hAj.2, hswap, Complex.normSq_apply] at hz
    nlinarith
  have hre : C.re ^ 2 ≤ A.re * B.re :=
    sq_le_mul_of_rat_quadratic_nonneg hreal
  have him : C.im ^ 2 ≤ A.re * B.re := by
    have hneg : (-C.im) ^ 2 ≤ A.re * B.re := by
      apply sq_le_mul_of_rat_quadratic_nonneg (C := -C.im)
      intro r
      convert himag r using 1
      ring
    nlinarith
  change Complex.normSq C ≤ 2 * A.re * B.re
  rw [Complex.normSq_apply]
  nlinarith

/-- Inverse-square spatial normalization preserves the explicit off-diagonal
bound, with the same constant and no nonzero-scale premise. -/
theorem normSq_normalizedContinuousWindowGridCovariation_le_two
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s δ : ℝ≥0) (n : ℕ) :
    (fun z => Complex.normSq
      (normalizedContinuousWindowGridCovariation a i j F ω start s δ n z)) ≤ᵐ[
      independentQuenchedLaw ω start]
    fun z => 2 * (normalizedContinuousWindowGridCovariation
      a i i F ω start s δ n z).re *
      (normalizedContinuousWindowGridCovariation a j j F ω start s δ n z).re := by
  filter_upwards [normSq_continuousWindowGridCovariation_le_two i j F ω start s δ n]
    with z hz
  let r : ℝ := (a ^ 2)⁻¹
  let A := continuousWindowGridCovariation i i F ω start s δ n z
  let B := continuousWindowGridCovariation j j F ω start s δ n z
  let C := continuousWindowGridCovariation i j F ω start s δ n z
  change Complex.normSq ((r : ℂ) * C) ≤
    2 * ((r : ℂ) * A).re * ((r : ℂ) * B).re
  change Complex.normSq C ≤ 2 * A.re * B.re at hz
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    r * r * Complex.normSq C ≤ r * r * (2 * A.re * B.re) :=
      mul_le_mul_of_nonneg_left hz (mul_self_nonneg r)
    _ = _ := by ring

end

end SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
