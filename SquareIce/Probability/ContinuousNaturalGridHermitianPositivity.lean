/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.FiniteGridPredictableCovariationCauchySchwarz

set_option maxHeartbeats 1000000

/-!
# Positive Hermitian forms of continuous-natural-grid covariation

For complex coefficients `c`, the Hermitian quadratic form of the actual
continuous-natural-grid Doob covariation is a sum of conditional squared norms
of the linearly combined literal path increments.  Consequently the form is,
almost everywhere, real and nonnegative.  The same statement holds after the
literal inverse-square spatial normalization, including at scale zero.

This is a random finite-grid PSD/polarization property of the constructed Doob
compensator.  It neither constructs an all-real-time bracket nor takes a mesh
limit.  All same-block mixed terms and unfinished/current increments remain in
the displayed conditional expectations.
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

/-- The Hermitian quadratic form of the constructed covariation matrix. -/
noncomputable def continuousWindowGridHermitianForm
    (c : Axis → ℂ) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) : ℕ → QuenchedSpace → ℂ :=
  fun n z => ∑ i, ∑ j, conj (c i) *
    continuousWindowGridCovariation i j F ω start s δ n z * c j

/-- Its inverse-square normalized counterpart, entry by entry. -/
noncomputable def normalizedContinuousWindowGridHermitianForm
    (a : ℝ) (c : Axis → ℂ) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s δ : ℝ≥0) : ℕ → QuenchedSpace → ℂ :=
  fun n z => ∑ i, ∑ j, conj (c i) *
    normalizedContinuousWindowGridCovariation a i j F ω start s δ n z * c j

private lemma condExp_mul_conj_self_eq_ofReal
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} {G : Ω → ℂ}
    (hG : MemLp G 2 P) :
    P[fun z => G z * conj (G z) | m] =ᵐ[P]
      fun z => (P[fun w => Complex.normSq (G w) | m] z : ℂ) := by
  have hGstar : MemLp (fun z => conj (G z)) 2 P := by
    change MemLp (star G) 2 P
    exact hG.star
  have hprod : Integrable (fun z => G z * conj (G z)) P :=
    hG.integrable_mul hGstar
  have hnorm : Integrable (fun z => Complex.normSq (G z)) P := by
    have h := hG.norm.integrable_sq
    simpa only [Complex.normSq_eq_norm_sq] using h
  have hcomm := Complex.ofRealCLM.comp_condExp_comm (μ := P) (m := m) hnorm
  have heq : (fun z => G z * conj (G z)) =
      (Complex.ofRealCLM ∘ fun z => Complex.normSq (G z)) := by
    funext z
    exact Complex.mul_conj (G z)
  rw [heq]
  filter_upwards [hcomm] with z hz
  exact hz.symm

private lemma condExp_mul_conj_self_real_nonneg
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} {G : Ω → ℂ}
    (hG : MemLp G 2 P) :
    ∀ᵐ z ∂P, 0 ≤ (P[fun w => G w * conj (G w) | m] z).re ∧
      (P[fun w => G w * conj (G w) | m] z).im = 0 := by
  have heq := condExp_mul_conj_self_eq_ofReal (m := m) hG
  have hnonneg : 0 ≤ᵐ[P] P[fun w => Complex.normSq (G w) | m] :=
    condExp_nonneg (ae_of_all P fun w => Complex.normSq_nonneg _)
  filter_upwards [heq, hnonneg] with z hz hnn
  rw [hz]
  exact ⟨hnn, rfl⟩

/-- Every finite-grid covariation entry is the sum of its literal same-block
conditional Hermitian increments. -/
theorem continuousWindowGridCovariation_eq_sum_condExp
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    continuousWindowGridCovariation i j F ω start s δ n =ᵐ[
      independentQuenchedLaw ω start] fun z => ∑ k ∈ Finset.range n,
        (independentQuenchedLaw ω start)[fun w =>
          realizedCorrectedVectorIncrement F ω start
              (correctedGridTime s δ k) (correctedGridTime s δ (k + 1)) w i *
            conj (realizedCorrectedVectorIncrement F ω start
              (correctedGridTime s δ k) (correctedGridTime s δ (k + 1)) w j) |
          correctedGridFiltration F ω start s δ k] z := by
  induction n with
  | zero => exact ae_of_all _ fun z => by simp
  | succ n ih =>
      filter_upwards [continuousWindowGridCovariation_add_one i j F ω start s δ n, ih]
        with z hstep hprev
      rw [hstep, hprev, Finset.sum_range_succ]

private lemma weighted_condExp_hermitianIncrement
    (c : Axis → ℂ) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (k : ℕ) :
    (fun z => ∑ i, ∑ j, conj (c i) *
      (independentQuenchedLaw ω start)[fun w =>
        realizedCorrectedVectorIncrement F ω start
            (correctedGridTime s δ k) (correctedGridTime s δ (k + 1)) w i *
          conj (realizedCorrectedVectorIncrement F ω start
            (correctedGridTime s δ k) (correctedGridTime s δ (k + 1)) w j) |
        correctedGridFiltration F ω start s δ k] z * c j) =ᵐ[
      independentQuenchedLaw ω start]
      (independentQuenchedLaw ω start)[fun w =>
        (∑ i, conj (c i) * realizedCorrectedVectorIncrement F ω start
          (correctedGridTime s δ k) (correctedGridTime s δ (k + 1)) w i) *
        conj (∑ i, conj (c i) * realizedCorrectedVectorIncrement F ω start
          (correctedGridTime s δ k) (correctedGridTime s δ (k + 1)) w i) |
        correctedGridFiltration F ω start s δ k] := by
  let P := independentQuenchedLaw ω start
  let N := correctedGridFiltration F ω start s δ
  let D : Axis → QuenchedSpace → ℂ := fun i w =>
    realizedCorrectedVectorIncrement F ω start
      (correctedGridTime s δ k) (correctedGridTime s δ (k + 1)) w i
  let G : QuenchedSpace → ℂ := fun w => ∑ i, conj (c i) * D i w
  let x : Axis × Axis → QuenchedSpace → ℂ := fun p w =>
    (conj (c p.1) * c p.2) • (D p.1 w * conj (D p.2 w))
  have hint (i j : Axis) : Integrable (fun w => D i w * conj (D j w)) P := by
    have hj : MemLp (fun w => conj (D j w)) 2 P := by
      change MemLp (star (D j)) 2 P
      exact (memLp_realizedCorrectedIncrement_two j F ω start
        (correctedGridTime s δ k) (correctedGridTime s δ (k + 1))).star
    exact (memLp_realizedCorrectedIncrement_two i F ω start
      (correctedGridTime s δ k) (correctedGridTime s δ (k + 1))).integrable_mul hj
  have hdecomp : (fun w => G w * conj (G w)) = ∑ p ∈ Finset.univ, x p := by
    funext w
    simp only [G, x, smul_eq_mul, map_sum, map_mul, RCLike.conj_conj,
      Finset.sum_mul, Finset.mul_sum, Finset.sum_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hchange := Filter.EventuallyEq.of_eq (l := ae P)
    (congrArg (fun f : QuenchedSpace → ℂ => P[f | N k]) hdecomp)
  have hsum : P[∑ p ∈ Finset.univ, x p | N k] =ᵐ[P]
      ∑ p ∈ Finset.univ, P[x p | N k] :=
    condExp_finsetSum (fun p _ => (hint p.1 p.2).const_mul _) (N k)
  have hterms : (∑ p ∈ (Finset.univ : Finset (Axis × Axis)), P[x p | N k]) =ᵐ[P]
      ∑ p ∈ (Finset.univ : Finset (Axis × Axis)), (conj (c p.1) * c p.2) • P[fun w =>
        D p.1 w * conj (D p.2 w) | N k] := by
    exact eventuallyEq_sum fun (p : Axis × Axis) _ =>
      condExp_smul (conj (c p.1) * c p.2)
        (fun w => D p.1 w * conj (D p.2 w)) (N k)
  filter_upwards [hchange, hsum, hterms] with z hchangez hsumz htermsz
  change (∑ i, ∑ j, conj (c i) * P[fun w => D i w * conj (D j w) | N k] z * c j) =
    P[fun w => G w * conj (G w) | N k] z
  rw [hchangez, hsumz, htermsz]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **Random block-sum Hermitian form.**  For every complex test vector, the
actual grid covariation form is the accumulated conditional squared norm of
the correspondingly combined continuous-path increments. -/
theorem continuousWindowGridHermitianForm_eq_sum_condExp
    (c : Axis → ℂ) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    continuousWindowGridHermitianForm c F ω start s δ n =ᵐ[
      independentQuenchedLaw ω start] fun z => ∑ k ∈ Finset.range n,
        (independentQuenchedLaw ω start)[fun w =>
          (∑ i, conj (c i) * realizedCorrectedVectorIncrement F ω start
            (correctedGridTime s δ k) (correctedGridTime s δ (k + 1)) w i) *
          conj (∑ i, conj (c i) * realizedCorrectedVectorIncrement F ω start
            (correctedGridTime s δ k) (correctedGridTime s δ (k + 1)) w i) |
          correctedGridFiltration F ω start s δ k] z := by
  induction n with
  | zero => exact ae_of_all _ fun z => by simp [continuousWindowGridHermitianForm]
  | succ n ih =>
      have hsteps : ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ i j : Axis,
          continuousWindowGridCovariation i j F ω start s δ (n + 1) z =
            continuousWindowGridCovariation i j F ω start s δ n z +
              (independentQuenchedLaw ω start)[fun w =>
                realizedCorrectedVectorIncrement F ω start
                    (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) w i *
                  conj (realizedCorrectedVectorIncrement F ω start
                    (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) w j) |
                correctedGridFiltration F ω start s δ n] z := by
        exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
          continuousWindowGridCovariation_add_one i j F ω start s δ n
      filter_upwards [ih, hsteps, weighted_condExp_hermitianIncrement c F ω start s δ n]
        with z hprev hstep hweighted
      simp only [continuousWindowGridHermitianForm] at hprev ⊢
      rw [Finset.sum_range_succ, ← hweighted, ← hprev]
      simp only [hstep, mul_add, add_mul, Finset.sum_add_distrib]

/-- The random Hermitian form is almost everywhere real and nonnegative. -/
theorem continuousWindowGridHermitianForm_real_nonneg
    (c : Axis → ℂ) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      0 ≤ (continuousWindowGridHermitianForm c F ω start s δ n z).re ∧
        (continuousWindowGridHermitianForm c F ω start s δ n z).im = 0 := by
  let P := independentQuenchedLaw ω start
  let N := correctedGridFiltration F ω start s δ
  let G : ℕ → QuenchedSpace → ℂ := fun k w =>
    ∑ i, conj (c i) * realizedCorrectedVectorIncrement F ω start
      (correctedGridTime s δ k) (correctedGridTime s δ (k + 1)) w i
  have hG (k : ℕ) : MemLp (G k) 2 P := by
    apply memLp_finsetSum Finset.univ
    intro i _
    exact (memLp_realizedCorrectedIncrement_two i F ω start
      (correctedGridTime s δ k) (correctedGridTime s δ (k + 1))).const_mul _
  have hpos : ∀ᵐ z ∂P, ∀ k : ℕ, 0 ≤ (P[fun w => G k w * conj (G k w) | N k] z).re ∧
      (P[fun w => G k w * conj (G k w) | N k] z).im = 0 :=
    ae_all_iff.mpr fun k => condExp_mul_conj_self_real_nonneg (hG k)
  filter_upwards [continuousWindowGridHermitianForm_eq_sum_condExp c F ω start s δ n,
    hpos] with z hform hz
  change continuousWindowGridHermitianForm c F ω start s δ n z =
    ∑ k ∈ Finset.range n, P[fun w => G k w * conj (G k w) | N k] z at hform
  rw [hform]
  constructor
  · simp only [Complex.re_sum]
    exact Finset.sum_nonneg fun k _ => (hz k).1
  · simp only [Complex.im_sum, (fun k => (hz k).2), Finset.sum_const_zero]

/-- Inverse-square normalization scales the Hermitian form, without changing
any grid time or increment. -/
theorem normalizedContinuousWindowGridHermitianForm_eq_smul
    (a : ℝ) (c : Axis → ℂ) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s δ : ℝ≥0) (n : ℕ) (z : QuenchedSpace) :
    normalizedContinuousWindowGridHermitianForm a c F ω start s δ n z =
      (a ^ 2)⁻¹ • continuousWindowGridHermitianForm c F ω start s δ n z := by
  simp only [normalizedContinuousWindowGridHermitianForm,
    continuousWindowGridHermitianForm, normalizedContinuousWindowGridCovariation,
    RCLike.real_smul_eq_coe_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

/-- The normalized random Hermitian form is also almost everywhere real and
nonnegative.  No nonzero-scale assumption is needed. -/
theorem normalizedContinuousWindowGridHermitianForm_real_nonneg
    (a : ℝ) (c : Axis → ℂ) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s δ : ℝ≥0) (n : ℕ) :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      0 ≤ (normalizedContinuousWindowGridHermitianForm a c F ω start s δ n z).re ∧
        (normalizedContinuousWindowGridHermitianForm a c F ω start s δ n z).im = 0 := by
  filter_upwards [continuousWindowGridHermitianForm_real_nonneg c F ω start s δ n]
    with z hz
  rw [normalizedContinuousWindowGridHermitianForm_eq_smul]
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have ha : 0 ≤ (a ^ 2)⁻¹ := by positivity
  exact ⟨mul_nonneg ha hz.1, by rw [hz.2, mul_zero]⟩

end

end SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
