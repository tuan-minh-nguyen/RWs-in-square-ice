import SquareIce.Analysis.SingularMikhlinL2
import Mathlib.Order.Filter.AtTopBot.Interval

/-!
# Finite Fourier approximations of the singular reciprocal operator

The sharp frequency cutoffs of the reciprocal kernel are absolutely summable
for each fixed cutoff.  They converge strongly to the Fourier-defined
reciprocal operator on every finitely supported `ℓ²` vector.  The error is
controlled by the exact `L²` distance between the corresponding Fourier
partial sum and the singular sawtooth.  No absolute summability of `1/n`, and
no uniform operator-norm approximation, is asserted.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularApproximation

open DiscreteMikhlin

noncomputable section

set_option maxHeartbeats 800000

/-- The symmetric integer frequency window `[-N,N]`. -/
def frequencyWindow (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- The literal reciprocal kernel with all frequencies outside `[-N,N]`
removed. -/
def truncatedReciprocalKernel (N : ℕ) (n : ℤ) : ℂ :=
  if n ∈ frequencyWindow N then (reciprocalKernel n : ℂ) else 0

/-- The finite Fourier polynomial of a finitely supported input. -/
private def inputFourierPolynomial (s : Finset ℤ) (a : ℤ → ℂ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ m ∈ s, a m * fourier m x

/-- The finite Fourier partial sum of the singular sawtooth. -/
private def truncatedSawtooth (N : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ n ∈ frequencyWindow N, (reciprocalKernel n : ℂ) * fourier n x

private lemma continuous_fourierPolynomial (s : Finset ℤ) (a : ℤ → ℂ) :
    Continuous (inputFourierPolynomial s a) := by
  unfold inputFourierPolynomial
  apply continuous_finsetSum
  intro m hm
  exact (map_continuous (fourier m)).const_mul (a m)

private lemma continuous_truncatedSawtooth (N : ℕ) :
    Continuous (truncatedSawtooth N) := by
  unfold truncatedSawtooth
  apply continuous_finsetSum
  intro n hn
  exact (map_continuous (fourier n)).const_mul _

private lemma norm_fourierPolynomial_le (s : Finset ℤ) (a : ℤ → ℂ)
    (x : AddCircle (1 : ℝ)) :
    ‖inputFourierPolynomial s a x‖ ≤ ∑ m ∈ s, ‖a m‖ := by
  calc
    ‖inputFourierPolynomial s a x‖ ≤ ∑ m ∈ s, ‖a m * fourier m x‖ :=
      norm_sum_le _ _
    _ = ∑ m ∈ s, ‖a m‖ := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [norm_mul, show ‖fourier m x‖ = 1 from Circle.norm_coe _, mul_one]

private lemma norm_truncatedSawtooth_le (N : ℕ) (x : AddCircle (1 : ℝ)) :
    ‖truncatedSawtooth N x‖ ≤
      ∑ n ∈ frequencyWindow N, ‖(reciprocalKernel n : ℂ)‖ := by
  calc
    ‖truncatedSawtooth N x‖ ≤
        ∑ n ∈ frequencyWindow N, ‖(reciprocalKernel n : ℂ) * fourier n x‖ :=
      norm_sum_le _ _
    _ = ∑ n ∈ frequencyWindow N, ‖(reciprocalKernel n : ℂ)‖ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [norm_mul, show ‖fourier n x‖ = 1 from Circle.norm_coe _, mul_one]

private lemma memLp_inputFourierPolynomial_top (s : Finset ℤ) (a : ℤ → ℂ) :
    MemLp (inputFourierPolynomial s a) ∞ (@haarAddCircle 1 (Fact.mk (by norm_num))) :=
  memLp_top_of_bound (continuous_fourierPolynomial s a).aestronglyMeasurable _
    (ae_of_all _ (norm_fourierPolynomial_le s a))

private lemma memLp_inputFourierPolynomial_two (s : Finset ℤ) (a : ℤ → ℂ) :
    MemLp (inputFourierPolynomial s a) 2 (@haarAddCircle 1 (Fact.mk (by norm_num))) :=
  MemLp.of_bound (continuous_fourierPolynomial s a).aestronglyMeasurable _
    (ae_of_all _ (norm_fourierPolynomial_le s a))

private lemma memLp_truncatedSawtooth_top (N : ℕ) :
    MemLp (truncatedSawtooth N) ∞ (@haarAddCircle 1 (Fact.mk (by norm_num))) :=
  memLp_top_of_bound (continuous_truncatedSawtooth N).aestronglyMeasurable _
    (ae_of_all _ (norm_truncatedSawtooth_le N))

private lemma memLp_singularMultiplierCircle_two :
    MemLp singularMultiplierCircle 2 (@haarAddCircle 1 (Fact.mk (by norm_num))) := by
  apply MemLp.haarAddCircle
  apply MemLp.memLp_liftIoc
  apply MemLp.of_bound continuous_sawtoothBase.aestronglyMeasurable Real.pi
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with x hx
  apply norm_sawtoothBase_le
  have hx1 := hx.1
  have hx2 := hx.2
  norm_num at hx1 hx2 ⊢
  exact ⟨hx1.le, hx2⟩

/-- The input polynomial as an `L∞` vector. -/
private def inputPolynomialTop (s : Finset ℤ) (a : ℤ → ℂ) :
    Lp ℂ ∞ (@haarAddCircle 1 (Fact.mk (by norm_num))) :=
  (memLp_inputFourierPolynomial_top s a).toLp _

/-- The input polynomial as an `L²` vector. -/
private def inputPolynomialL2 (s : Finset ℤ) (a : ℤ → ℂ) :
    Lp ℂ 2 (@haarAddCircle 1 (Fact.mk (by norm_num))) :=
  (memLp_inputFourierPolynomial_two s a).toLp _

/-- The truncated symbol as an `L∞` vector, used to define its bounded
multiplication operator on circle `L²`. -/
private def truncatedSawtoothTop (N : ℕ) :
    Lp ℂ ∞ (@haarAddCircle 1 (Fact.mk (by norm_num))) :=
  (memLp_truncatedSawtooth_top N).toLp _

/-- The truncated symbol as an `L²` vector, used to measure approximation. -/
def truncatedSawtoothL2 (N : ℕ) :
    Lp ℂ 2 (@haarAddCircle 1 (Fact.mk (by norm_num))) :=
  ∑ n ∈ frequencyWindow N, (reciprocalKernel n : ℂ) • fourierLp 2 n

/-- The singular sawtooth as an `L²` vector. -/
def singularSawtoothL2 :
    Lp ℂ 2 (@haarAddCircle 1 (Fact.mk (by norm_num))) :=
  memLp_singularMultiplierCircle_two.toLp _

private lemma coeFn_truncatedSawtoothTop (N : ℕ) :
    (truncatedSawtoothTop N : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
      truncatedSawtooth N :=
  memLp_truncatedSawtooth_top N |>.coeFn_toLp

private lemma coeFn_truncatedSawtoothL2 (N : ℕ) :
    (truncatedSawtoothL2 N : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
      truncatedSawtooth N := by
  filter_upwards [Lp.coeFn_fun_finsetSum (frequencyWindow N)
      (fun n => (reciprocalKernel n : ℂ) • fourierLp 2 n),
    ae_all_iff.mpr (fun n => Lp.coeFn_smul (reciprocalKernel n : ℂ) (fourierLp 2 n)),
    ae_all_iff.mpr (fun n => coeFn_fourierLp 2 n)] with x hsum hsmul hfourier
  change ((∑ n ∈ frequencyWindow N,
    (reciprocalKernel n : ℂ) • fourierLp 2 n) : Lp ℂ 2 haarAddCircle) x = _
  rw [hsum]
  unfold truncatedSawtooth
  apply Finset.sum_congr rfl
  intro n hn
  rw [hsmul n]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hfourier n]

private lemma coeFn_singularSawtoothL2 :
    (singularSawtoothL2 : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
      singularMultiplierCircle :=
  memLp_singularMultiplierCircle_two.coeFn_toLp

/-- Multiplication by the finite Fourier polynomial of the singular symbol. -/
private def truncatedCircleMultiplication (N : ℕ) :
    Lp ℂ 2 (@haarAddCircle 1 (Fact.mk (by norm_num))) →L[ℂ]
      Lp ℂ 2 (@haarAddCircle 1 (Fact.mk (by norm_num))) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL haarAddCircle ∞ 2 2 (truncatedSawtoothTop N)

local notation "ℱ" => (HilbertBasis.repr unitFourierBasis)

/-- The sharp symmetric Fourier approximation of the actual reciprocal
operator. -/
def partialReciprocalOperator (N : ℕ) :
    lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2 :=
  (ℱ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (truncatedCircleMultiplication N |>.comp
      (ℱ).symm.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma partialReciprocalOperator_apply (N : ℕ)
    (a : lp (fun _ : ℤ => ℂ) 2) :
    partialReciprocalOperator N a =
      (ℱ) (truncatedCircleMultiplication N ((ℱ).symm a)) := rfl

private lemma coeFn_truncatedCircleMultiplication (N : ℕ)
    (f : Lp ℂ 2 (@haarAddCircle 1 (Fact.mk (by norm_num)))) :
    ⇑(truncatedCircleMultiplication N f) =ᵐ[haarAddCircle]
      fun x => truncatedSawtooth N x * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
      (r := (2 : ℝ≥0∞)) (truncatedSawtoothTop N) f,
    coeFn_truncatedSawtoothTop N] with x h hx
  calc
    truncatedCircleMultiplication N f x = truncatedSawtoothTop N x * f x := by
      simpa [truncatedCircleMultiplication,
        ContinuousLinearMap.holderL_apply_apply] using h
    _ = truncatedSawtooth N x * f x := congrArg (fun z => z * f x) hx

private lemma fourierCoeff_singularSawtooth (n : ℤ) :
    fourierCoeff singularMultiplierCircle n = (reciprocalKernel n : ℂ) := by
  change fourierCoeff (AddCircle.liftIoc 1 0 sawtoothBase) n = _
  rw [fourierCoeff_liftIoc_eq]
  have h := periodicKernel_singularSawtooth n
  rw [periodicKernel_singularSawtooth_eq_base] at h
  simpa only [periodicKernel, zero_add] using h

private lemma fourierCoeff_truncatedSawtooth (N : ℕ) (n : ℤ) :
    fourierCoeff (truncatedSawtooth N) n = truncatedReciprocalKernel N n := by
  calc
    fourierCoeff (truncatedSawtooth N) n =
        fourierCoeff (⇑(truncatedSawtoothL2 N)) n :=
      congrFun (fourierCoeff_congr_ae (coeFn_truncatedSawtoothL2 N).symm) n
    _ = unitFourierBasis.repr (truncatedSawtoothL2 N) n :=
      (unitFourierBasis_repr_apply _ _).symm
    _ = truncatedReciprocalKernel N n := by
      simp only [truncatedSawtoothL2, map_sum, map_smul]
      simp_rw [← unitFourierBasis_apply]
      simp only [unitFourierBasis.repr_self]
      rw [lp_sum_apply]
      change (∑ i ∈ frequencyWindow N, (reciprocalKernel i : ℂ) *
        (lp.single 2 i (1 : ℂ) : ℤ → ℂ) n) = _
      simp [truncatedReciprocalKernel, lp.single_apply, Pi.single_apply]

/-- The matrix entries of the approximation are exactly the finite-support
kernel, with no untruncated frequencies hidden in the definition. -/
theorem partialReciprocalOperator_single (N : ℕ) (n m : ℤ) :
    partialReciprocalOperator N (lp.single 2 m (1 : ℂ)) n =
      truncatedReciprocalKernel N (n - m) := by
  rw [partialReciprocalOperator_apply]
  change unitFourierBasis.repr (truncatedCircleMultiplication N
    (unitFourierBasis.repr.symm (lp.single 2 m (1 : ℂ)))) n = _
  rw [unitFourierBasis.repr_symm_single, unitFourierBasis_apply,
    unitFourierBasis_repr_apply]
  have hfun : ⇑(truncatedCircleMultiplication N (fourierLp 2 m)) =ᵐ[haarAddCircle]
      fun x => truncatedSawtooth N x * fourier m x := by
    filter_upwards [coeFn_truncatedCircleMultiplication N (fourierLp 2 m),
      coeFn_fourierLp 2 m] with x h hx
    rw [h, hx]
  calc
    fourierCoeff (⇑(truncatedCircleMultiplication N (fourierLp 2 m))) n =
        fourierCoeff (fun x => truncatedSawtooth N x * fourier m x) n :=
      congrFun (fourierCoeff_congr_ae hfun) n
    _ = fourierCoeff (truncatedSawtooth N) (n - m) := by
      unfold fourierCoeff
      apply integral_congr_ae
      filter_upwards with x
      simp only [smul_eq_mul]
      rw [show -(n - m) = -n + m by omega, fourier_add]
      ring
    _ = truncatedReciprocalKernel N (n - m) := fourierCoeff_truncatedSawtooth N (n - m)

/-- Every sharp frequency cutoff has an absolutely summable complex kernel. -/
theorem summable_truncatedReciprocalKernel (N : ℕ) :
    Summable (truncatedReciprocalKernel N) := by
  apply summable_of_ne_finset_zero (s := frequencyWindow N)
  intro n hn
  simp [truncatedReciprocalKernel, hn]

/-- The exact `ℓ¹` norm is the finite sum over the displayed frequency window. -/
theorem tsum_norm_truncatedReciprocalKernel (N : ℕ) :
    (∑' n : ℤ, ‖truncatedReciprocalKernel N n‖) =
      ∑ n ∈ frequencyWindow N, ‖(reciprocalKernel n : ℂ)‖ := by
  calc
    (∑' n : ℤ, ‖truncatedReciprocalKernel N n‖) =
        ∑ n ∈ frequencyWindow N, ‖truncatedReciprocalKernel N n‖ := by
      apply tsum_eq_sum
      intro n hn
      simp [truncatedReciprocalKernel, hn]
    _ = ∑ n ∈ frequencyWindow N, ‖(reciprocalKernel n : ℂ)‖ := by
      apply Finset.sum_congr rfl
      intro n hn
      simp [truncatedReciprocalKernel, hn]


/-- On finite support, applying the approximant is the literal finite
convolution with `truncatedReciprocalKernel`. -/
theorem partialReciprocalOperator_finiteSupportVector (N : ℕ)
    (s : Finset ℤ) (a : ℤ → ℂ) (n : ℤ) :
    partialReciprocalOperator N (finiteSupportVector s a) n =
      ∑ m ∈ s, truncatedReciprocalKernel N (n - m) * a m := by
  classical
  change lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n
    (partialReciprocalOperator N (finiteSupportVector s a)) = _
  unfold finiteSupportVector
  simp [map_sum, lp.evalCLM, partialReciprocalOperator_single, mul_comm]

private lemma inputPolynomialL2_eq_sum (s : Finset ℤ) (a : ℤ → ℂ) :
    inputPolynomialL2 s a = ∑ m ∈ s, a m • fourierLp 2 m := by
  apply Lp.ext
  filter_upwards [memLp_inputFourierPolynomial_two s a |>.coeFn_toLp,
    Lp.coeFn_fun_finsetSum s (fun m => a m • fourierLp 2 m),
    ae_all_iff.mpr (fun m => Lp.coeFn_smul (a m) (fourierLp 2 m)),
    ae_all_iff.mpr (fun m => coeFn_fourierLp 2 m)] with x hinput hsum hsmul hfourier
  change ((memLp_inputFourierPolynomial_two s a).toLp _ : Lp ℂ 2 haarAddCircle) x = _
  rw [hinput, hsum]
  unfold inputFourierPolynomial
  apply Finset.sum_congr rfl
  intro m hm
  rw [hsmul m]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hfourier m]

private lemma repr_symm_finiteSupportVector (s : Finset ℤ) (a : ℤ → ℂ) :
    (ℱ).symm (finiteSupportVector s a) = inputPolynomialL2 s a := by
  rw [inputPolynomialL2_eq_sum]
  unfold finiteSupportVector
  simp only [map_sum, map_smul, unitFourierBasis.repr_symm_single,
    unitFourierBasis_apply]

/-- Multiplication by an input polynomial, with the polynomial fixed in
`L∞` and the remaining symbol varying in `L²`. -/
private def inputPolynomialMultiplication (s : Finset ℤ) (a : ℤ → ℂ) :
    Lp ℂ 2 (@haarAddCircle 1 (Fact.mk (by norm_num))) →L[ℂ]
      Lp ℂ 2 (@haarAddCircle 1 (Fact.mk (by norm_num))) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL haarAddCircle ∞ 2 2 (inputPolynomialTop s a)

private lemma coeFn_inputPolynomialMultiplication (s : Finset ℤ) (a : ℤ → ℂ)
    (f : Lp ℂ 2 (@haarAddCircle 1 (Fact.mk (by norm_num)))) :
    ⇑(inputPolynomialMultiplication s a f) =ᵐ[haarAddCircle]
      fun x => inputFourierPolynomial s a x * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
      (r := (2 : ℝ≥0∞)) (inputPolynomialTop s a) f,
    memLp_inputFourierPolynomial_top s a |>.coeFn_toLp] with x h hx
  calc
    inputPolynomialMultiplication s a f x = inputPolynomialTop s a x * f x := by
      simpa [inputPolynomialMultiplication,
        ContinuousLinearMap.holderL_apply_apply] using h
    _ = inputFourierPolynomial s a x * f x := congrArg (fun z => z * f x) hx

private lemma truncated_sub_singular_multiplication (N : ℕ)
    (s : Finset ℤ) (a : ℤ → ℂ) :
    truncatedCircleMultiplication N ((ℱ).symm (finiteSupportVector s a)) -
        singularCircleMultiplication ((ℱ).symm (finiteSupportVector s a)) =
      inputPolynomialMultiplication s a (truncatedSawtoothL2 N - singularSawtoothL2) := by
  rw [repr_symm_finiteSupportVector]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub
      (truncatedCircleMultiplication N (inputPolynomialL2 s a))
      (singularCircleMultiplication (inputPolynomialL2 s a)),
    coeFn_truncatedCircleMultiplication N (inputPolynomialL2 s a),
    coeFn_singularCircleMultiplication (inputPolynomialL2 s a),
    coeFn_inputPolynomialMultiplication s a
      (truncatedSawtoothL2 N - singularSawtoothL2),
    Lp.coeFn_sub (truncatedSawtoothL2 N) singularSawtoothL2,
    coeFn_truncatedSawtoothL2 N, coeFn_singularSawtoothL2,
    memLp_inputFourierPolynomial_two s a |>.coeFn_toLp]
    with x hleft htrunc hsing hright hdiff htruncSym hsingSym hinput
  rw [hleft]
  simp only [Pi.sub_apply]
  rw [htrunc, hsing, hright, hdiff]
  simp only [Pi.sub_apply]
  have hinput' : inputPolynomialL2 s a x = inputFourierPolynomial s a x := hinput
  rw [htruncSym, hsingSym, hinput']
  ring

private lemma partialReciprocalOperator_sub_reciprocal (N : ℕ)
    (s : Finset ℤ) (a : ℤ → ℂ) :
    partialReciprocalOperator N (finiteSupportVector s a) -
        reciprocalOperator (finiteSupportVector s a) =
      (ℱ) (inputPolynomialMultiplication s a
        (truncatedSawtoothL2 N - singularSawtoothL2)) := by
  rw [partialReciprocalOperator_apply, reciprocalOperator_apply, ← map_sub]
  congr 1
  exact truncated_sub_singular_multiplication N s a

private lemma norm_inputPolynomialTop_le (s : Finset ℤ) (a : ℤ → ℂ) :
    ‖inputPolynomialTop s a‖ ≤ ∑ m ∈ s, ‖a m‖ := by
  have hbound : ∀ᵐ x ∂(@haarAddCircle 1 (Fact.mk (by norm_num))),
      ‖inputPolynomialTop s a x‖ ≤ ∑ m ∈ s, ‖a m‖ := by
    filter_upwards [memLp_inputFourierPolynomial_top s a |>.coeFn_toLp] with x hx
    exact (congrArg norm hx).trans_le (norm_fourierPolynomial_le s a x)
  simpa using Lp.norm_le_of_ae_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) hbound

/-- Explicit strong-approximation error on a finitely supported input.  The
second factor is the actual circle-`L²` symbol error, not an `ℓ¹` tail of `1/n`. -/
theorem norm_partialReciprocalOperator_sub_finiteSupportVector_le (N : ℕ)
    (s : Finset ℤ) (a : ℤ → ℂ) :
    ‖partialReciprocalOperator N (finiteSupportVector s a) -
        reciprocalOperator (finiteSupportVector s a)‖ ≤
      (∑ m ∈ s, ‖a m‖) * ‖truncatedSawtoothL2 N - singularSawtoothL2‖ := by
  rw [partialReciprocalOperator_sub_reciprocal, (ℱ).norm_map]
  calc
    ‖inputPolynomialMultiplication s a (truncatedSawtoothL2 N - singularSawtoothL2)‖
        ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖inputPolynomialTop s a‖ *
          ‖truncatedSawtoothL2 N - singularSawtoothL2‖ := by
      rw [inputPolynomialMultiplication, ContinuousLinearMap.holderL_apply_apply]
      exact ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * ‖inputPolynomialTop s a‖ *
          ‖truncatedSawtoothL2 N - singularSawtoothL2‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le _ _
    _ = ‖inputPolynomialTop s a‖ * ‖truncatedSawtoothL2 N - singularSawtoothL2‖ := by
      ring
    _ ≤ (∑ m ∈ s, ‖a m‖) * ‖truncatedSawtoothL2 N - singularSawtoothL2‖ :=
      mul_le_mul_of_nonneg_right (norm_inputPolynomialTop_le s a) (norm_nonneg _)

private lemma hasSum_singularSawtoothL2 :
    HasSum (fun n : ℤ => (reciprocalKernel n : ℂ) • fourierLp 2 n)
      singularSawtoothL2 := by
  have h := hasSum_fourier_series_L2 singularSawtoothL2
  have hc : ∀ n : ℤ, fourierCoeff (⇑singularSawtoothL2) n =
      (reciprocalKernel n : ℂ) := by
    intro n
    calc
      fourierCoeff (⇑singularSawtoothL2) n = fourierCoeff singularMultiplierCircle n :=
        congrFun (fourierCoeff_congr_ae coeFn_singularSawtoothL2) n
      _ = (reciprocalKernel n : ℂ) := fourierCoeff_singularSawtooth n
  simp_rw [hc] at h
  exact h

private lemma tendsto_truncatedSawtoothL2 :
    Tendsto truncatedSawtoothL2 atTop (𝓝 singularSawtoothL2) := by
  have hwindow : Tendsto frequencyWindow atTop atTop := by
    exact Finset.tendsto_Icc_neg (R := ℤ)
  change Tendsto (fun N => ∑ n ∈ frequencyWindow N,
    (reciprocalKernel n : ℂ) • fourierLp 2 n) atTop (𝓝 singularSawtoothL2)
  simpa only [Function.comp_def] using hasSum_singularSawtoothL2.comp hwindow

/-- **Dense strong approximation of the actual singular reciprocal operator.**
For each finitely supported vector, the sharp finite Fourier cutoffs converge
in `ℓ²` to the untruncated operator. -/
theorem tendsto_partialReciprocalOperator_finiteSupportVector
    (s : Finset ℤ) (a : ℤ → ℂ) :
    Tendsto (fun N => partialReciprocalOperator N (finiteSupportVector s a)) atTop
      (𝓝 (reciprocalOperator (finiteSupportVector s a))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun N => norm_nonneg _)
    (fun N => norm_partialReciprocalOperator_sub_finiteSupportVector_le N s a)
  have hdiff : Tendsto (fun N => truncatedSawtoothL2 N - singularSawtoothL2) atTop
      (𝓝 0) := by
    simpa using tendsto_truncatedSawtoothL2.sub_const singularSawtoothL2
  have hnorm : Tendsto (fun N => ‖truncatedSawtoothL2 N - singularSawtoothL2‖)
      atTop (𝓝 0) := by simpa using hdiff.norm
  simpa using (tendsto_const_nhds.mul hnorm :
    Tendsto (fun N => (∑ m ∈ s, ‖a m‖) *
      ‖truncatedSawtoothL2 N - singularSawtoothL2‖) atTop
      (𝓝 ((∑ m ∈ s, ‖a m‖) * 0)))

end

end DiscreteMikhlin.SingularApproximation
