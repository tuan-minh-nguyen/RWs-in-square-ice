import SquareIce.Probability.Whitt.PartialSums

/-!
# Finite-dimensional convergence of planar partial sums

We prove joint convergence by applying the scalar martingale CLT to every
linear combination of the two families of partial sums. By polarization we
only need the predictable variances for the two components and their sum.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace SquareIce.Whitt

open Scalar

variable {Ω Ω' I : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [Fintype I]

private noncomputable def addArray (A D : MartDiffArray P) (hF : D.𝓕 = A.𝓕) :
    MartDiffArray P where
  𝓕 := A.𝓕
  k := A.k
  d n j := A.d n j + D.d n j
  memLp n j := (A.memLp n j).add (D.memLp n j)
  adapted n j := (A.adapted n j).add (hF ▸ D.adapted n j)
  mgdiff n j := by
    refine (condExp_add ((A.memLp n j).integrable (by norm_num))
      ((D.memLp n j).integrable (by norm_num)) (A.𝓕 n j)).trans ?_
    have hd := D.mgdiff n j
    rw [hF] at hd
    filter_upwards [A.mgdiff n j, hd] with ω h₁ h₂
    rw [Pi.add_apply, h₁, h₂, Pi.zero_apply, zero_add]

private lemma tail_add_le {x y ε : ℝ} :
    (if ε < |x + y| then (x + y) ^ 2 else 0) ≤
      4 * ((if ε / 2 < |x| then x ^ 2 else 0) +
        (if ε / 2 < |y| then y ^ 2 else 0)) := by
  have h₁ : 0 ≤ (if ε / 2 < |x| then x ^ 2 else 0) := by split <;> positivity
  have h₂ : 0 ≤ (if ε / 2 < |y| then y ^ 2 else 0) := by split <;> positivity
  split
  · next h =>
    have hxy := abs_add_le x y
    rw [← sq_abs (x + y)]
    rcases le_total |x| |y| with hle | hle
    · rw [if_pos (show ε / 2 < |y| by linarith)]
      calc
        _ ≤ (2 * |y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
        _ ≤ _ := by rw [mul_pow, sq_abs]; linarith
    · rw [if_pos (show ε / 2 < |x| by linarith)]
      calc
        _ ≤ (2 * |x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
        _ ≤ _ := by rw [mul_pow, sq_abs]; linarith
  · exact mul_nonneg (by norm_num) (add_nonneg h₁ h₂)

private lemma addArray_lindeberg (A D : MartDiffArray P) (hF : D.𝓕 = A.𝓕) (hk : D.k = A.k)
    (hA : ∀ ε, 0 < ε → TendstoInMeasure P (fun n ↦ A.lindeberg n ε) atTop 0)
    (hD : ∀ ε, 0 < ε → TendstoInMeasure P (fun n ↦ D.lindeberg n ε) atTop 0) :
    ∀ ε, 0 < ε → TendstoInMeasure P (fun n ↦ (addArray A D hF).lindeberg n ε) atTop 0 := by
  intro ε hε
  let B := addArray A D hF
  have h := tendstoInMeasure_scale (tendstoInMeasure_add_const (x := 0) (y := 0)
    (hA _ (half_pos hε)) (hD _ (half_pos hε))) 4
  rw [zero_add, mul_zero] at h
  refine tendstoInMeasure_zero_of_le (fun n ↦ B.lindeberg_nonneg n ε) (fun n ↦ ?_) h
  let T (C : MartDiffArray P) (δ : ℝ) (j : ℕ) :=
    {ω | δ < |C.d n j ω|}.indicator (fun ω ↦ C.d n j ω ^ 2)
  have hi (C : MartDiffArray P) (δ : ℝ) (j) : Integrable (T C δ j) P :=
    (C.integrable_sq n j).indicator (measurableSet_lt measurable_const (C.measurable_d n j).abs)
  have hc (j) : P[T B ε j | A.𝓕 n j] ≤ᵐ[P]
      fun ω ↦ 4 * ((P[T A (ε / 2) j | A.𝓕 n j]) ω + (P[T D (ε / 2) j | A.𝓕 n j]) ω) := by
    refine EventuallyLE.trans (condExp_mono (hi B ε j)
      (((hi A (ε / 2) j).add (hi D (ε / 2) j)).const_mul 4) ?_) ?_
    · refine ae_of_all _ fun ω ↦ ?_
      simpa only [T, Set.indicator, Set.mem_ofPred_eq, B, addArray, Pi.add_apply] using
        (tail_add_le (x := A.d n j ω) (y := D.d n j ω) (ε := ε))
    · refine EventuallyLE.trans (condExp_const_mul _ _).le ?_
      filter_upwards [condExp_add (hi A (ε / 2) j) (hi D (ε / 2) j) (A.𝓕 n j)] with ω he
      rw [he, Pi.add_apply]
  filter_upwards [ae_all_iff.mpr hc] with ω hω
  simp only [MartDiffArray.lindeberg, hF, hk, addArray, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ hω j

/-- The polarisation identity for one conditional second moment. -/
private lemma condVar_polarization (A D : MartDiffArray P) (hF : D.𝓕 = A.𝓕)
    (a d : ℕ → ℕ → ℝ) (n j : ℕ) :
    (addArray (scaleArray A a) (scaleArray D d) hF).condVar n j =ᵐ[P]
      (fun ω ↦ (scaleArray A a).condVar n j ω + (scaleArray D d).condVar n j ω +
        (a n j * d n j) * ((addArray A D hF).condVar n j ω -
          (A.condVar n j ω + D.condVar n j ω))) := by
  let X (C : MartDiffArray P) (ω : Ω) := C.d n j ω ^ 2
  let B := scaleArray A a
  let E := scaleArray D d
  let S := addArray A D hF
  let Z := X S - (X A + X D)
  let m' := A.𝓕 n j
  have hi (C) : Integrable (X C) P := MartDiffArray.integrable_sq C n j
  have hZ : Integrable Z P := (hi S).sub ((hi A).add (hi D))
  have he : X (addArray B E hF) =
      (X B + X E) + (fun ω ↦ a n j * d n j * Z ω) := by
    funext ω
    simp only [X, Z, B, E, S, addArray, scaleArray, Pi.add_apply, Pi.sub_apply]
    ring
  have hc (C : MartDiffArray P) (heq : C.𝓕 = A.𝓕) :
      C.condVar n j = P[X C | m'] := by
    unfold MartDiffArray.condVar
    rw [heq]
  rw [hc (addArray B E hF) rfl, hc (scaleArray A a) rfl, hc (scaleArray D d) hF, hc S rfl, hc A rfl, hc D hF, he]
  filter_upwards [condExp_add ((hi B).add (hi E)) (hZ.const_mul (a n j * d n j)) m',
    condExp_add (hi B) (hi E) m', condExp_const_mul (m := m') (a n j * d n j) Z,
    condExp_sub (hi S) ((hi A).add (hi D)) m', condExp_add (hi A) (hi D) m']
    with ω h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃]
  unfold Z
  rw [h₄, Pi.sub_apply, h₅, Pi.add_apply]

private lemma tendstoInMeasure_weight_product (k : ℕ → ℕ) (t : I → Set.Icc (0 : ℝ) 1)
    (c d : I → ℝ) (U : ℕ → ℕ → Ω → ℝ)
    (hu : ∀ x ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P
      (fun n ω ↦ ∑ j ∈ Finset.range ⌊(k n : ℝ) * x⌋₊, U n j ω) atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ω ↦ ∑ j ∈ Finset.range (k n),
      weight t c (k n) j * weight t d (k n) j * U n j ω) atTop (fun _ ↦ 0) := by
  have hp (i l : I) := tendstoInMeasure_scale (hu (min (t i).1 (t l).1)
    ⟨le_min (t i).2.1 (t l).2.1, (min_le_left _ _).trans (t i).2.2⟩) (c i * d l)
  have h := tendstoInMeasure_finiteSum fun i ↦ tendstoInMeasure_finiteSum (hp i)
  simp only [mul_zero, Finset.sum_const_zero] at h
  exact h.congr_left fun n ↦ ae_of_all _ fun ω ↦
    (sum_weight_mul t c d (k n) (fun j ↦ U n j ω)).symm

private lemma tendstoInMeasure_planar_variance (A D : MartDiffArray P)
    (t : I → Set.Icc (0 : ℝ) 1) (c d : I → ℝ) (hF : D.𝓕 = A.𝓕) (hk : D.k = A.k)
    (hA : ∀ x ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P
      (fun n ↦ A.partialVar n ⌊(A.k n : ℝ) * x⌋₊) atTop (fun _ ↦ x))
    (hD : ∀ x ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P
      (fun n ↦ D.partialVar n ⌊(D.k n : ℝ) * x⌋₊) atTop (fun _ ↦ x))
    (hAD : ∀ x ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P
      (fun n ↦ (addArray A D hF).partialVar n ⌊(A.k n : ℝ) * x⌋₊) atTop (fun _ ↦ 2 * x)) :
    TendstoInMeasure P (addArray (scaleArray A (fun n ↦ weight t c (A.k n)))
      (scaleArray D (fun n ↦ weight t d (D.k n))) hF).predVar atTop
      (fun _ ↦ (∑ i, ∑ j, c i * c j * min (t i).1 (t j).1) +
        (∑ i, ∑ j, d i * d j * min (t i).1 (t j).1)) := by
  let U n j ω := (addArray A D hF).condVar n j ω - (A.condVar n j ω + D.condVar n j ω)
  have ha := tendstoInMeasure_weighted_variance A t c hA
  have hd := tendstoInMeasure_weighted_variance D t d hD
  have hu := tendstoInMeasure_weight_product (P := P) A.k t c d U (by
    intro x hx
    have hf := tendstoInMeasure_scale (tendstoInMeasure_add_const (hA x hx) (hD x hx)) (-1)
    have hh := tendstoInMeasure_add_const (hAD x hx) hf
    rw [show 2 * x + -1 * (x + x) = 0 by ring] at hh
    simp only [MartDiffArray.partialVar, hk, neg_one_mul] at hh
    simp only [U, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [sub_eq_add_neg]
    exact hh)
  have h := tendstoInMeasure_add_const (tendstoInMeasure_add_const ha hd) hu
  rw [add_zero] at h
  refine h.congr_left fun n ↦ ?_
  let a n := weight t c (A.k n)
  let b n := weight t d (D.k n)
  have hh := condVar_polarization A D hF a b n
  filter_upwards [ae_all_iff.mpr hh] with ω hω
  simp only [a, b, MartDiffArray.predVar, addArray, scaleArray, hk,
    ← Finset.sum_add_distrib] at hω ⊢
  exact Finset.sum_congr rfl fun j _ ↦ (hω j).symm

/-- On a common filtration, convergence of the predictable quadratic variations
of the two partial sums and their sum, together with the two scalar Lindeberg
conditions, suffices for joint convergence to two independent Brownian motions
at any finite set of times. -/
theorem tendstoInDistribution_planarPartialSums [IsProbabilityMeasure Q]
    (A D : MartDiffArray P) (t : I → Set.Icc (0 : ℝ) 1)
    (hF : D.𝓕 = A.𝓕) (hk : D.k = A.k)
    (hA : ∀ x ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P
      (fun n ω ↦ ∑ j ∈ Finset.range ⌊(A.k n : ℝ) * x⌋₊, A.condVar n j ω) atTop (fun _ ↦ x))
    (hD : ∀ x ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P
      (fun n ω ↦ ∑ j ∈ Finset.range ⌊(D.k n : ℝ) * x⌋₊, D.condVar n j ω) atTop (fun _ ↦ x))
    (hAD : ∀ x ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P
      (fun n ω ↦ ∑ j ∈ Finset.range ⌊(A.k n : ℝ) * x⌋₊,
        (P[fun z ↦ (A.d n j z + D.d n j z) ^ 2 | A.𝓕 n j]) ω) atTop (fun _ ↦ 2 * x))
    (hLA : ∀ ε, 0 < ε → TendstoInMeasure P (fun n ↦ A.lindeberg n ε) atTop 0)
    (hLD : ∀ ε, 0 < ε → TendstoInMeasure P (fun n ↦ D.lindeberg n ε) atTop 0)
    {Y : Fin 2 × I → Ω' → ℝ} (hG : IsGaussianProcess Y Q) (h0 : ∀ i, Q[Y i] = 0)
    (hcov : ∀ i j, cov[Y i, Y j; Q] =
      if i.1 = j.1 then min (t i.2).val (t j.2).val else 0) :
    TendstoInDistribution
      (fun n ω (i : Fin 2 × I) ↦ if i.1 = 0 then
        ∑ j ∈ Finset.range ⌊(A.k n : ℝ) * (t i.2).1⌋₊, A.d n j ω
      else ∑ j ∈ Finset.range ⌊(D.k n : ℝ) * (t i.2).1⌋₊, D.d n j ω)
      atTop (fun ω i ↦ Y i ω) (fun _ ↦ P) Q := by
  refine tendstoInDistribution_of_gaussian_linear_combinations hG h0 fun c ↦ ?_
  let a n := weight t (fun i ↦ c (0, i)) (A.k n)
  let b n := weight t (fun i ↦ c (1, i)) (D.k n)
  let B := addArray (scaleArray A a) (scaleArray D b) hF
  have hr : (fun n ω ↦ ∑ i : Fin 2 × I, c i * (if i.1 = 0 then
      ∑ j ∈ Finset.range ⌊(A.k n : ℝ) * (t i.2).1⌋₊, A.d n j ω
    else ∑ j ∈ Finset.range ⌊(D.k n : ℝ) * (t i.2).1⌋₊, D.d n j ω)) = B.rowSum := by
    funext n ω
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte, one_ne_zero,
      MartDiffArray.rowSum, B, addArray, scaleArray, Pi.add_apply, Finset.sum_add_distrib]
    have hx := sum_weight_full t (fun i ↦ c (0, i)) (A.k n) (fun j ↦ A.d n j ω)
    have hy := sum_weight_full t (fun i ↦ c (1, i)) (D.k n) (fun j ↦ D.d n j ω)
    rw [← hx, ← hy]
    simp only [a, b, hk]
  rw [hr]
  have hv := (gaussian_linear_combination hG h0 c).1
  simp only [hcov, Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte, one_ne_zero,
    zero_ne_one, mul_zero, Finset.sum_const_zero, zero_add, add_zero] at hv ⊢
  refine B.mart_clt hv ⟨measurable_id.aemeasurable, Measure.map_id⟩ ?_ ?_
  · exact tendstoInMeasure_planar_variance A D t (fun i ↦ c (0, i)) (fun i ↦ c (1, i))
      hF hk hA hD hAD
  · exact addArray_lindeberg (scaleArray A a) (scaleArray D b) hF hk
      (scaleArray_weight_lindeberg A t (fun i ↦ c (0, i)) hLA)
      (scaleArray_weight_lindeberg D t (fun i ↦ c (1, i)) hLD)

end SquareIce.Whitt
