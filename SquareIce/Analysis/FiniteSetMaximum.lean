import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Order.Lattice

/-! # Moments of maxima over finite sets -/

open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3FiniteSetMaximum

noncomputable section

/-- Maximum of the squared values at a nonempty finite set. -/
def finiteSetMaxSq {α ι : Type*} (V : Finset ι) (hV : V.Nonempty)
    (X : ι → α → ℝ) (ω : α) : ℝ :=
  V.sup' hV (fun x => X x ω ^ 2)

lemma finiteSetMaxSq_nonneg {α ι : Type*} (V : Finset ι) (hV : V.Nonempty)
    (X : ι → α → ℝ) (ω : α) :
    0 ≤ finiteSetMaxSq V hV X ω := by
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_eq_sup' hV (fun x => X x ω ^ 2)
  unfold finiteSetMaxSq
  rw [hx]
  exact sq_nonneg _

lemma finiteSetMaxSq_pow_le_sum {α ι : Type*} (V : Finset ι) (hV : V.Nonempty)
    (X : ι → α → ℝ) (ω : α) (k : ℕ) :
    finiteSetMaxSq V hV X ω ^ k ≤ ∑ x ∈ V, X x ω ^ (2*k) := by
  classical
  obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup' hV (fun x => X x ω ^ 2)
  unfold finiteSetMaxSq
  rw [he,← pow_mul]
  exact Finset.single_le_sum (fun y _ => Even.pow_nonneg ⟨k,by omega⟩ (X y ω)) hx

/-- General moment estimate for arbitrary correlated finite families. -/
theorem integral_finiteSetMaxSq_pow_le {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (V : Finset ι) (hV : V.Nonempty) (X : ι → α → ℝ)
    (hmeas : ∀ x ∈ V, Measurable (X x))
    (hint : ∀ x ∈ V, ∀ p : ℕ, Integrable (fun ω => X x ω ^ (2*p)) μ)
    {k p : ℕ} (hkp : k ≤ p) {A K : ℝ} (hA : 0 ≤ A) (hK : 0 < K)
    (hcard : (V.card:ℝ) ≤ 4^p)
    (hmom : ∀ x ∈ V, (∫ ω, X x ω ^ (2*p) ∂μ) ≤ A*K^p) :
    (∫ ω, finiteSetMaxSq V hV X ω ^ k ∂μ) ≤ (1+A)*(4*K)^k := by
  classical
  let H := finiteSetMaxSq V hV X
  let T := 4*K
  have hT : 0 < T := by dsimp [T]; positivity
  have hH (ω : α) : 0 ≤ H ω := finiteSetMaxSq_nonneg V hV X ω
  have hmeasH : Measurable H := by
    have h : Measurable (V.sup' hV (fun x => fun ω => X x ω ^ 2)) := by
      apply Finset.measurable_sup'
      intro x hx
      exact (hmeas x hx).pow_const _
    convert h using 1
    ext ω
    simp only [H,finiteSetMaxSq,Finset.sup'_apply]
  have hsum (n : ℕ) : Integrable (fun ω => ∑ x ∈ V, X x ω ^ (2*n)) μ :=
    integrable_finsetSum V (fun x hx => hint x hx n)
  have hHpow (n : ℕ) : Integrable (fun ω => H ω ^ n) μ := by
    apply (hsum n).mono' (hmeasH.pow_const _).aestronglyMeasurable
    exact ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hH ω) _)]
      exact finiteSetMaxSq_pow_le_sum V hV X ω n)
  have hh : (∫ ω, H ω ^ p ∂μ) ≤ A*T^p := by
    calc
      _ ≤ ∫ ω, ∑ x ∈ V, X x ω ^ (2*p) ∂μ :=
        integral_mono (hHpow p) (hsum p) (fun ω => finiteSetMaxSq_pow_le_sum V hV X ω p)
      _ = ∑ x ∈ V, ∫ ω, X x ω ^ (2*p) ∂μ := by
        rw [integral_finsetSum]
        exact fun x hx => hint x hx p
      _ ≤ ∑ _x ∈ V, A*K^p := Finset.sum_le_sum hmom
      _ = (V.card:ℝ)*(A*K^p) := by simp
      _ ≤ (4:ℝ)^p*(A*K^p) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A*T^p := by dsimp [T]; rw [mul_pow]; ring
  have hpoint (ω : α) : H ω ^ k ≤ T^k*(1+(H ω/T)^p) := by
    have hnon : 0 ≤ H ω/T := div_nonneg (hH ω) hT.le
    have he : (H ω/T)^k ≤ 1+(H ω/T)^p := by
      by_cases hc : H ω/T ≤ 1
      · have h := pow_le_pow_left₀ hnon hc k
        rw [one_pow] at h
        linarith [pow_nonneg hnon p]
      · have h := pow_le_pow_right₀ (le_of_lt (lt_of_not_ge hc)) hkp
        linarith
    calc
      _ = T^k*(H ω/T)^k := by rw [div_pow]; field_simp [hT.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have hI : Integrable (fun ω => (H ω/T)^p) μ := by
    simp_rw [div_pow]
    exact (hHpow p).div_const _
  have hn : (∫ ω, (H ω/T)^p ∂μ) ≤ A := by
    simp_rw [div_pow]
    rw [integral_div]
    exact (div_le_iff₀ (pow_pos hT _)).mpr hh
  calc
    _ ≤ ∫ ω, T^k*(1+(H ω/T)^p) ∂μ :=
      integral_mono (hHpow k) (((integrable_const (1:ℝ)).add hI).const_mul _) hpoint
    _ = T^k*(1+∫ ω, (H ω/T)^p ∂μ) := by
      rw [integral_const_mul,integral_add (integrable_const _) hI]
      simp
    _ ≤ T^k*(1+A) := mul_le_mul_of_nonneg_left (add_le_add_right hn 1) (by positivity)
    _ = _ := by dsimp [T]; ring

/-- The high moment order needed to absorb the finite-set cardinality is
at most k+1+log_2(2+card V). -/
theorem exists_finiteSetMomentOrder {ι : Type*} (V : Finset ι) (k : ℕ)
    (hk : 1 ≤ k) :
    ∃ p : ℕ, k ≤ p ∧ 1 ≤ p ∧ (V.card:ℝ) ≤ 4^p ∧
      (p:ℝ) ≤ (k:ℝ)+1+Real.logb 2 (2+(V.card:ℝ)) := by
  let x : ℝ := 2+(V.card:ℝ)
  let n := ⌈Real.logb 2 x⌉₊
  let p := k+n
  have hx : 1 ≤ x := by
    dsimp [x]
    have : 0 ≤ (V.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
  have hn : x ≤ (2:ℝ)^n := by
    calc
      x = (2:ℝ)^Real.logb 2 x := by rw [Real.rpow_logb (by norm_num) (by norm_num) hx0]
      _ ≤ (2:ℝ)^(n:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2:ℝ)^n := Real.rpow_natCast _ _
  have hnp : n ≤ p := by dsimp [p]; omega
  have h2 : (2:ℝ)^n ≤ 4^p :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hnp).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ)≤4) p)
  refine ⟨p,by dsimp [p]; omega,by dsimp [p]; omega,?_,?_⟩
  · exact (show (V.card:ℝ)≤x by dsimp [x]; linarith).trans (hn.trans h2)
  · have hc := (Nat.ceil_lt_add_one hlog).le
    dsimp only [p,n]
    push_cast
    linarith

/-- Uniform factorial bounds on the individual moments give logarithmic
dependence on the number of points in the maximum. -/
theorem integral_finiteSetMaxSq_pow_le_of_factorial {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (V : Finset ι) (hV : V.Nonempty)
    (X : ι → α → ℝ) (hmeas : ∀ x ∈ V, Measurable (X x))
    (hint : ∀ x ∈ V, ∀ p : ℕ, Integrable (fun ω => X x ω ^ (2 * p)) μ)
    {k : ℕ} (hk : 1 ≤ k) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hmom : ∀ x ∈ V, ∀ p : ℕ, 1 ≤ p →
      (∫ ω, X x ω ^ (2 * p) ∂μ) ≤ A * B ^ p * ((2 * p).factorial : ℝ)) :
    (∫ ω, finiteSetMaxSq V hV X ω ^ k ∂μ) ≤
      (1 + A) * (16 * B) ^ k * ((k : ℝ) + 1 + Real.logb 2 (2 + (V.card : ℝ))) ^ (2 * k) := by
  obtain ⟨p, hkp, hp, hcard, hpmax⟩ := exists_finiteSetMomentOrder V k hk
  let K := B * (2 * (p : ℝ)) ^ 2
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp
  have hK : 0 < K := by dsimp [K]; positivity
  have hpoint (x : ι) (hx : x ∈ V) : (∫ ω, X x ω ^ (2 * p) ∂μ) ≤ A * K ^ p := by
    have hfac : ((2 * p).factorial : ℝ) ≤ (2 * (p : ℝ)) ^ (2 * p) := by
      exact_mod_cast Nat.factorial_le_pow (2 * p)
    calc
      _ ≤ A * B ^ p * ((2 * p).factorial : ℝ) := hmom x hx p hp
      _ ≤ A * B ^ p * (2 * (p : ℝ)) ^ (2 * p) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = _ := by
        dsimp only [K]
        rw [pow_mul (2 * (p : ℝ)) 2 p, mul_pow B]
        ring
  calc
    _ ≤ (1 + A) * (4 * K) ^ k :=
      integral_finiteSetMaxSq_pow_le μ V hV X hmeas hint hkp hA hK hcard hpoint
    _ = (1 + A) * (16 * B) ^ k * (p : ℝ) ^ (2 * k) := by
      have he : 4 * K = (16 * B) * (p : ℝ) ^ 2 := by dsimp [K]; ring
      rw [he, mul_pow, ← pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp₀.le hpmax _) (by positivity)

/-- On a finite nonempty index type the supremum norm gives the same
maximum. -/
theorem finiteSetMaxSq_univ_eq_norm_sq {α ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → α → ℝ) (ω : α) :
    finiteSetMaxSq Finset.univ Finset.univ_nonempty X ω = ‖fun i => X i ω‖ ^ 2 := by
  let f (i : ι) := X i ω
  change Finset.sup' _ _ (fun i => f i ^ 2) = ‖f‖ ^ 2
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg (f i)) (norm_le_pi_norm f i) 2
  · let C := Finset.sup' Finset.univ Finset.univ_nonempty (fun i => f i ^ 2)
    have hC : 0 ≤ C := finiteSetMaxSq_nonneg Finset.univ Finset.univ_nonempty X ω
    change ‖f‖ ^ 2 ≤ C
    have hnorm : ‖f‖ ≤ Real.sqrt C := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      intro i
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
      simpa only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hC] using
        (Finset.le_sup' (fun j => f j ^ 2) (Finset.mem_univ i) : f i ^ 2 ≤ C)
    simpa only [Real.sq_sqrt hC] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

end
end SquareIce.ComponentBandBridge.O3FiniteSetMaximum
