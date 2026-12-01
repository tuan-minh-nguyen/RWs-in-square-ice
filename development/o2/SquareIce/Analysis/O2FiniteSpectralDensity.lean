import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Finite covariance Fourier inversion (celdensity)

Use the actual normalized Haar measure on the unit torus. The frequency
index is a function Fin 2 → ℤ. A positive finite spectral measure is an
explicit input to the inversion theorem; no spectral existence theorem is
assumed to have been formalized here. The density and its bound are
identified against every continuous test function, not only characters.
Pending elaboration and audit.
-/

open scoped BigOperators InnerProduct ComplexConjugate ENNReal
open MeasureTheory Set Filter UnitAddTorus
open Classical

namespace SquareIce.Analysis.O2FiniteSpectralDensity

noncomputable section

-- Match the local normalization in Mathlib.Analysis.Fourier.AddCircleMulti.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


abbrev Torus := UnitAddTorus (Fin 2)
abbrev Frequency := Fin 2 → ℤ

/-- The finite Fourier polynomial with the covariance convention
∫ exp(+2πi z·θ) dν(θ) = c(z). -/
def covariancePolynomial (s : Finset Frequency) (c : Frequency → ℂ) :
    C(Torus, ℂ) :=
  ∑ z ∈ s, c z • mFourier (-z)

theorem norm_covariancePolynomial_le (s : Finset Frequency)
    (c : Frequency → ℂ) (B : ℝ) (hc : ∀ z ∈ s, ‖c z‖ ≤ B) :
    ‖covariancePolynomial s c‖ ≤ (s.card : ℝ) * B := by
  unfold covariancePolynomial
  calc
    _ ≤ ∑ z ∈ s, ‖c z • mFourier (-z)‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ s, B := by
      apply Finset.sum_le_sum
      intro z hz
      rw [norm_smul, mFourier_norm, mul_one]
      exact hc z hz
    _ = _ := by simp [nsmul_eq_mul]

/-- Orthogonality with precisely the sign used by the covariance polynomial. -/
theorem integral_character_product (m n : Frequency) :
    (∫ x : Torus, mFourier m x * mFourier (-n) x) =
      if n = m then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp
    (orthonormal_mFourier (d := Fin 2))) n m
  simpa only [ContinuousMap.inner_toLp, ← mFourier_neg, mul_comm] using h

private theorem integrable_continuous (μ : Measure Torus) [IsFiniteMeasure μ]
    (f : C(Torus, ℂ)) : Integrable f μ := by
  apply Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
  exact ae_of_all _ (ContinuousMap.norm_coe_le_norm f)

/-- The finite polynomial has exactly the prescribed Fourier moments,
including the zero coefficients outside the specified support. -/
theorem integral_character_covariancePolynomial
    (s : Finset Frequency) (c : Frequency → ℂ) (m : Frequency) :
    (∫ x : Torus, mFourier m x * covariancePolynomial s c x) =
      if m ∈ s then c m else 0 := by
  classical
  simp only [covariancePolynomial, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum s]
  · calc
      _ = ∑ z ∈ s, c z * (if z = m then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro z hz
        have he : (fun x : Torus => mFourier m x * (c z * mFourier (-z) x)) =
            fun x => c z * (mFourier m x * mFourier (-z) x) := by
          funext x
          ring
        rw [he, integral_const_mul, integral_character_product]
      _ = _ := by simp [Finset.sum_ite_eq', mul_ite]
  · intro z hz
    exact integrable_continuous volume (mFourier m * (c z • mFourier (-z)))

/-- Integration against a continuous weight is a bounded complex linear
functional on continuous functions of the torus. -/
def weightedIntegral (μ : Measure Torus) [IsFiniteMeasure μ]
    (g : C(Torus, ℂ)) : C(Torus, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x * g x ∂μ
      map_add' := by
        intro f h
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (integrable_continuous μ (f * g))
          (integrable_continuous μ (h * g))
      map_smul' := by
        intro a f
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact integral_const_mul a _ }
    (‖g‖ * μ.real Set.univ) (by
      intro f
      change ‖∫ x, f x * g x ∂μ‖ ≤ _
      calc
        _ ≤ (‖f‖ * ‖g‖) * μ.real Set.univ := by
          apply norm_integral_le_of_norm_le_const
          exact ae_of_all _ fun x => by
            rw [norm_mul]
            exact mul_le_mul (ContinuousMap.norm_coe_le_norm f x)
              (ContinuousMap.norm_coe_le_norm g x) (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring)

@[simp] theorem weightedIntegral_apply (μ : Measure Torus) [IsFiniteMeasure μ]
    (g f : C(Torus, ℂ)) :
    weightedIntegral μ g f = ∫ x, f x * g x ∂μ := rfl

/-- Equality on the characters determines the continuous linear functional
by the pinned Mathlib Stone-Weierstrass theorem. -/
theorem continuousLinearMap_eq_of_character_eq
    (L M : C(Torus, ℂ) →L[ℂ] ℂ)
    (h : ∀ z : Frequency, L (mFourier z) = M (mFourier z)) :
    L = M := by
  let S : Submodule ℂ C(Torus, ℂ) := Submodule.span ℂ (Set.range mFourier)
  have hs : ∀ f ∈ S, L f = M f := by
    intro f hf
    change f ∈ Submodule.span ℂ (Set.range mFourier) at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, rfl⟩ := hx
      exact h z
    | zero => simp
    | add x y hx hy h₁ h₂ => simp only [map_add, h₁, h₂]
    | smul a x hx h₁ => simp only [map_smul, h₁]
  have hd : S.topologicalClosure = ⊤ := span_mFourier_closure_eq_top
  have hclosed : IsClosed {f : C(Torus, ℂ) | L f = M f} :=
    isClosed_eq L.continuous M.continuous
  have hsub : closure (S : Set C(Torus, ℂ)) ⊆ {f | L f = M f} :=
    closure_minimal hs hclosed
  ext f
  apply hsub
  change f ∈ S.topologicalClosure
  rw [hd]
  exact Submodule.mem_top

/-- Finite-support spectral inversion against every continuous function,
assuming only the defining Fourier moments of the positive spectral
measure. The volume here has total mass one. -/
theorem integral_eq_covariancePolynomial (ν : Measure Torus) [IsFiniteMeasure ν]
    (s : Finset Frequency) (c : Frequency → ℂ)
    (hzero : ∀ z ∉ s, c z = 0)
    (hν : ∀ z : Frequency, (∫ x, mFourier z x ∂ν) = c z)
    (f : C(Torus, ℂ)) :
    (∫ x, f x ∂ν) = ∫ x, f x * covariancePolynomial s c x := by
  have he : weightedIntegral ν 1 = weightedIntegral volume (covariancePolynomial s c) := by
    apply continuousLinearMap_eq_of_character_eq
    intro z
    simp only [weightedIntegral_apply, ContinuousMap.one_apply, mul_one,
      integral_character_covariancePolynomial, hν]
    by_cases hz : z ∈ s
    · simp [hz]
    · simp [hz, hzero z hz]
  have h := congrArg (fun L : C(Torus, ℂ) →L[ℂ] ℂ => L f) he
  simpa only [weightedIntegral_apply, ContinuousMap.one_apply, mul_one] using h

/-- The real part of the Fourier polynomial is nonnegative almost
everywhere under normalized Haar measure. Positivity follows by testing
with its continuous negative part, not by a termwise covariance sign. -/
theorem ae_nonneg_covariancePolynomial (ν : Measure Torus) [IsFiniteMeasure ν]
    (s : Finset Frequency) (c : Frequency → ℂ)
    (hzero : ∀ z ∉ s, c z = 0)
    (hν : ∀ z : Frequency, (∫ x, mFourier z x ∂ν) = c z) :
    ∀ᵐ x ∂(volume : Measure Torus), 0 ≤ (covariancePolynomial s c x).re := by
  let P := covariancePolynomial s c
  let g : Torus → ℝ := fun x => max (- (P x).re) 0
  have hg : Continuous g := (Complex.continuous_re.comp P.continuous).neg.max continuous_const
  let f : C(Torus, ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp hg⟩
  have h := integral_eq_covariancePolynomial ν s c hzero hν f
  have hre := congrArg (RCLike.re : ℂ → ℝ) h
  change RCLike.re (∫ x, f x ∂ν) =
    RCLike.re (∫ x, f x * P x) at hre
  rw [← integral_re (integrable_continuous ν f),
    ← integral_re (integrable_continuous volume (f * P))] at hre
  have hleft (x : Torus) : RCLike.re (f x) = g x := rfl
  have hright (x : Torus) : RCLike.re (f x * P x) = g x * (P x).re := by
    change ((g x : ℂ) * P x).re = _
    simp [Complex.mul_re]
  simp_rw [hleft,hright] at hre
  have hpoint (x : Torus) : g x * (P x).re = -(g x ^ 2) := by
    dsimp [g]
    by_cases hx : 0 ≤ (P x).re
    · rw [max_eq_right (by linarith : -(P x).re ≤ 0)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ -(P x).re)]
      ring
  simp_rw [hpoint] at hre
  rw [integral_neg] at hre
  have hn : 0 ≤ ∫ x, g x ∂ν := integral_nonneg (fun x => le_max_right _ _)
  have hn' : 0 ≤ ∫ x, g x ^ 2 := integral_nonneg (fun x => sq_nonneg _)
  have hz : (∫ x, g x ^ 2) = 0 := by linarith
  have hint : Integrable (fun x => g x ^ 2) (volume : Measure Torus) := by
    apply Integrable.of_bound (hg.pow 2).aestronglyMeasurable (‖P‖ ^ 2)
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (le_max_right _ _) _ _
      apply max_le
      · exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
          (ContinuousMap.norm_coe_le_norm P x))
      · exact norm_nonneg _
  have ha := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x => sq_nonneg (g x)) hint).mp hz
  filter_upwards [ha] with x hx
  have hgx : g x = 0 := by
    change g x ^ 2 = 0 at hx
    nlinarith
  change 0 ≤ (P x).re
  have hb : -(P x).re ≤ g x := le_max_left _ _
  linarith

/-- The density bound holds on the entire torus, with its exact finite
support cardinality. -/
theorem re_covariancePolynomial_le (s : Finset Frequency)
    (c : Frequency → ℂ) (B : ℝ) (hc : ∀ z ∈ s, ‖c z‖ ≤ B)
    (x : Torus) :
    (covariancePolynomial s c x).re ≤ (s.card : ℝ) * B := by
  calc
    _ ≤ |(covariancePolynomial s c x).re| := le_abs_self _
    _ ≤ ‖covariancePolynomial s c x‖ := Complex.abs_re_le_norm _
    _ ≤ ‖covariancePolynomial s c‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ _ := norm_covariancePolynomial_le s c B hc

end

end SquareIce.Analysis.O2FiniteSpectralDensity
