import SquareIce.Analysis.O2FiniteSpectralDensity
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Spectral measure existence for finitely supported positive-definite coefficients

We do not assume the multidimensional Herglotz theorem. The Fourier
polynomial is nonnegative by positivity on trigonometric polynomials,
density in continuous functions, and a continuous negative-part test.
Its positive part with respect to normalized Haar measure is therefore
the required finite spectral measure. Pending elaboration and audit.
-/

open scoped BigOperators InnerProduct ComplexConjugate ENNReal NNReal
open MeasureTheory Set UnitAddTorus RCLike
open Classical

namespace SquareIce.Analysis.O2SpectralExistence

open SquareIce.Analysis.O2FiniteSpectralDensity

noncomputable section

-- Match the local normalization in Mathlib.Analysis.Fourier.AddCircleMulti.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


/-- Positive definiteness of the covariance sequence, in its finite
quadratic form definition. -/
def PositiveCovariance (c : Frequency → ℂ) : Prop :=
  ∀ (t : Finset Frequency) (a : Frequency → ℂ),
    0 ≤ re (∑ u ∈ t, ∑ v ∈ t, conj (a u) * a v * c (v-u))

private lemma integrable_continuous (f : C(Torus, ℂ)) : Integrable f volume := by
  apply Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
  exact ae_of_all _ (ContinuousMap.norm_coe_le_norm f)

/-- A Hermitian finite covariance sequence has a real Fourier polynomial. -/
theorem covariancePolynomial_real (s : Finset Frequency) (c : Frequency → ℂ)
    (hs : s.image Neg.neg = s) (hc : ∀ z, c (-z) = conj (c z))
    (x : Torus) :
    ((covariancePolynomial s c x).re : ℂ) = covariancePolynomial s c x := by
  apply (RCLike.conj_eq_iff_re).mp
  simp only [covariancePolynomial,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul,map_sum,map_mul,← mFourier_neg,neg_neg]
  calc
    _ = ∑ z ∈ s, c (-z) * mFourier (-(-z)) x := by
      simp only [hc,neg_neg]
    _ = ∑ z ∈ s.image Neg.neg, c z * mFourier (-z) x := by
      change _ = ∑ z ∈ s.image (⇑(Equiv.neg Frequency)), c z * mFourier (-z) x
      rw [Finset.sum_image (Equiv.neg Frequency).injective.injOn]
      rfl
    _ = _ := by rw [hs]

/-- Positivity against any squared modulus of a finite trigonometric
polynomial follows directly from the covariance quadratic form. -/
theorem weightedIntegral_star_mul_nonneg_trig
    (s : Finset Frequency) (c : Frequency → ℂ)
    (hzero : ∀ z ∉ s, c z = 0) (hpos : PositiveCovariance c)
    (t : Finset Frequency) (a : Frequency → ℂ) :
    let P := covariancePolynomial s c
    let f : C(Torus, ℂ) := ∑ z ∈ t, a z • mFourier z
    0 ≤ re (weightedIntegral volume P (star f * f)) := by
  dsimp only
  let L := weightedIntegral volume (covariancePolynomial s c)
  let f : C(Torus, ℂ) := ∑ z ∈ t, a z • mFourier z
  have hL (z : Frequency) : L (mFourier z) = c z := by
    change weightedIntegral volume (covariancePolynomial s c) (mFourier z) = c z
    rw [weightedIntegral_apply,integral_character_covariancePolynomial]
    by_cases hz : z ∈ s
    · simp [hz]
    · simp [hz,hzero z hz]
  have he : star f * f =
      ∑ u ∈ t, ∑ v ∈ t, (conj (a u) * a v) • mFourier (v-u) := by
    ext x
    simp only [f,ContinuousMap.mul_apply,ContinuousMap.star_apply,
      Complex.star_def,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      smul_eq_mul,map_sum,map_mul,← mFourier_neg]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [sub_eq_add_neg,mFourier_add]
    ring
  change 0 ≤ re (L (star f * f))
  rw [he]
  simp only [map_sum,map_smul,hL,smul_eq_mul]
  simpa only [map_sum] using hpos t a

/-- Extend the preceding positivity from finite trigonometric polynomials
to all continuous functions by Stone-Weierstrass. -/
theorem weightedIntegral_star_mul_nonneg
    (s : Finset Frequency) (c : Frequency → ℂ)
    (hzero : ∀ z ∉ s, c z = 0) (hpos : PositiveCovariance c)
    (f : C(Torus, ℂ)) :
    0 ≤ re (weightedIntegral volume (covariancePolynomial s c) (star f * f)) := by
  let P := covariancePolynomial s c
  let L := weightedIntegral volume P
  let S : Submodule ℂ C(Torus, ℂ) := Submodule.span ℂ (Set.range mFourier)
  let E : Set C(Torus, ℂ) := {g | 0 ≤ re (L (star g * g))}
  have hc : IsClosed E := by
    apply isClosed_le continuous_const
    exact (Complex.continuous_re.comp L.continuous).comp
      (continuous_star.mul continuous_id)
  have hs : (S : Set C(Torus, ℂ)) ⊆ E := by
    intro g hg
    change g ∈ Submodule.span ℂ (Set.range mFourier) at hg
    obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
    have he : g = ∑ z ∈ a.support, a z • mFourier z := ha.symm
    change 0 ≤ re (L (star g * g))
    rw [he]
    exact weightedIntegral_star_mul_nonneg_trig s c hzero hpos a.support a
  have hd : S.topologicalClosure = ⊤ := span_mFourier_closure_eq_top
  have hf : f ∈ closure (S : Set C(Torus, ℂ)) := by
    change f ∈ S.topologicalClosure
    rw [hd]
    exact Submodule.mem_top
  exact closure_minimal hs hc hf

/-- The Fourier polynomial is nonnegative a.e., without assuming that
a spectral measure already exists. -/
theorem ae_nonneg_covariancePolynomial_of_positiveCovariance
    (s : Finset Frequency) (c : Frequency → ℂ)
    (hzero : ∀ z ∉ s, c z = 0) (hpos : PositiveCovariance c) :
    ∀ᵐ x ∂(volume : Measure Torus), 0 ≤ (covariancePolynomial s c x).re := by
  let P := covariancePolynomial s c
  let g : Torus → ℝ := fun x => max (-(P x).re) 0
  have hg : Continuous g := (Complex.continuous_re.comp P.continuous).neg.max continuous_const
  let f : C(Torus, ℂ) := ⟨fun x => (g x : ℂ),Complex.continuous_ofReal.comp hg⟩
  have hp := weightedIntegral_star_mul_nonneg s c hzero hpos f
  change 0 ≤ re (weightedIntegral volume P (star f * f)) at hp
  rw [weightedIntegral_apply] at hp
  change 0 ≤ re (∫ x, (star f * f * P) x) at hp
  rw [← integral_re (integrable_continuous (star f * f * P))] at hp
  have he (x : Torus) :
      re ((star f * f * P) x) = -(g x)^3 := by
    change ((conj (g x : ℂ)) * (g x : ℂ) * P x).re = -(g x)^3
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    dsimp [g]
    by_cases hx : 0 ≤ (P x).re
    · rw [max_eq_right (by linarith : -(P x).re ≤ 0)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ -(P x).re)]
      ring
  simp_rw [he] at hp
  rw [integral_neg] at hp
  have hnonneg : ∀ x, 0 ≤ g x ^ 3 := fun x => pow_nonneg (le_max_right _ _) _
  have hint : Integrable (fun x => g x ^ 3) (volume : Measure Torus) := by
    apply Integrable.of_bound (hg.pow 3).aestronglyMeasurable (‖P‖ ^ 3)
    exact ae_of_all _ fun x => by
      change ‖g x ^ 3‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (hnonneg x)]
      apply pow_le_pow_left₀ (le_max_right _ _) _ _
      apply max_le
      · exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
          (ContinuousMap.norm_coe_le_norm P x))
      · exact norm_nonneg _
  have hz : (∫ x, g x^3) = 0 := by
    have hi : 0 ≤ ∫ x, g x ^ 3 := integral_nonneg hnonneg
    linarith only [hi,hp]
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnonneg) hint).mp hz
  filter_upwards [hae] with x hx
  have hzero' : g x = 0 := by
    change g x ^ 3 = 0 at hx
    by_contra hne
    exact (pow_ne_zero 3 hne) hx
  have hb : -(P x).re ≤ g x := le_max_left _ _
  change 0 ≤ (P x).re
  linarith

/-- Haar measure on the torus has full support, so continuity upgrades
the almost-everywhere positivity to every frequency. -/
theorem nonneg_covariancePolynomial_of_positiveCovariance
    (s : Finset Frequency) (c : Frequency → ℂ)
    (hzero : ∀ z ∉ s, c z = 0) (hpos : PositiveCovariance c)
    (x : Torus) :
    0 ≤ (covariancePolynomial s c x).re := by
  have ha := ae_nonneg_covariancePolynomial_of_positiveCovariance s c hzero hpos
  let P := covariancePolynomial s c
  have hopen : IsOpen {x : Torus | (P x).re < 0} :=
    isOpen_lt (Complex.continuous_re.comp P.continuous) continuous_const
  have hnull : (volume : Measure Torus) {x | (P x).re < 0} = 0 := by
    simpa only [not_le] using (ae_iff.mp ha)
  have hempty := hopen.eq_empty_of_measure_zero hnull
  by_contra! hx
  have hx' : x ∈ {x : Torus | (P x).re < 0} := hx
  rw [hempty] at hx'
  exact hx'

/-- Construct the finite spectral measure, with the exact defining Fourier
moments. No spectral existence or positivity assumption on a measure is
retained. -/
theorem exists_spectralMeasure_of_finiteCovariance
    (s : Finset Frequency) (c : Frequency → ℂ)
    (hzero : ∀ z ∉ s, c z = 0) (hpos : PositiveCovariance c)
    (hs : s.image Neg.neg = s) (hc : ∀ z, c (-z) = conj (c z)) :
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      ν = volume.withDensity (fun x => ENNReal.ofReal (covariancePolynomial s c x).re) ∧
      ∀ z : Frequency, (∫ x, mFourier z x ∂ν) = c z := by
  let P := covariancePolynomial s c
  let g : Torus → ℝ≥0 := fun x => Real.toNNReal (P x).re
  let ν : Measure Torus := volume.withDensity (fun x => (g x : ℝ≥0∞))
  have hg : Measurable g := ((Complex.continuous_re.comp P.continuous).measurable).real_toNNReal
  have hn (x : Torus) : 0 ≤ (P x).re :=
    nonneg_covariancePolynomial_of_positiveCovariance s c hzero hpos x
  have hb (x : Torus) : (P x).re ≤ ‖P‖ :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      (ContinuousMap.norm_coe_le_norm P x))
  have hfinite : IsFiniteMeasure ν := by
    apply isFiniteMeasure_withDensity
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _x : Torus, ENNReal.ofReal ‖P‖ := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (P x).re ≤ _
        exact ENNReal.ofReal_le_ofReal (hb x)
      _ < ∞ := by simp
  refine ⟨ν,hfinite,?_,fun z => ?_⟩
  · rfl
  change (∫ x, mFourier z x ∂volume.withDensity (fun x => (g x : ℝ≥0∞))) = c z
  rw [integral_withDensity_eq_integral_smul hg]
  have he : (fun x : Torus => g x • mFourier z x) =
    fun x => mFourier z x * P x := by
    funext x
    change ((Real.toNNReal (P x).re : ℝ) : ℂ) * mFourier z x = _
    rw [Real.coe_toNNReal _ (hn x),covariancePolynomial_real s c hs hc x,mul_comm]
  rw [he,integral_character_covariancePolynomial]
  by_cases hz : z ∈ s
  · simp [hz]
  · simp [hz,hzero z hz]

end

end SquareIce.Analysis.O2SpectralExistence
