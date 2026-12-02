import SquareIce.Analysis.FejerCovarianceHerglotz
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

set_option warningAsError true
set_option maxHeartbeats 800000

open scoped BigOperators ComplexConjugate RCLike ComplexOrder NNReal ENNReal
open MeasureTheory Filter RCLike Topology UnitAddTorus
open Classical

namespace SquareIce.Analysis.Herglotz

open SquareIce.Analysis.O2SpectralExistence
open SquareIce.Analysis.O2FiniteSpectralDensity
open CompactlySupported

noncomputable section

private lemma integrable_realContinuous (μ : Measure Torus) [IsFiniteMeasure μ]
    (f : C(Torus, ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integration against a finite measure as a bounded real functional on
continuous functions. -/
def integralRealCLM (μ : Measure Torus) [IsFiniteMeasure μ] :
    C(Torus, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply]
        exact integral_add (integrable_realContinuous μ f) (integrable_realContinuous μ g)
      map_smul' := by
        intro r f
        simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
        exact integral_const_mul r _ }
    (μ.real Set.univ) (by
      intro f
      change ‖∫ x, f x ∂μ‖ ≤ (μ.real Set.univ) * ‖f‖
      simpa only [mul_comm] using norm_integral_le_of_norm_le_const (μ := μ)
        (ae_of_all _ (ContinuousMap.norm_coe_le_norm f)))

lemma norm_integralRealCLM_le (μ : Measure Torus) [IsFiniteMeasure μ] :
    ‖integralRealCLM μ‖ ≤ μ.real Set.univ := by
  apply LinearMap.mkContinuous_norm_le
  positivity

@[simp] lemma integralRealCLM_apply (μ : Measure Torus) [IsFiniteMeasure μ]
    (f : C(Torus, ℝ)) : integralRealCLM μ f = ∫ x, f x ∂μ := rfl

/-- Sequential compactness for integrals on the compact two-torus.  The limit
is a genuine finite measure, constructed by Riesz--Markov from the positive
weak-* limit functional. -/
theorem exists_rieszMeasure_limit (μ : ℕ → Measure Torus)
    (hfin : ∀ N, IsFiniteMeasure (μ N)) (M : ℝ)
    (hmass : ∀ N, (μ N).real Set.univ = M) :
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ f : C(Torus, ℝ),
        Tendsto (fun N => ∫ x, f x ∂μ (φ N)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  let L : ℕ → StrongDual ℝ C(Torus, ℝ) := fun N =>
    @integralRealCLM (μ N) (hfin N)
  let W : ℕ → WeakDual ℝ C(Torus, ℝ) := fun N => StrongDual.toWeakDual (L N)
  have hnorm (N : ℕ) : ‖L N‖ ≤ M := by
    calc
      ‖L N‖ ≤ (μ N).real Set.univ := norm_integralRealCLM_le (μ N)
      _ = M := hmass N
  have hball (N : ℕ) : W N ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(Torus, ℝ)) M := by
    change WeakDual.toStrongDual (StrongDual.toWeakDual (L N)) ∈
      Metric.closedBall (0 : StrongDual ℝ C(Torus, ℝ)) M
    rw [Metric.mem_closedBall]
    have hd : dist (L N) 0 ≤ M := (dist_zero_right (L N)).trans_le (hnorm N)
    simpa only [StrongDual.toStrongDual_toWeakDual] using hd
  obtain ⟨L₀, hL₀, φ, hφ, hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ C(Torus, ℝ) 0 M).subseq_of_frequently_in
      (Filter.Eventually.of_forall hball).frequently
  have heval (f : C(Torus, ℝ)) :
      Tendsto (fun N => ∫ x, f x ∂μ (φ N)) atTop (𝓝 (L₀ f)) := by
    have h := (WeakDual.eval_continuous f).continuousAt.tendsto.comp hlim
    exact h
  have hpos (f : C(Torus, ℝ)) (hf : 0 ≤ f) : 0 ≤ L₀ f := by
    apply ge_of_tendsto (heval f)
    filter_upwards with N
    let _ := hfin (φ N)
    exact integral_nonneg (fun x => hf x)
  let inclusion : C_c(Torus, ℝ) →ₗ[ℝ] C(Torus, ℝ) :=
    { toFun := CompactlySupportedContinuousMap.toContinuousMap
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let Λlin : C_c(Torus, ℝ) →ₗ[ℝ] ℝ :=
    (WeakDual.toStrongDual L₀).toLinearMap.comp inclusion
  let Λ : C_c(Torus, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λlin (by
    intro f hf
    apply hpos f.toContinuousMap
    intro x
    exact hf x)
  let ν := RealRMK.rieszMeasure Λ
  let _ : IsFiniteMeasure ν := inferInstance
  have hν (f : C(Torus, ℝ)) : (∫ x, f x ∂ν) = L₀ f := by
    let fc : C_c(Torus, ℝ) := ⟨f, HasCompactSupport.of_compactSpace f⟩
    have h := RealRMK.integral_rieszMeasure Λ fc
    exact h
  refine ⟨ν, inferInstance, φ, hφ, fun f => ?_⟩
  rw [hν f]
  exact heval f

/-- Real part of a Fourier character as a real continuous test function. -/
def fourierReal (z : Frequency) : C(Torus, ℝ) :=
  ⟨fun x => (mFourier z x).re, Complex.continuous_re.comp (mFourier z).continuous⟩

/-- Imaginary part of a Fourier character as a real continuous test function. -/
def fourierImag (z : Frequency) : C(Torus, ℝ) :=
  ⟨fun x => (mFourier z x).im, Complex.continuous_im.comp (mFourier z).continuous⟩

private lemma integrable_mFourier (μ : Measure Torus) [IsFiniteMeasure μ]
    (z : Frequency) : Integrable (mFourier z) μ :=
  (mFourier z).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Full multidimensional Herglotz existence for a positive-definite,
Hermitian covariance, with no finite-support assumption. -/
theorem exists_spectralMeasure_of_positiveDefinite (c : Frequency → ℂ)
    (hc : PositiveDefinite c) (hch : HermitianCovariance c) :
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      ∀ z : Frequency, (∫ x, mFourier z x ∂ν) = c z := by
  have hreg (N : ℕ) : ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      ∀ z : Frequency, (∫ x, mFourier z x ∂ν) = regularizedCovariance N c z := by
    obtain ⟨ν, hfinite, _hdensity, hmom⟩ :=
      exists_spectralMeasure_of_finiteCovariance (fejerSupport N)
        (regularizedCovariance N c)
        (fun _ hz => regularizedCovariance_eq_zero_of_not_mem hz)
        (positiveDefinite_regularizedCovariance N hc hch)
        (fejerSupport_neg N) (hermitian_regularizedCovariance N hch)
    exact ⟨ν, hfinite, hmom⟩
  choose μ hfin hmom using hreg
  have hmass (N : ℕ) : (μ N).real Set.univ = (c 0).re := by
    have h := hmom N 0
    rw [regularizedCovariance_zero] at h
    have hone : (∫ _x : Torus, (1 : ℂ) ∂μ N) = c 0 := by
      simpa only [mFourier_zero, ContinuousMap.one_apply] using h
    rw [integral_const] at hone
    have hcoe : ((μ N).real Set.univ : ℂ) = c 0 := by
      simpa only [Complex.real_smul, mul_one] using hone
    exact congrArg Complex.re hcoe
  obtain ⟨ν, hνfin, φ, hφ, hconv⟩ :=
    exists_rieszMeasure_limit μ hfin (c 0).re hmass
  let _ : IsFiniteMeasure ν := hνfin
  refine ⟨ν, hνfin, fun z => ?_⟩
  have hseq : Tendsto (fun N => regularizedCovariance (φ N) c z) atTop (𝓝 (c z)) :=
    (tendsto_regularizedCovariance c z).comp hφ.tendsto_atTop
  have hre : Tendsto (fun N => (regularizedCovariance (φ N) c z).re)
      atTop (𝓝 (c z).re) := Complex.continuous_re.continuousAt.tendsto.comp hseq
  have him : Tendsto (fun N => (regularizedCovariance (φ N) c z).im)
      atTop (𝓝 (c z).im) := Complex.continuous_im.continuousAt.tendsto.comp hseq
  have heqre : (fun N => ∫ x, fourierReal z x ∂μ (φ N)) =
      fun N => (regularizedCovariance (φ N) c z).re := by
    funext N
    let _ := hfin (φ N)
    change (∫ x, (mFourier z x).re ∂μ (φ N)) = _
    simp only [← RCLike.re_eq_complex_re]
    rw [integral_re (integrable_mFourier (μ (φ N)) z), hmom (φ N) z]
  have heqim : (fun N => ∫ x, fourierImag z x ∂μ (φ N)) =
      fun N => (regularizedCovariance (φ N) c z).im := by
    funext N
    let _ := hfin (φ N)
    change (∫ x, (mFourier z x).im ∂μ (φ N)) = _
    simp only [← RCLike.im_eq_complex_im]
    rw [integral_im (integrable_mFourier (μ (φ N)) z), hmom (φ N) z]
  have htestre := hconv (fourierReal z)
  have htestim := hconv (fourierImag z)
  rw [heqre] at htestre
  rw [heqim] at htestim
  have hreν : (∫ x, (mFourier z x).re ∂ν) = (c z).re := by
    exact (tendsto_nhds_unique hre htestre).symm
  have himν : (∫ x, (mFourier z x).im ∂ν) = (c z).im := by
    exact (tendsto_nhds_unique him htestim).symm
  apply Complex.ext
  · simp only [← RCLike.re_eq_complex_re]
    rw [← integral_re (integrable_mFourier ν z)]
    exact hreν
  · simp only [← RCLike.im_eq_complex_im]
    rw [← integral_im (integrable_mFourier ν z)]
    exact himν

end

end SquareIce.Analysis.Herglotz
