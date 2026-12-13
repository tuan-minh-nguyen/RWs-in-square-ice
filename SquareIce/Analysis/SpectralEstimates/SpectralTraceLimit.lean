import SquareIce.Analysis.SpectralEstimates.SpectralResolvent
import SquareIce.Analysis.SpectralEstimates.ForwardProjection
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Zero-mass transverse trace on the nonperiodic stationary action

The two physical symbols use the negative translation convention, so
their squared moduli coincide with the manuscript's A1 and A2. The
ratio is defined to be zero where the Dirichlet symbol vanishes.
Dominated convergence applies even if a measure has an atom at zero.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory Filter UnitAddTorus RCLike InnerProductSpace

namespace SquareIce.Analysis.O2SpectralTraceLimit

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.Analysis.O2SpectralResolvent

noncomputable section

lemma character_mul_conj (z : Lattice) (x : Torus) :
    character z x * conj (character z x) = 1 := by
  rw [← character_neg, ← character_add,add_neg_cancel,character_zero]

lemma norm_character_value (z : Lattice) (x : Torus) :
    ‖character z x‖ = 1 := by
  simp only [character,mFourier,fourier_apply,ContinuousMap.coe_mk,
    norm_prod,Circle.norm_coe,Finset.prod_const_one]

/-- The real nonnegative Laplacian symbol. -/
def lambda (x : Torus) : ℝ :=
  ‖character (-step 0) x - 1‖^2 + ‖character (-step 1) x - 1‖^2

lemma lambda_nonneg (x : Torus) : 0 ≤ lambda x := by
  unfold lambda
  positivity

lemma dirichletSymbol_eq_lambda (x : Torus) :
    dirichletSymbol x = (lambda x : ℂ) := by
  have h (z : Lattice) :
      (‖character (-z) x - 1‖^2 : ℂ) =
        2-character z x-character (-z) x := by
    rw [← Complex.conj_mul',map_sub, map_one, ← character_neg, neg_neg]
    have hmul : character z x * character (-z) x = 1 := by
      rw [← character_add,add_neg_cancel,character_zero]
    calc
      _ = character z x * character (-z) x - character z x -
          character (-z) x + 1 := by ring
      _ = _ := by rw [hmul]; ring
  unfold lambda dirichletSymbol
  rw [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow,h,h]
  ring

/-- Exact factorization of the first and second physical symbols. -/
theorem finiteSymbol_one_apply (x : Torus) :
    finiteSymbol sourceShifts sourceCoefficientsOne x =
      (character (-step 1) x - 1) * (character (-step 0) x + 1) := by
  have hprod : character ((-1,-1) : Lattice) x =
      character ((0,-1) : Lattice) x * character ((-1,0) : Lattice) x := by
    simpa [step,mul_comm] using character_add (-step 0) (-step 1) x
  simp [finiteSymbol,sourceShifts,sourceCoefficientsOne,Fin.sum_univ_four,hprod]
  ring

theorem finiteSymbol_two_apply (x : Torus) :
    finiteSymbol sourceShifts sourceCoefficientsTwo x =
      -(character (-step 0) x - 1) * (character (-step 1) x + 1) := by
  have hprod : character ((-1,-1) : Lattice) x =
      character ((0,-1) : Lattice) x * character ((-1,0) : Lattice) x := by
    simpa [step,mul_comm] using character_add (-step 0) (-step 1) x
  simp [finiteSymbol,sourceShifts,sourceCoefficientsTwo,Fin.sum_univ_four,hprod]
  ring

def numerator (x : Torus) : ℝ :=
  ‖finiteSymbol sourceShifts sourceCoefficientsOne x‖^2 +
  ‖finiteSymbol sourceShifts sourceCoefficientsTwo x‖^2

lemma numerator_nonneg (x : Torus) : 0 ≤ numerator x := by
  unfold numerator
  positivity

/-- The global bound by four times the Dirichlet symbol controls the
massive multipliers uniformly, including the origin. -/
theorem numerator_le_four_lambda (x : Torus) : numerator x ≤ 4 * lambda x := by
  have hb (z : Lattice) : ‖character z x + 1‖ ≤ 2 := by
    calc
      _ ≤ ‖character z x‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_character_value,norm_one]; norm_num
  have h0 := pow_le_pow_left₀ (norm_nonneg (character (-step 0) x+1)) (hb (-step 0)) 2
  have h1 := pow_le_pow_left₀ (norm_nonneg (character (-step 1) x+1)) (hb (-step 1)) 2
  unfold numerator lambda
  rw [finiteSymbol_one_apply,finiteSymbol_two_apply,norm_mul,norm_mul,norm_neg,mul_pow,mul_pow]
  have h₀ := mul_le_mul_of_nonneg_left h0 (sq_nonneg ‖character (-step 1) x-1‖)
  have h₁ := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖character (-step 0) x-1‖)
  norm_num at h₀ h₁
  calc
    _ ≤ ‖character (-step 1) x - 1‖^2 * 4 +
        ‖character (-step 0) x - 1‖^2 * 4 := add_le_add h₀ h₁
    _ = _ := by ring

/-- The transverse symbol uses the real division convention, which
assigns zero at the vanishing denominator. -/
def transverseSymbol (x : Torus) : ℝ := numerator x / lambda x

def massiveTransverseSymbol (μ : ℝ) (x : Torus) : ℝ :=
  numerator x / (μ + lambda x)

theorem massiveTransverseSymbol_bounds {μ : ℝ} (hμ : 0 < μ) (x : Torus) :
    0 ≤ massiveTransverseSymbol μ x ∧ massiveTransverseSymbol μ x ≤ 4 := by
  have hd : 0 < μ+lambda x := add_pos_of_pos_of_nonneg hμ (lambda_nonneg x)
  unfold massiveTransverseSymbol
  refine ⟨div_nonneg (numerator_nonneg x) hd.le,(div_le_iff₀ hd).2 ?_⟩
  linarith only [numerator_le_four_lambda x,hμ]

/-- The limiting ratio is obtained at every torus point. At a vanishing
Dirichlet symbol the numerator is zero, so no division-continuity
assumption at zero is needed. -/
theorem tendsto_massiveTransverseSymbol
    (m : ℕ → ℝ) (_hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (x : Torus) :
    Tendsto (fun n => massiveTransverseSymbol (m n) x) atTop (𝓝 (transverseSymbol x)) := by
  by_cases h : lambda x = 0
  · have hn : numerator x = 0 := by
      have hle := numerator_le_four_lambda x
      rw [h,mul_zero] at hle
      exact le_antisymm hle (numerator_nonneg x)
    simp only [massiveTransverseSymbol,transverseSymbol,hn,zero_div]
    exact tendsto_const_nhds
  · unfold massiveTransverseSymbol transverseSymbol
    have hden := hm0.add_const (lambda x)
    rw [zero_add] at hden
    exact tendsto_const_nhds.div hden h

lemma continuous_lambda : Continuous lambda := by
  unfold lambda
  fun_prop

lemma continuous_numerator : Continuous numerator := by
  unfold numerator
  fun_prop

/-- Dominated convergence for the actual transverse trace, using the
uniform bound four on every frequency. -/
theorem tendsto_integral_massiveTransverseSymbol
    (ν : Measure Torus) [IsFiniteMeasure ν]
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, massiveTransverseSymbol (m n) x ∂ν) atTop
      (𝓝 (∫ x, transverseSymbol x ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (4:ℝ))
  · intro n
    apply Continuous.aestronglyMeasurable
    unfold massiveTransverseSymbol
    exact continuous_numerator.div (continuous_const.add continuous_lambda)
      (fun x => (add_pos_of_pos_of_nonneg (hm n) (lambda_nonneg x)).ne')
  · exact integrable_const _
  · intro n
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (massiveTransverseSymbol_bounds (hm n) x).1]
      exact (massiveTransverseSymbol_bounds (hm n) x).2
  · exact ae_of_all _ (tendsto_massiveTransverseSymbol m hm hm0)

/-- Convert the complex spectral trace to the literal real energy
with the exact squared-symbol numerator. -/
theorem physicalForcing_massiveTrace_real (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V,translateLp D 2 z V⟫_ℂ)
    {μ : ℝ} (hμ : 0 < μ) :
    re ⟪phaseForcingOne D 2 V,streamCorrectorOne D 2 μ V⟫_ℂ +
      re ⟪phaseForcingTwo D 2 V,streamCorrectorTwo D 2 μ V⟫_ℂ =
      ∫ x, massiveTransverseSymbol μ x ∂ν := by
  let P₁ := finiteSymbol sourceShifts sourceCoefficientsOne
  let P₂ := finiteSymbol sourceShifts sourceCoefficientsTwo
  have h := physicalForcing_massiveTrace D V ν hν hμ
  dsimp only at h
  have hp (P : C(Torus,ℂ)) (x : Torus) :
      ((μ : ℂ) + dirichletSymbol x)⁻¹ * (star P * P) x =
        ((‖P x‖^2/(μ+lambda x) : ℝ) : ℂ) := by
    rw [dirichletSymbol_eq_lambda,ContinuousMap.mul_apply,ContinuousMap.star_apply,
      Complex.star_def,Complex.conj_mul']
    push_cast
    ring
  have he (P : C(Torus,ℂ)) :
      (∫ x, ((μ : ℂ)+dirichletSymbol x)⁻¹*(star P*P) x ∂ν) =
        ((∫ x, ‖P x‖^2/(μ+lambda x) ∂ν : ℝ) : ℂ) := by
    calc
      _ = ∫ x, ((‖P x‖^2/(μ+lambda x) : ℝ) : ℂ) ∂ν :=
        integral_congr_ae (ae_of_all _ (hp P))
      _ = _ := integral_complex_ofReal
  rw [he,he] at h
  have hre := congrArg (fun z : ℂ => z.re) h
  simp only [Complex.add_re,Complex.ofReal_re] at hre
  change (⟪phaseForcingOne D 2 V,streamCorrectorOne D 2 μ V⟫_ℂ).re +
    (⟪phaseForcingTwo D 2 V,streamCorrectorTwo D 2 μ V⟫_ℂ).re = _
  rw [hre]
  have hint (P : C(Torus,ℂ)) :
      Integrable (fun x => ‖P x‖^2/(μ+lambda x)) ν :=
    (Continuous.div (P.continuous.norm.pow 2) (continuous_const.add continuous_lambda)
      (fun x => (add_pos_of_pos_of_nonneg hμ (lambda_nonneg x)).ne')).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [← integral_add (hint P₁) (hint P₂)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ‖P₁ x‖^2/(μ+lambda x)+‖P₂ x‖^2/(μ+lambda x) =
      (‖P₁ x‖^2+‖P₂ x‖^2)/(μ+lambda x)
    rw [add_div]

/-- Exact nonperiodic transverse projection trace (celmult). -/
theorem projection_trace_eq_spectralIntegral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V,translateLp D 2 z V⟫_ℂ)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0)) :
    ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentOne D V)‖^2 +
      ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentTwo D V)‖^2 = ∫ x, transverseSymbol x ∂ν := by
  have hfit := tendsto_streamProjectionEnergy_trace D m hm hm0 V
  have hspec := tendsto_integral_massiveTransverseSymbol ν m hm hm0
  apply tendsto_nhds_unique hfit
  exact hspec.congr' (Eventually.of_forall fun n =>
    (physicalForcing_massiveTrace_real D V ν hν (hm n)).symm)


/-- The two squared differences of a unit complex number sum to four.
This identifies the trace without introducing an unnormalized frequency
measure. -/
theorem norm_sub_one_sq_add_norm_add_one_sq (z : ℂ) (hz : ‖z‖ = 1) :
    ‖z - 1‖^2 + ‖z + 1‖^2 = 4 := by
  have h : ((‖z - 1‖^2 + ‖z + 1‖^2 : ℝ) : ℂ) = 4 := by
    rw [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow,
      ← Complex.conj_mul', ← Complex.conj_mul',map_sub, map_add, map_one]
    calc
      _ = 2 * (conj z * z) + 2 := by ring
      _ = _ := by rw [Complex.conj_mul', hz]; norm_num
  exact_mod_cast h

/-- Exact numerator of the manuscript transverse multiplier. -/
theorem numerator_eq_four_lambda_sub (x : Torus) :
    numerator x = 4 * lambda x -
      2 * ‖character (-step 0) x - 1‖^2 *
        ‖character (-step 1) x - 1‖^2 := by
  have h0 := norm_sub_one_sq_add_norm_add_one_sq
    (character (-step 0) x) (norm_character_value (-step 0) x)
  have h1 := norm_sub_one_sq_add_norm_add_one_sq
    (character (-step 1) x) (norm_character_value (-step 1) x)
  have hp0 : ‖character (-step 0) x + 1‖^2 =
      4 - ‖character (-step 0) x - 1‖^2 := by linarith
  have hp1 : ‖character (-step 1) x + 1‖^2 =
      4 - ‖character (-step 1) x - 1‖^2 := by linarith
  unfold numerator lambda
  rw [finiteSymbol_one_apply,finiteSymbol_two_apply,norm_mul,norm_mul,norm_neg,
    mul_pow,mul_pow,hp0,hp1]
  ring

/-- With a and b equal to the squared half-angle sines, this is the
formula 4 * (1 - 2*a*b/(a+b)) in the manuscript. -/
theorem transverseSymbol_halfAngle_form (x : Torus) (hx : lambda x ≠ 0) :
    transverseSymbol x = 4 * (1 -
      2 * (‖character (-step 0) x - 1‖^2 / 4) *
        (‖character (-step 1) x - 1‖^2 / 4) /
        (‖character (-step 0) x - 1‖^2 / 4 +
          ‖character (-step 1) x - 1‖^2 / 4)) := by
  have hd : ‖character (-step 0) x - 1‖^2 / 4 +
      ‖character (-step 1) x - 1‖^2 / 4 = lambda x / 4 := by
    unfold lambda
    ring
  rw [transverseSymbol, numerator_eq_four_lambda_sub, hd]
  field_simp [hx]

/-- The lower bound is asserted only away from the zero Dirichlet symbol.
In particular it cannot be integrated over an atom at the origin. -/
theorem four_sub_half_lambda_le_transverseSymbol (x : Torus)
    (hx : lambda x ≠ 0) : 4 - lambda x / 2 ≤ transverseSymbol x := by
  have hl : 0 < lambda x := lt_of_le_of_ne (lambda_nonneg x) (Ne.symm hx)
  rw [transverseSymbol, numerator_eq_four_lambda_sub]
  apply (le_div_iff₀ hl).2
  unfold lambda
  nlinarith only [sq_nonneg
    (‖character (-step 0) x - 1‖^2 - ‖character (-step 1) x - 1‖^2)]


/-- The zero of the Dirichlet symbol is the single neutral torus point.
We use injectivity of the first Fourier character in each direction. -/
theorem lambda_eq_zero_iff (x : Torus) : lambda x = 0 ↔ x = 0 := by
  have hstep (i : Fin 2) : latticeFrequency (step i) = Pi.single i (1:ℤ) := by
    fin_cases i <;> funext j <;> fin_cases j <;> norm_num [latticeFrequency,step,Pi.single]
  have hchar (i : Fin 2) : character (step i) x = fourier 1 (x i) := by
    rw [character,hstep,mFourier_single]
  constructor
  · intro h
    have h0 : character (-step 0) x = 1 := by
      unfold lambda at h
      have hn : ‖character (-step 0) x - 1‖ = 0 := by
        nlinarith only [h,sq_nonneg ‖character (-step 1) x-1‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp hn)
    have h1 : character (-step 1) x = 1 := by
      unfold lambda at h
      have hn : ‖character (-step 1) x - 1‖ = 0 := by
        nlinarith only [h,sq_nonneg ‖character (-step 0) x-1‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp hn)
    have he (i : Fin 2) : character (step i) x = 1 := by
      have hm := character_mul_conj (step i) x
      rw [←character_neg] at hm
      fin_cases i
      · change character (step 0) x * character (-step 0) x = 1 at hm
        rw [h0,mul_one] at hm; exact hm
      · change character (step 1) x * character (-step 1) x = 1 at hm
        rw [h1,mul_one] at hm; exact hm
    funext i
    apply AddCircle.injective_toCircle (T := (1:ℝ)) one_ne_zero
    apply Subtype.ext
    rw [←fourier_one,←fourier_one,←hchar,he]
    simp
  · rintro rfl
    simp [lambda,character,mFourier]

theorem transverseSymbol_bounds (x : Torus) :
    0 ≤ transverseSymbol x ∧ transverseSymbol x ≤ 4 := by
  refine ⟨div_nonneg (numerator_nonneg x) (lambda_nonneg x),?_⟩
  by_cases h : lambda x = 0
  · simp [transverseSymbol,h]
  · exact (div_le_iff₀ (lt_of_le_of_ne (lambda_nonneg x) (Ne.symm h))).2
      (by simpa [mul_comm] using numerator_le_four_lambda x)

/-- On any finite measure with no atom at the origin, the exact trace
lower bound holds after integration. The zero-frequency condition is
proved separately for the actual cutoff density. -/
theorem integral_transverseSymbol_bounds (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ν {0} = 0) :
    4*ν.real Set.univ - (∫ x, lambda x ∂ν)/2 ≤
      (∫ x, transverseSymbol x ∂ν) ∧
    (∫ x, transverseSymbol x ∂ν) ≤ 4*ν.real Set.univ := by
  have hm : Measurable transverseSymbol :=
    continuous_numerator.measurable.div continuous_lambda.measurable
  have hi : Integrable transverseSymbol ν := Integrable.of_bound
    hm.aestronglyMeasurable 4 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (transverseSymbol_bounds x).1]
      exact (transverseSymbol_bounds x).2)
  have hl : Integrable lambda ν :=
    continuous_lambda.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn : ∀ᵐ x ∂ν, x ≠ 0 := by
    rw [ae_iff]
    simpa using hν
  have hlow : (∫ x, 4-lambda x/2 ∂ν) ≤ ∫ x, transverseSymbol x ∂ν := by
    apply integral_mono_ae ((integrable_const 4).sub (hl.div_const 2)) hi
    filter_upwards [hn] with x hx
    exact four_sub_half_lambda_le_transverseSymbol x
      (fun h => hx ((lambda_eq_zero_iff x).mp h))
  have hup : (∫ x, transverseSymbol x ∂ν) ≤ ∫ _x : Torus, (4:ℝ) ∂ν :=
    integral_mono_ae hi (integrable_const _) (ae_of_all _ fun x => (transverseSymbol_bounds x).2)
  rw [integral_sub (integrable_const _) (hl.div_const 2),integral_div,integral_const,
    smul_eq_mul,mul_comm (ν.real Set.univ)] at hlow
  rw [integral_const,smul_eq_mul,mul_comm (ν.real Set.univ)] at hup
  exact ⟨hlow,hup⟩

end

end SquareIce.Analysis.O2SpectralTraceLimit
