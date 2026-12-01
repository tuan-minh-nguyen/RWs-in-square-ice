import SquareIce.Analysis.O2FiniteSpectralDensity
import SquareIce.Analysis.O2CutoffSpectralDensity
import SquareIce.Analysis.NonperiodicWalkEnergy

/-!
# Fourier transform of the actual massive resolvent

The transform acts on absolutely summable lattice coefficients and uses
the normalized Haar torus. The inverse identity is transported from the
already audited pointwise massive Green equation. No periodicity of the
underlying stationary probability space is assumed.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2SpectralResolvent

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveHeat
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.Analysis.NonperiodicWalkEnergy

noncomputable section

/-- Lattice characters on the unit torus. -/
def character (z : Lattice) : C(Torus, ℂ) := mFourier (latticeFrequency z)

lemma latticeFrequency_add (a b : Lattice) :
    latticeFrequency (a+b) = latticeFrequency a + latticeFrequency b := by
  funext i
  fin_cases i <;> rfl

lemma character_add (a b : Lattice) (x : Torus) :
    character (a+b) x = character a x * character b x := by
  simp only [character, latticeFrequency_add, mFourier_add]

@[simp] lemma character_zero (x : Torus) : character 0 x = 1 := by
  have h : latticeFrequency (0 : Lattice) = 0 := by
    funext i
    fin_cases i <;> rfl
  simp [character,h,mFourier_zero]

lemma character_norm (z : Lattice) : ‖character z‖ = 1 :=
  mFourier_norm

/-- Uniformly convergent Fourier series of summable coefficients. -/
def coefficientTransform (K : Lattice → ℂ) : C(Torus, ℂ) :=
  ∑' z, K z • character z

lemma summable_character_terms {K : Lattice → ℂ} (hK : Summable K) :
    Summable (fun z => K z • character z) := by
  apply Summable.of_norm_bounded hK.norm
  intro z
  rw [norm_smul,character_norm,mul_one]

theorem coefficientTransform_apply {K : Lattice → ℂ} (hK : Summable K)
    (x : Torus) :
    coefficientTransform K x = ∑' z, K z * character z x := by
  change (ContinuousMap.evalCLM ℂ x) (∑' z, K z • character z) = _
  rw [(ContinuousMap.evalCLM ℂ x).map_tsum (summable_character_terms hK)]
  rfl

lemma summable_character_values {K : Lattice → ℂ} (hK : Summable K)
    (x : Torus) : Summable (fun z => K z * character z x) := by
  apply Summable.of_norm_bounded hK.norm
  intro z
  rw [norm_mul]
  have h := ContinuousMap.norm_coe_le_norm (character z) x
  rw [character_norm] at h
  exact mul_le_of_le_one_right (norm_nonneg _) h

theorem coefficientTransform_add {K Q : Lattice → ℂ}
    (hK : Summable K) (hQ : Summable Q) (x : Torus) :
    coefficientTransform (fun z => K z + Q z) x =
      coefficientTransform K x + coefficientTransform Q x := by
  rw [coefficientTransform_apply (hK.add hQ),coefficientTransform_apply hK,
    coefficientTransform_apply hQ]
  simp_rw [add_mul]
  exact (summable_character_values hK x).tsum_add (summable_character_values hQ x)

theorem coefficientTransform_sub {K Q : Lattice → ℂ}
    (hK : Summable K) (hQ : Summable Q) (x : Torus) :
    coefficientTransform (fun z => K z - Q z) x =
      coefficientTransform K x - coefficientTransform Q x := by
  rw [coefficientTransform_apply (hK.sub hQ),coefficientTransform_apply hK,
    coefficientTransform_apply hQ]
  simp_rw [sub_mul]
  exact (summable_character_values hK x).tsum_sub (summable_character_values hQ x)

theorem coefficientTransform_mul {K : Lattice → ℂ} (hK : Summable K)
    (a : ℂ) (x : Torus) :
    coefficientTransform (fun z => a * K z) x = a * coefficientTransform K x := by
  rw [coefficientTransform_apply (hK.mul_left a),coefficientTransform_apply hK]
  simp_rw [mul_assoc]
  exact (summable_character_values hK x).tsum_mul_left a

theorem coefficientTransform_translate {K : Lattice → ℂ} (hK : Summable K)
    (a : Lattice) (x : Torus) :
    coefficientTransform (translatedCoefficient a K) x =
      character a x * coefficientTransform K x := by
  rw [coefficientTransform_apply (summable_translatedCoefficient hK a),
    coefficientTransform_apply hK]
  calc
    _ = ∑' z, translatedCoefficient a K (z+a) * character (z+a) x :=
      ((Equiv.addRight a).tsum_eq
        (fun z => translatedCoefficient a K z * character z x)).symm
    _ = ∑' z, character a x * (K z * character z x) := by
      apply tsum_congr
      intro z
      rw [translatedCoefficient,add_sub_cancel_right,character_add]
      ring
    _ = _ := (summable_character_values hK x).tsum_mul_left _

theorem coefficientTransform_delta (x : Torus) :
    coefficientTransform deltaKernel x = 1 := by
  rw [coefficientTransform_apply summable_deltaKernel,tsum_eq_single 0]
  · simp [deltaKernel]
  · intro z hz
    simp [deltaKernel,hz]

/-- Exact symbol of the actual scalar Dirichlet operator. -/
def dirichletSymbol (x : Torus) : ℂ :=
  4 - character (step 0) x - character (-step 0) x -
    character (step 1) x - character (-step 1) x

/-- Fourier transform of the actual Green coefficients, obtained from
the pointwise inverse identity rather than a formal exchange of inverses. -/
theorem massive_transform_identity {μ : ℝ} (hμ : 0 < μ) (x : Torus) :
    ((μ : ℂ) + dirichletSymbol x) * coefficientTransform (complexWalkKernel μ) x = 1 := by
  have hG := summable_complexWalkKernel hμ
  have h0 := summable_translatedCoefficient hG (step 0)
  have hn0 := summable_translatedCoefficient hG (-step 0)
  have h1 := summable_translatedCoefficient hG (step 1)
  have hn1 := summable_translatedCoefficient hG (-step 1)
  have h := congrArg (fun K => coefficientTransform K x)
    (massiveCertificateKernel_eq_delta hμ)
  rw [coefficientTransform_delta] at h
  unfold massiveCertificateKernel at h
  rw [coefficientTransform_sub
    ((((hG.mul_left (μ : ℂ)).add (hG.mul_left 4)).sub h0).sub hn0 |>.sub h1) hn1,
    coefficientTransform_sub
      (((hG.mul_left (μ : ℂ)).add (hG.mul_left 4)).sub h0 |>.sub hn0) h1,
    coefficientTransform_sub (((hG.mul_left (μ : ℂ)).add (hG.mul_left 4)).sub h0) hn0,
    coefficientTransform_sub ((hG.mul_left (μ : ℂ)).add (hG.mul_left 4)) h0,
    coefficientTransform_add (hG.mul_left (μ : ℂ)) (hG.mul_left 4),
    coefficientTransform_mul hG, coefficientTransform_mul hG,
    coefficientTransform_translate hG, coefficientTransform_translate hG,
    coefficientTransform_translate hG, coefficientTransform_translate hG] at h
  unfold dirichletSymbol
  linear_combination h

theorem massive_transform_eq_inv {μ : ℝ} (hμ : 0 < μ) (x : Torus) :
    coefficientTransform (complexWalkKernel μ) x =
      ((μ : ℂ) + dirichletSymbol x)⁻¹ := by
  have h := massive_transform_identity hμ x
  have hn : (μ : ℂ) + dirichletSymbol x ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at h
    exact zero_ne_one h
  exact (eq_inv_iff_mul_eq_one₀ hn).2 (by rw [mul_comm]; exact h)

/-- Pairing of the actual massive convolution against the datum with
a spectral measure. This is an identity on the original augmented space. -/
theorem inner_convolution_eq_spectralIntegral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V,translateLp D 2 z V⟫_ℂ)
    {K : Lattice → ℂ} (hK : Summable K) :
    ⟪V,convolutionOperator D 2 K V⟫_ℂ =
      ∫ x, coefficientTransform K x ∂ν := by
  rw [convolutionOperator_apply D 2 hK]
  change (innerSL ℂ V) (∑' z, K z • translateLp D 2 z V) =
    weightedIntegral ν 1 (coefficientTransform K)
  rw [(innerSL ℂ V).map_tsum (summable_convolution_apply_terms D 2 hK V),
    coefficientTransform,(weightedIntegral ν 1).map_tsum (summable_character_terms hK)]
  apply tsum_congr
  intro z
  simp only [map_smul,innerSL_apply_apply,weightedIntegral_apply,
    ContinuousMap.one_apply,mul_one,hν]

/-- The actual positive-mass resolvent quadratic form is the integral
of the reciprocal Dirichlet symbol against its spectral measure. -/
theorem inner_walkResolvent_eq_spectralIntegral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V,translateLp D 2 z V⟫_ℂ)
    {μ : ℝ} (hμ : 0 < μ) :
    ⟪V,walkResolvent D 2 μ V⟫_ℂ =
      ∫ x, ((μ : ℂ) + dirichletSymbol x)⁻¹ ∂ν := by
  rw [walkResolvent,inner_convolution_eq_spectralIntegral D V ν hν
    (summable_complexWalkKernel hμ)]
  exact integral_congr_ae (ae_of_all _ (massive_transform_eq_inv hμ))

end

end SquareIce.Analysis.O2SpectralResolvent
