import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import SquareIce.Analysis.SpectralEstimates.FrequencyLattice
import SquareIce.InfiniteVolume.PhaseStreamResolvent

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
  exact (ContinuousMap.evalCLM ℂ x).map_tsum (summable_character_terms hK)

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
  calc
    _ = ((μ : ℂ) + dirichletSymbol x)⁻¹ *
        (((μ : ℂ) + dirichletSymbol x) * coefficientTransform (complexWalkKernel μ) x) := by
      rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    _ = _ := by rw [h,mul_one]

/-- Pairing of the actual massive convolution against the datum with
a spectral measure. This is an identity on the original augmented space. -/
theorem inner_convolution_eq_spectralIntegral (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V,translateLp D 2 z V⟫_ℂ)
    {K : Lattice → ℂ} (hK : Summable K) :
    ⟪V,convolutionOperator D 2 K V⟫_ℂ =
      ∫ x, coefficientTransform K x ∂ν := by
  have hw : weightedIntegral ν 1 (coefficientTransform K) =
      ∫ x, coefficientTransform K x ∂ν := by
    simp only [weightedIntegral_apply,ContinuousMap.one_apply,mul_one]
  rw [← hw,convolutionOperator_apply D 2 hK]
  change (innerSL ℂ V) (∑' z, K z • translateLp D 2 z V) = _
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

lemma latticeFrequency_neg (z : Lattice) :
    latticeFrequency (-z) = -latticeFrequency z := by
  funext i
  fin_cases i <;> rfl

lemma character_neg (z : Lattice) (x : Torus) :
    character (-z) x = conj (character z x) := by
  simp only [character,latticeFrequency_neg,mFourier_neg]

/-- A finite linear combination of actual translations has the corresponding
trigonometric polynomial as its multiplier. No periodicity premise occurs. -/
def finiteTranslation (D : StationaryModel) {ι : Type*} [Fintype ι]
    (a : ι → Lattice) (c : ι → ℂ) (V : phaseH D) : phaseH D :=
  ∑ i, c i • translateLp D 2 (a i) V

def finiteSymbol {ι : Type*} [Fintype ι]
    (a : ι → Lattice) (c : ι → ℂ) : C(Torus, ℂ) :=
  ∑ i, c i • character (a i)

private lemma inner_shift_pair (D : StationaryModel) (V : phaseH D)
    (a b : Lattice) :
    ⟪translateLp D 2 a V, translateLp D 2 b V⟫_ℂ =
      ⟪V, translateLp D 2 (b-a) V⟫_ℂ := by
  have h : (b-a)+a = b := sub_add_cancel b a
  calc
    _ = ⟪translateLp D 2 a V,translateLp D 2 ((b-a)+a) V⟫_ℂ := by rw [h]
    _ = _ := by rw [translateLp_add,(translateLp D 2 a).inner_map_map]

/-- Covariance of a finite translation combination: multiplication by the
squared modulus of its trigonometric polynomial on the original spectral
measure. This statement does not require a new spectral existence theorem
for the transformed observable. -/
theorem finiteTranslation_covariance (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V,translateLp D 2 z V⟫_ℂ)
    {ι : Type*} [Fintype ι] (a : ι → Lattice) (c : ι → ℂ)
    (z : Lattice) :
    let W := finiteTranslation D a c V
    let P := finiteSymbol a c
    ⟪W, translateLp D 2 z W⟫_ℂ =
      weightedIntegral ν (star P * P) (character z) := by
  dsimp only
  let P := finiteSymbol a c
  let L := weightedIntegral ν (1 : C(Torus,ℂ))
  have hL (w : Lattice) : L (character w) = ⟪V,translateLp D 2 w V⟫_ℂ := by
    change (∫ x, character w x * 1 ∂ν) = _
    simpa only [mul_one] using hν w
  have hpoly : character z * (star P * P) =
      ∑ j : ι, ∑ i : ι, (conj (c i) * c j) • character (a j + z - a i) := by
    ext x
    simp only [P,finiteSymbol,ContinuousMap.mul_apply,ContinuousMap.star_apply,
      ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
      Complex.star_def,map_sum,map_mul,← character_neg,Finset.sum_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [sub_eq_add_neg,character_add,character_add]
    ring
  have hw : weightedIntegral ν (star P * P) (character z) =
      L (character z * (star P * P)) := by
    simp only [L,weightedIntegral_apply,ContinuousMap.mul_apply,ContinuousMap.one_apply,mul_one]
  rw [hw,hpoly]
  simp only [finiteTranslation,map_sum,map_smul,← translateLp_add,
    sum_inner,inner_sum,inner_smul_left,inner_smul_right,smul_eq_mul,hL,
    inner_shift_pair]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The exact massive quadratic form of a finite translation combination.
In particular, the two physical forcing functions are such combinations. -/
theorem finiteTranslation_massiveEnergy (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V,translateLp D 2 z V⟫_ℂ)
    {ι : Type*} [Fintype ι] (a : ι → Lattice) (c : ι → ℂ)
    {μ : ℝ} (hμ : 0 < μ) :
    let W := finiteTranslation D a c V
    let P := finiteSymbol a c
    ⟪W,walkResolvent D 2 μ W⟫_ℂ =
      ∫ x, ((μ : ℂ) + dirichletSymbol x)⁻¹ * ((star P * P) x) ∂ν := by
  dsimp only
  let W := finiteTranslation D a c V
  let P := finiteSymbol a c
  let L := weightedIntegral ν (star P * P)
  have hL (z : Lattice) : L (character z) = ⟪W,translateLp D 2 z W⟫_ℂ :=
    (finiteTranslation_covariance D V ν hν a c z).symm
  have hG := summable_complexWalkKernel hμ
  change ⟪W,walkResolvent D 2 μ W⟫_ℂ = _
  have he : ⟪W,walkResolvent D 2 μ W⟫_ℂ = L (coefficientTransform (complexWalkKernel μ)) := by
    rw [walkResolvent,convolutionOperator_apply D 2 hG]
    change (innerSL ℂ W) (∑' z, complexWalkKernel μ z • translateLp D 2 z W) = _
    rw [(innerSL ℂ W).map_tsum (summable_convolution_apply_terms D 2 hG W),
      coefficientTransform,L.map_tsum (summable_character_terms hG)]
    apply tsum_congr
    intro z
    simp only [map_smul,innerSL_apply_apply,hL]
  rw [he]
  change (∫ x, coefficientTransform (complexWalkKernel μ) x * (star P * P) x ∂ν) = _
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change coefficientTransform (complexWalkKernel μ) x * (star P * P) x =
      ((μ : ℂ) + dirichletSymbol x)⁻¹ * (star P * P) x
    rw [massive_transform_eq_inv hμ]

/-- The four translation terms common to the two physical sources. -/
def sourceShifts : Fin 4 → Lattice :=
  ![-step 1,-step 0,-(step 0+step 1),0]

def sourceCoefficientsOne : Fin 4 → ℂ := ![1,-1,1,-1]
def sourceCoefficientsTwo : Fin 4 → ℂ := ![1,-1,-1,1]

theorem finiteTranslation_one_eq (D : StationaryModel) (V : phaseH D) :
    finiteTranslation D sourceShifts sourceCoefficientsOne V = phaseForcingOne D 2 V := by
  simp [finiteTranslation,sourceShifts,sourceCoefficientsOne,Fin.sum_univ_succ,
    phaseForcingOne,sub_eq_add_neg]
  abel

theorem finiteTranslation_two_eq (D : StationaryModel) (V : phaseH D) :
    finiteTranslation D sourceShifts sourceCoefficientsTwo V = phaseForcingTwo D 2 V := by
  simp [finiteTranslation,sourceShifts,sourceCoefficientsTwo,Fin.sum_univ_succ,
    phaseForcingTwo,sub_eq_add_neg]
  abel

/-- Positive-mass spectral trace for both literal physical sources,
before the mass tends to zero. -/
theorem physicalForcing_massiveTrace (D : StationaryModel)
    (V : phaseH D) (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V,translateLp D 2 z V⟫_ℂ)
    {μ : ℝ} (hμ : 0 < μ) :
    let P₁ := finiteSymbol sourceShifts sourceCoefficientsOne
    let P₂ := finiteSymbol sourceShifts sourceCoefficientsTwo
    ⟪phaseForcingOne D 2 V,streamCorrectorOne D 2 μ V⟫_ℂ +
      ⟪phaseForcingTwo D 2 V,streamCorrectorTwo D 2 μ V⟫_ℂ =
      (∫ x, ((μ : ℂ) + dirichletSymbol x)⁻¹ * (star P₁ * P₁) x ∂ν) +
      (∫ x, ((μ : ℂ) + dirichletSymbol x)⁻¹ * (star P₂ * P₂) x ∂ν) := by
  dsimp only
  have h₁ := finiteTranslation_massiveEnergy D V ν hν sourceShifts sourceCoefficientsOne hμ
  have h₂ := finiteTranslation_massiveEnergy D V ν hν sourceShifts sourceCoefficientsTwo hμ
  dsimp only at h₁ h₂
  rw [finiteTranslation_one_eq] at h₁
  rw [finiteTranslation_two_eq] at h₂
  exact congrArg₂ (· + ·) h₁ h₂

end

end SquareIce.Analysis.O2SpectralResolvent
