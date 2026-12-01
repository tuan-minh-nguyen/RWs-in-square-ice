import SquareIce.Analysis.O2SpectralExistence
import SquareIce.Analysis.O2CutoffSpectralDensity
import SquareIce.Analysis.O2RegularizedSymmetry
import SquareIce.Analysis.O2SpectralTraceLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The positive spectral measure of the actual regularized cutoff

Positive definiteness is the Gram identity for the actual phase-augmented
translation isometries. The real-valued representative identifies the
complex Hilbert-space pairing with the real physical covariance.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2ActualSpectralExistence

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2RegularizedSymmetry
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.Analysis.O2SpectralExistence
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open SquareIce.Analysis.NonperiodicWalkEnergy

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem mem_frequencyBox_iff (R : ℕ) (z : Frequency) :
    z ∈ frequencyBox R ↔ frequencyLattice z ∈ covarianceBox R := by
  constructor
  · intro hz
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hz
    rw [←he,frequencyLattice_latticeFrequency]
    exact ha
  · intro hz
    exact Finset.mem_image.mpr ⟨frequencyLattice z,hz,latticeFrequency_frequencyLattice z⟩

theorem mem_frequencyBox_neg_iff (R : ℕ) (z : Frequency) :
    -z ∈ frequencyBox R ↔ z ∈ frequencyBox R := by
  rw [mem_frequencyBox_iff,mem_frequencyBox_iff]
  simp only [covarianceBox,Finset.product_eq_sprod,Finset.mem_product,
    frequencyLattice,Finset.mem_Icc,Pi.neg_apply]
  constructor <;> intro h <;> exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

theorem frequencyBox_image_neg (R : ℕ) :
    (frequencyBox R).image Neg.neg = frequencyBox R := by
  ext z
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact (mem_frequencyBox_neg_iff R w).2 hw
  · intro hz
    exact Finset.mem_image.mpr ⟨-z,(mem_frequencyBox_neg_iff R z).2 hz,neg_neg z⟩

/-- Translation invariance of the Gram matrix of an arbitrary observable. -/
theorem inner_translate_frequency (D : StationaryModel) (V : phaseH D)
    (u v : Frequency) :
    ⟪translateLp D 2 (frequencyLattice u) V,
      translateLp D 2 (frequencyLattice v) V⟫_ℂ =
      ⟪V,translateLp D 2 (frequencyLattice (v-u)) V⟫_ℂ := by
  have h : frequencyLattice (v-u) + frequencyLattice u = frequencyLattice v := by
    apply Prod.ext <;> simp [frequencyLattice,Pi.sub_apply]
  rw [←h,translateLp_add,
    (translateLp D 2 (frequencyLattice u)).inner_map_map]

/-- The literal regularized field is real-valued on the augmented law,
so no imaginary covariance is discarded in the Fourier coefficients. -/
theorem regularizedCutoff_covarianceCoefficient_eq_inner (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (z : Frequency) :
    let V := regularizedCutoff D hfinite I s η
    covarianceCoefficient D V z =
      ⟪V,translateLp D 2 (frequencyLattice z) V⟫_ℂ := by
  dsimp only
  unfold covarianceCoefficient
  have h := inner_translate_regularizedCutoff_eq_integral D hfinite I s η
    0 (frequencyLattice z)
  rw [translateLp_zero,integral_complex_ofReal] at h
  have hre := congrArg (fun w : ℂ => w.re) h
  simp only [Complex.ofReal_re] at hre
  change (((⟪regularizedCutoff D hfinite I s η,
    translateLp D 2 (frequencyLattice z) (regularizedCutoff D hfinite I s η)⟫_ℂ).re : ℝ) : ℂ) = _
  rw [hre,h]

/-- All Gram quadratic forms are nonnegative, with the exact frequency
difference and complex coefficient convention of the spectral measure. -/
theorem positiveCovariance_of_inner (D : StationaryModel) (V : phaseH D)
    (hc : ∀ z : Frequency, covarianceCoefficient D V z =
      ⟪V,translateLp D 2 (frequencyLattice z) V⟫_ℂ) :
    PositiveCovariance (covarianceCoefficient D V) := by
  intro t a
  have he := inner_self_eq_norm_sq (𝕜 := ℂ)
    (∑ z ∈ t, a z • translateLp D 2 (frequencyLattice z) V)
  simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    inner_translate_frequency,← hc] at he
  have hsum :
      (∑ u ∈ t, ∑ v ∈ t, conj (a u) * a v * covarianceCoefficient D V (v-u)) =
        ∑ x ∈ t, a x * ∑ y ∈ t, conj (a y) * covarianceCoefficient D V (x-y) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    ring
  rw [hsum,he]
  exact sq_nonneg _

theorem covarianceCoefficient_hermitian (D : StationaryModel) (V : phaseH D)
    (hc : ∀ z : Frequency, covarianceCoefficient D V z =
      ⟪V,translateLp D 2 (frequencyLattice z) V⟫_ℂ)
    (z : Frequency) :
    covarianceCoefficient D V (-z) = conj (covarianceCoefficient D V z) := by
  have h := inner_translate_frequency D V z 0
  change ⟪translateLp D 2 (frequencyLattice z) V,
    translateLp D 2 0 V⟫_ℂ = _ at h
  rw [translateLp_zero,zero_sub] at h
  rw [hc,hc,←h,inner_conj_symm]

/-- Actual celdensity: existence, explicit finite Fourier density and its
uniform upper bound, with all geometric and grouped-sign inputs retained.
There is no hypothesis asserting the prior existence of a spectral measure. -/
theorem exists_regularizedCutoff_spectralMeasure
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (N A : ℕ) (hI : ∀ n ∈ I, n ≤ N)
    (hs : ∀ n ∈ I, ∀ a ∈ s n, lInfinityDist a 0 ≤ A)
    (hη : ∀ n ∈ I, ∀ a ∈ s n, 0 ≤ η n a)
    (hsum : ∀ n ∈ I, ∑ a ∈ s n, η n a = 1)
    (K : ℝ) (hK : ∀ n ∈ I, ‖CumulativePhysicalOrthogonality.dyadicObservable
      D hfinite n‖ ^ 2 ≤ K) :
    let R := 2 ^ N + 2 * A
    let V := regularizedCutoff D hfinite I s η
    let P := covariancePolynomial (frequencyBox R) (covarianceCoefficient D V)
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      ν = volume.withDensity (fun x => ENNReal.ofReal (P x).re) ∧
      (∀ z : Frequency, (∫ x, mFourier z x ∂ν) = covarianceCoefficient D V z) ∧
      ∀ x, 0 ≤ (P x).re ∧
        (P x).re ≤ (((2 * R + 1) ^ 2 : ℕ) : ℝ) * ((I.card : ℝ) * K) := by
  dsimp only
  let R : ℕ := 2 ^ N + 2 * A
  let V := regularizedCutoff D hfinite I s η
  let c := covarianceCoefficient D V
  have hc (z : Frequency) : c z = ⟪V,translateLp D 2 (frequencyLattice z) V⟫_ℂ :=
    regularizedCutoff_covarianceCoefficient_eq_inner D hfinite I s η z
  have hzero : ∀ z ∉ frequencyBox R, c z = 0 :=
    fun z hz => covarianceCoefficient_eq_zero_of_not_mem D V R
      (regularizedCutoff_covarianceRange S hfinite I s η N A hI hs) hz
  have hpos := positiveCovariance_of_inner D V hc
  obtain ⟨ν,hν,hmeasure,hmom⟩ := exists_spectralMeasure_of_finiteCovariance
    (frequencyBox R) c hzero hpos (frequencyBox_image_neg R)
    (covarianceCoefficient_hermitian D V hc)
  let _ : IsFiniteMeasure ν := hν
  have h := regularizedCutoff_spectralDensity S hfinite I s η N A hI hs hη hsum K hK ν hmom
  refine ⟨ν,hν,hmeasure,hmom,fun x => ⟨?_,h.2.2 x⟩⟩
  exact nonneg_covariancePolynomial_of_positiveCovariance (frequencyBox R) c hzero hpos x


/-- The same measure supplies celdensity and the literal nonperiodic
projection trace. No new measure or independent spectral assumption is
introduced for the trace. The normalized Haar density is retained. -/
theorem exists_regularizedCutoff_spectralTrace
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (N A : ℕ) (hI : ∀ n ∈ I, n ≤ N)
    (hs : ∀ n ∈ I, ∀ a ∈ s n, lInfinityDist a 0 ≤ A)
    (hη : ∀ n ∈ I, ∀ a ∈ s n, 0 ≤ η n a)
    (hsum : ∀ n ∈ I, ∑ a ∈ s n, η n a = 1)
    (K : ℝ) (hK : ∀ n ∈ I, ‖CumulativePhysicalOrthogonality.dyadicObservable
      D hfinite n‖ ^ 2 ≤ K) :
    let R := 2 ^ N + 2 * A
    let V := regularizedCutoff D hfinite I s η
    let P := covariancePolynomial (frequencyBox R) (covarianceCoefficient D V)
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      ν = volume.withDensity (fun x => ENNReal.ofReal (P x).re) ∧
      (∀ x, (volume : Measure Torus) {x} = 0 → ν {x} = 0) ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V,translateLp D 2 z V⟫_ℂ) ∧
      (∀ x, 0 ≤ (P x).re ∧
        (P x).re ≤ (((2 * R + 1) ^ 2 : ℕ) : ℝ) * ((I.card : ℝ) * K)) ∧
      (‖(forwardGradient D).range.topologicalClosure.starProjection
          (streamCurrentOne D V)‖^2 +
       ‖(forwardGradient D).range.topologicalClosure.starProjection
          (streamCurrentTwo D V)‖^2 = ∫ x, transverseSymbol x ∂ν) := by
  dsimp only
  obtain ⟨ν,hν,hmeasure,hmom,hbounds⟩ :=
    exists_regularizedCutoff_spectralMeasure S hfinite I s η N A hI hs hη hsum K hK
  let _ : IsFiniteMeasure ν := hν
  let V := regularizedCutoff D hfinite I s η
  have hchar (z : Lattice) :
      (∫ x, character z x ∂ν) = ⟪V,translateLp D 2 z V⟫_ℂ := by
    rw [character,hmom,
      regularizedCutoff_covarianceCoefficient_eq_inner D hfinite I s η,
      frequencyLattice_latticeFrequency]
  refine ⟨ν,hν,hmeasure,?_,hchar,hbounds,?_⟩
  · intro x hx
    rw [hmeasure]
    exact withDensity_absolutelyContinuous _ _ hx
  · let m : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hm (n : ℕ) : 0 < m n := by dsimp [m]; positivity
    have hm0 : Filter.Tendsto m Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact projection_trace_eq_spectralIntegral D V ν hchar m hm hm0


/-- Representatives on a fundamental domain of the unit torus. -/
def unitRepresentative (x : Torus) : Fin 2 → ℝ :=
  (measurableEquivPiIoc (fun _ : Fin 2 => (0 : ℝ)) x).1

theorem measurable_unitRepresentative : Measurable unitRepresentative :=
  measurable_subtype_coe.comp (measurableEquivPiIoc _).measurable

theorem unitRepresentative_injective : Function.Injective unitRepresentative := by
  intro x y h
  apply (measurableEquivPiIoc (fun _ : Fin 2 => (0 : ℝ))).injective
  exact Subtype.ext h

theorem map_unitRepresentative :
    Measure.map unitRepresentative (volume : Measure Torus) =
      (volume : Measure (Fin 2 → ℝ)).restrict
        {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
  let a : Fin 2 → ℝ := fun _ => 0
  change Measure.map (Subtype.val ∘ measurableEquivPiIoc a) _ = _
  rw [← Measure.map_map measurable_subtype_coe (measurableEquivPiIoc a).measurable,
    (measurePreserving_equivPiIoc a).map_eq]
  simpa [a] using
    (map_comap_subtype_coe
      (MeasurableSet.univ_pi' (fun i : Fin 2 => measurableSet_Ioc
        (a := a i) (b := a i + 1))) (volume : Measure (Fin 2 → ℝ)))

theorem torus_volume_singleton (x : Torus) :
    (volume : Measure Torus) {x} = 0 := by
  have hpre : unitRepresentative ⁻¹' {unitRepresentative x} = {x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact unitRepresentative_injective.eq_iff
  have h := congrArg (fun μ : Measure (Fin 2 → ℝ) => μ {unitRepresentative x})
    map_unitRepresentative
  rw [Measure.map_apply measurable_unitRepresentative (measurableSet_singleton _),
    hpre, Measure.restrict_apply (measurableSet_singleton _)] at h
  exact h.trans (measure_mono_null Set.inter_subset_left (measure_singleton _))

/-- Angular representatives, on the fundamental domain (0,2π] in each
direction. This choice retains normalized Haar measure. -/
def angularRepresentative (x : Torus) : Fin 2 → ℝ :=
  (2 * Real.pi) • unitRepresentative x

theorem measurable_angularRepresentative : Measurable angularRepresentative :=
  measurable_unitRepresentative.const_smul (2 * Real.pi)

theorem map_angularRepresentative :
    Measure.map angularRepresentative (volume : Measure Torus) =
      ENNReal.ofReal ((2 * Real.pi)^2)⁻¹ •
        (volume : Measure (Fin 2 → ℝ)).restrict
          {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (2 * Real.pi)} := by
  let r : ℝ := 2 * Real.pi
  have hr : 0 < r := by dsimp [r]; positivity
  let A : Set (Fin 2 → ℝ) := {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}
  let B : Set (Fin 2 → ℝ) := {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) r}
  have hpre : (r • ·) ⁻¹' B = A := by
    ext x
    change (∀ i, (r • x) i ∈ Set.Ioc (0 : ℝ) r) ↔
      ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1
    simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Ioc,
      mul_pos_iff_of_pos_left hr]
    constructor
    · intro h i
      exact ⟨(h i).1, (mul_le_mul_iff_of_pos_left hr).mp (by simpa using (h i).2)⟩
    · intro h i
      exact ⟨(h i).1, by simpa using mul_le_mul_of_nonneg_left (h i).2 hr.le⟩
  change Measure.map ((r • ·) ∘ unitRepresentative) _ =
    ENNReal.ofReal (r^2)⁻¹ • (volume : Measure (Fin 2 → ℝ)).restrict B
  rw [← Measure.map_map (measurable_const_smul r) measurable_unitRepresentative,
    map_unitRepresentative]
  ext s hs
  rw [Measure.map_apply (measurable_const_smul r) hs,
    Measure.restrict_apply (hs.preimage (measurable_const_smul r)),
    Measure.smul_apply, Measure.restrict_apply hs]
  change (volume : Measure (Fin 2 → ℝ)) ((r • ·) ⁻¹' s ∩ A) =
    ENNReal.ofReal (r^2)⁻¹ * volume (s ∩ B)
  rw [← hpre, ← Set.preimage_inter,
    Measure.addHaar_preimage_smul volume hr.ne']
  simp [abs_of_nonneg (by positivity : 0 ≤ (r^2)⁻¹)]

/-- The density and its trace are carried by a measure without atoms. -/
theorem regularizedCutoff_spectralMeasure_noAtoms
    (P : Torus → ℂ) (ν : Measure Torus)
    (hν : ν = volume.withDensity (fun x => ENNReal.ofReal (P x).re)) :
    ∀ x : Torus, ν {x} = 0 := by
  intro x
  rw [hν]
  exact withDensity_absolutelyContinuous _ _ (torus_volume_singleton x)


/-- The angular character with the manuscript's Fourier convention. -/
def angularCharacter (z : Lattice) (θ : Fin 2 → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((z.1 : ℂ) * (θ 0 : ℂ) +
    (z.2 : ℂ) * (θ 1 : ℂ)))

/-- The inverse map, understood modulo the periods on the entire plane. -/
def angleToTorus (θ : Fin 2 → ℝ) : Torus :=
  fun i => ((θ i / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem measurable_angleToTorus : Measurable angleToTorus := by
  apply measurable_pi_lambda
  intro i
  exact AddCircle.measurable_mk'.comp ((measurable_pi_apply i).div_const _)

theorem angleToTorus_angularRepresentative (x : Torus) :
    angleToTorus (angularRepresentative x) = x := by
  let a : Fin 2 → ℝ := fun _ => 0
  have h := (measurableEquivPiIoc a).symm_apply_apply x
  rw [coe_symm_measurableEquivPiIoc_apply] at h
  funext i
  change (((2 * Real.pi * unitRepresentative x i) / (2 * Real.pi) : ℝ) :
    UnitAddCircle) = x i
  rw [mul_div_cancel_left₀ _ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)]
  exact congrFun h i

theorem character_angleToTorus (z : Lattice) (θ : Fin 2 → ℝ) :
    character z (angleToTorus θ) = angularCharacter z θ := by
  unfold character angularCharacter angleToTorus
  simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,
    latticeFrequency,Matrix.cons_val_zero,Matrix.cons_val_one,fourier_coe_apply]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem angularCharacter_angularRepresentative (z : Lattice) (x : Torus) :
    angularCharacter z (angularRepresentative x) = character z x := by
  rw [← character_angleToTorus,angleToTorus_angularRepresentative]

/-- Fourier moments are transported with no multiplicative factor in the
spectral measure itself. The Jacobian is in the normalized Lebesgue density. -/
theorem integral_angularCharacter_map (ν : Measure Torus) (z : Lattice) :
    (∫ θ, angularCharacter z θ ∂Measure.map angularRepresentative ν) =
      ∫ x, character z x ∂ν := by
  have hm : Measurable (angularCharacter z) := by
    unfold angularCharacter
    fun_prop
  rw [integral_map measurable_angularRepresentative.aemeasurable
    hm.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ (angularCharacter_angularRepresentative z)

/-- The pushed-forward density with respect to the normalized angular
Lebesgue measure, without assuming a density transformation theorem. -/
theorem map_angularRepresentative_withDensity
    (P : Torus → ℝ≥0∞) (hP : Measurable P) :
    Measure.map angularRepresentative ((volume : Measure Torus).withDensity P) =
      (Measure.map angularRepresentative (volume : Measure Torus)).withDensity
        (fun θ => P (angleToTorus θ)) := by
  ext s hs
  rw [Measure.map_apply measurable_angularRepresentative hs,
    withDensity_apply _ (hs.preimage measurable_angularRepresentative),
    withDensity_apply _ hs]
  have hQ : Measurable (fun θ => P (angleToTorus θ)) :=
    hP.comp measurable_angleToTorus
  rw [← lintegral_indicator hs,
    lintegral_map (hQ.indicator hs) measurable_angularRepresentative,
    ← lintegral_indicator (hs.preimage measurable_angularRepresentative)]
  apply lintegral_congr
  intro x
  by_cases hx : angularRepresentative x ∈ s
  · simp [Set.indicator_of_mem,hx,angleToTorus_angularRepresentative]
  · simp [Set.indicator_of_notMem,hx]

/-- Literal angular Laplacian and source symbols. The negative character
convention is retained; its squared moduli are the same as in the paper. -/
def angularLambda (θ : Fin 2 → ℝ) : ℝ :=
  ‖angularCharacter (-step 0) θ - 1‖^2 +
    ‖angularCharacter (-step 1) θ - 1‖^2

def angularNumerator (θ : Fin 2 → ℝ) : ℝ :=
  ‖(angularCharacter (-step 1) θ - 1) *
    (angularCharacter (-step 0) θ + 1)‖^2 +
  ‖(angularCharacter (-step 0) θ - 1) *
    (angularCharacter (-step 1) θ + 1)‖^2

def angularTransverse (θ : Fin 2 → ℝ) : ℝ :=
  angularNumerator θ / angularLambda θ

theorem angularTransverse_angularRepresentative (x : Torus) :
    angularTransverse (angularRepresentative x) = transverseSymbol x := by
  unfold angularTransverse angularNumerator angularLambda transverseSymbol numerator lambda
  simp only [angularCharacter_angularRepresentative,finiteSymbol_one_apply,
    finiteSymbol_two_apply,neg_mul,norm_neg]

theorem integral_angularTransverse_map (ν : Measure Torus) :
    (∫ θ, angularTransverse θ ∂Measure.map angularRepresentative ν) =
      ∫ x, transverseSymbol x ∂ν := by
  have hm : Measurable angularTransverse := by
    unfold angularTransverse angularNumerator angularLambda angularCharacter
    fun_prop
  rw [integral_map measurable_angularRepresentative.aemeasurable
    hm.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ angularTransverse_angularRepresentative

end

end SquareIce.Analysis.O2ActualSpectralExistence
