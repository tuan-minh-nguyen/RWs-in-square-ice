import SquareIce.Analysis.O2SpectralExistence
import SquareIce.Analysis.O2CutoffSpectralDensity
import SquareIce.Analysis.O2RegularizedSymmetry
import SquareIce.Analysis.O2SpectralTraceLimit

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
  simp only [covarianceBox,Finset.mem_product,frequencyLattice,Finset.mem_Icc,Pi.neg_apply]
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
  rw [translateLp_zero,integral_ofReal] at h
  rw [h]
  rfl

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
    smul_eq_mul,inner_translate_frequency,← hc] at he
  simp_rw [← mul_assoc] at he
  rw [he]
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
  letI : IsFiniteMeasure ν := hν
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
  letI : IsFiniteMeasure ν := hν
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

end

end SquareIce.Analysis.O2ActualSpectralExistence
