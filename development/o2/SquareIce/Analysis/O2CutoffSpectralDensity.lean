import SquareIce.Analysis.NonperiodicFiniteRange
import SquareIce.Analysis.O2FiniteSpectralDensity
import SquareIce.Analysis.O2RegularizedCutoff

/-!
# Actual regularized cutoff spectral density estimate

The Fourier coefficients are the real covariance of the literal
checkerboard-phase observable. The covariance radius and second moment
are supplied by the coherent-component results, with no change of law.
The defining spectral moments of a positive finite spectral measure are
explicit hypotheses. Pending elaboration and axiom audit.
-/

open scoped BigOperators ENNReal InnerProduct InnerProductSpace ComplexConjugate
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2CutoffSpectralDensity

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.NonperiodicWalkEnergy
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

noncomputable section

-- Match the local normalization in Mathlib.Analysis.Fourier.AddCircleMulti.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


/-- The lattice identification used only for the torus frequencies. -/
def frequencyLattice (z : Frequency) : Lattice := (z 0, z 1)

def latticeFrequency (z : Lattice) : Frequency := ![z.1, z.2]

@[simp] theorem frequencyLattice_latticeFrequency (z : Lattice) :
    frequencyLattice (latticeFrequency z) = z := by
  rcases z with ⟨a,b⟩
  rfl

@[simp] theorem latticeFrequency_frequencyLattice (z : Frequency) :
    latticeFrequency (frequencyLattice z) = z := by
  funext i
  fin_cases i <;> rfl

theorem latticeFrequency_injective : Function.Injective latticeFrequency := by
  intro a b h
  simpa only [frequencyLattice_latticeFrequency] using congrArg frequencyLattice h

/-- The finite set of Fourier indices retains the exact lattice box size. -/
def frequencyBox (R : ℕ) : Finset Frequency :=
  (covarianceBox R).image latticeFrequency

@[simp] theorem frequencyBox_card (R : ℕ) :
    (frequencyBox R).card = (2 * R + 1) ^ 2 := by
  rw [frequencyBox, Finset.card_image_of_injective _ latticeFrequency_injective,
    covarianceBox_card]

theorem frequencyLattice_not_mem_box {R : ℕ} {z : Frequency}
    (hz : z ∉ frequencyBox R) : frequencyLattice z ∉ covarianceBox R := by
  intro h
  exact hz (Finset.mem_image.mpr ⟨frequencyLattice z, h,
    latticeFrequency_frequencyLattice z⟩)

/-- The actual covariance coefficients in the normalized torus convention. -/
def covarianceCoefficient (D : StationaryModel) (V : phaseH D)
    (z : Frequency) : ℂ :=
  (re ⟪V, translateLp D 2 (frequencyLattice z) V⟫_ℂ : ℝ)

theorem norm_covarianceCoefficient_le (D : StationaryModel) (V : phaseH D)
    (z : Frequency) : ‖covarianceCoefficient D V z‖ ≤ ‖V‖ ^ 2 := by
  rw [covarianceCoefficient, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ‖⟪V, translateLp D 2 (frequencyLattice z) V⟫_ℂ‖ :=
      RCLike.abs_re_le_norm _
    _ ≤ ‖V‖ * ‖translateLp D 2 (frequencyLattice z) V‖ := norm_inner_le_norm _ _
    _ = _ := by rw [norm_translateLp, pow_two]

theorem covarianceCoefficient_eq_zero_of_not_mem (D : StationaryModel)
    (V : phaseH D) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ lInfinityDist z 0 →
      re ⟪V, translateLp D 2 z V⟫_ℂ = 0)
    {z : Frequency} (hz : z ∉ frequencyBox R) :
    covarianceCoefficient D V z = 0 := by
  rw [covarianceCoefficient, hzero _ (covarianceRadius_le_dist_of_not_mem_box
    (frequencyLattice_not_mem_box hz)), Complex.ofReal_zero]

/-- Spectral inversion and the density bound on the actual nonperiodic
stationary action. The spectral measure hypothesis is only its defining
Fourier identity. -/
theorem finiteCovariance_spectralDensity (D : StationaryModel) (V : phaseH D)
    (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ lInfinityDist z 0 →
      re ⟪V, translateLp D 2 z V⟫_ℂ = 0)
    (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Frequency,
      (∫ x, mFourier z x ∂ν) = covarianceCoefficient D V z) :
    let P := covariancePolynomial (frequencyBox R) (covarianceCoefficient D V)
    (∀ f : C(Torus, ℂ), (∫ x, f x ∂ν) = ∫ x, f x * P x) ∧
      (∀ᵐ x ∂(volume : Measure Torus), 0 ≤ (P x).re) ∧
      ∀ x, (P x).re ≤ (((2 * R + 1) ^ 2 : ℕ) : ℝ) * ‖V‖ ^ 2 := by
  dsimp only
  have hz : ∀ z ∉ frequencyBox R, covarianceCoefficient D V z = 0 :=
    fun z h => covarianceCoefficient_eq_zero_of_not_mem D V R hzero h
  refine ⟨integral_eq_covariancePolynomial ν _ _ hz hν,
    ae_nonneg_covariancePolynomial ν _ _ hz hν, ?_⟩
  intro x
  simpa only [frequencyBox_card] using
    re_covariancePolynomial_le (frequencyBox R) (covarianceCoefficient D V)
      (‖V‖ ^ 2) (fun z _ => norm_covarianceCoefficient_le D V z) x

/-- The actual regularized interval with maximal native dyadic index N
and averaging support radius A has the required spectral bound, with
its number of levels explicit. The spectral measure is not replaced by
a periodic law. -/
theorem regularizedCutoff_spectralDensity
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (N A : ℕ) (hI : ∀ n ∈ I, n ≤ N)
    (hs : ∀ n ∈ I, ∀ a ∈ s n, lInfinityDist a 0 ≤ A)
    (hη : ∀ n ∈ I, ∀ a ∈ s n, 0 ≤ η n a)
    (hsum : ∀ n ∈ I, ∑ a ∈ s n, η n a = 1)
    (K : ℝ) (hK : ∀ n ∈ I, ‖CumulativePhysicalOrthogonality.dyadicObservable
      D hfinite n‖ ^ 2 ≤ K)
    (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Frequency, (∫ x, mFourier z x ∂ν) =
      covarianceCoefficient D (regularizedCutoff D hfinite I s η) z) :
    let R : ℕ := 2 ^ N + 2 * A
    let V := regularizedCutoff D hfinite I s η
    let P := covariancePolynomial (frequencyBox R) (covarianceCoefficient D V)
    (∀ f : C(Torus, ℂ), (∫ x, f x ∂ν) = ∫ x, f x * P x) ∧
      (∀ᵐ x ∂(volume : Measure Torus), 0 ≤ (P x).re) ∧
      ∀ x, (P x).re ≤ (((2 * R + 1) ^ 2 : ℕ) : ℝ) * ((I.card : ℝ) * K) := by
  dsimp only
  have h := finiteCovariance_spectralDensity D (regularizedCutoff D hfinite I s η)
    (2 ^ N + 2 * A) (regularizedCutoff_covarianceRange S hfinite I s η N A hI hs) ν hν
  refine ⟨h.1, h.2.1, fun x => (h.2.2 x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (norm_regularizedCutoff_sq_le S hfinite I s η hη hsum K hK) (by positivity)

end

end SquareIce.Analysis.O2CutoffSpectralDensity
