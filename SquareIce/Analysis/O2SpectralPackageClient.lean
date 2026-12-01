import SquareIce.Analysis.O2SpectralTraceLimit
import SquareIce.Analysis.O2SpectralExistence
import SquareIce.Analysis.O2CutoffSpectralDensity
import SquareIce.Analysis.O2ActualSpectralExistence

/-! Literal clients for the spectral normalization, Fourier signs, massive
resolvent symbol and zero-mass transverse trace. No alternative statement is
proved in place of a source theorem. -/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory Set Filter UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2SpectralPackageClient

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.Analysis.O2SpectralExistence
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2ActualSpectralExistence
open SquareIce.Analysis.NonperiodicWalkEnergy
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.TorusLimit

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The finite Fourier polynomial has the literal signed moments, including
zero off its specified support. -/
example (s : Finset Frequency) (c : Frequency → ℂ) (m : Frequency) :
    (∫ x : Torus, mFourier m x * covariancePolynomial s c x) =
      if m ∈ s then c m else 0 :=
  integral_character_covariancePolynomial s c m

/-- The constructed finite measure is a density against normalized Haar
measure and has exactly the original Fourier coefficients. -/
example (s : Finset Frequency) (c : Frequency → ℂ)
    (hzero : ∀ z ∉ s, c z = 0) (hpos : PositiveCovariance c)
    (hs : s.image Neg.neg = s) (hc : ∀ z, c (-z) = conj (c z)) :
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      ν = volume.withDensity (fun x => ENNReal.ofReal (covariancePolynomial s c x).re) ∧
      ∀ z : Frequency, (∫ x, mFourier z x ∂ν) = c z :=
  exists_spectralMeasure_of_finiteCovariance s c hzero hpos hs hc

/-- The lattice box retains exactly `(2R+1)^2` frequencies. -/
example (R : ℕ) : (frequencyBox R).card = (2 * R + 1) ^ 2 :=
  frequencyBox_card R

/-- The actual Green-kernel Fourier transform is inverted by the literal
mass plus discrete-Laplacian symbol, with no extra normalization factor. -/
example {μ : ℝ} (hμ : 0 < μ) (x : Torus) :
    coefficientTransform (complexWalkKernel μ) x =
      ((μ : ℂ) + dirichletSymbol x)⁻¹ :=
  massive_transform_eq_inv hμ x

/-- The half-angle expression is the manuscript transverse multiplier. -/
example (x : Torus) (hx : lambda x ≠ 0) :
    transverseSymbol x = 4 * (1 -
      2 * (‖character (-step 0) x - 1‖^2 / 4) *
        (‖character (-step 1) x - 1‖^2 / 4) /
        (‖character (-step 0) x - 1‖^2 / 4 +
          ‖character (-step 1) x - 1‖^2 / 4)) :=
  transverseSymbol_halfAngle_form x hx

/-- The only vanishing point of the discrete-Laplacian symbol is neutral
frequency zero; real division gives the prescribed zero value there. -/
example (x : Torus) : lambda x = 0 ↔ x = 0 := lambda_eq_zero_iff x

/-- With no atom at zero, the integrated trace retains both manuscript
bounds and the actual measure normalization. -/
example (ν : Measure Torus) [IsFiniteMeasure ν] (hν : ν {0} = 0) :
    4 * ν.real Set.univ - (∫ x, lambda x ∂ν) / 2 ≤
      (∫ x, transverseSymbol x ∂ν) ∧
    (∫ x, transverseSymbol x ∂ν) ≤ 4 * ν.real Set.univ :=
  integral_transverseSymbol_bounds ν hν

/-- The nonperiodic projection energy is the integral of the same literal
transverse multiplier, rather than a replacement raw-norm statement. -/
example (D : StationaryModel) (V : phaseH D)
    (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0)) :
    ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentOne D V)‖^2 +
      ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentTwo D V)‖^2 = ∫ x, transverseSymbol x ∂ν :=
  projection_trace_eq_spectralIntegral D V ν hν m hm hm0

/-- Angular Haar measure is exactly `(2π)⁻²` times restricted Lebesgue
measure on the stated fundamental domain. -/
example :
    Measure.map angularRepresentative (volume : Measure Torus) =
      ENNReal.ofReal ((2 * Real.pi)^2)⁻¹ •
        (volume : Measure (Fin 2 → ℝ)).restrict
          {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (2 * Real.pi)} :=
  map_angularRepresentative

/-- The same constructed measure supplies the actual Fourier moments and the
nonperiodic transverse projection trace, with every geometric/averaging
hypothesis retained literally. -/
example {D : StationaryModel} (S : CoherentE3Input D)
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
          (streamCurrentTwo D V)‖^2 = ∫ x, transverseSymbol x ∂ν) :=
  exists_regularizedCutoff_spectralTrace S hfinite I s η N A hI hs hη hsum K hK

/-- Angular integration transports the literal transverse trace without a
spurious Jacobian factor in the spectral measure. -/
example (ν : Measure Torus) :
    (∫ θ, angularTransverse θ ∂Measure.map angularRepresentative ν) =
      ∫ x, transverseSymbol x ∂ν :=
  integral_angularTransverse_map ν

end

end SquareIce.Analysis.O2SpectralPackageClient
