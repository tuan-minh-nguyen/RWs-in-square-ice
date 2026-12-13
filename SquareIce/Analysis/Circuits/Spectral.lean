import SquareIce.Analysis.SpectralEstimates.ActualSpectralExistence
import SquareIce.Analysis.SpectralEstimates.CutoffProjectionErrors

/-!
# Native wide-interval spectral and comparison-field budgets

This module discharges the separate second-moment and finite-component
premises of the actual regularized-cutoff spectral and projection theorems.
It uses the literal full-plane odd-seed field obtained from the native radius
circuit interface. The nonperiodic Fourier measure, the transverse
projection trace and the two massive comparison fields are unchanged.

The explicit factor `(2 ^ N + 2 * A)^2 * I.card` is kept. In the wide-interval
application `N` is the top regularized dyadic level and `I.card` is the
logarithmic band count, so this is the `rho^2 * h` budget, not a new small-mass
or covariance hypothesis.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2NativeCelwideSpectral

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2HodgeProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ProjectionErrors
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.CumulativeQaddUpper
open SquareIce.Analysis.O2CoherentBandMoments
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.Analysis.O2ActualSpectralExistence
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open SquareIce.Analysis.NonperiodicWalkEnergy

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- A uniform second moment for every unaveraged native dyadic observable.
The `p = 1` case of the coherent physical-band theorem supplies the formerly
separate `hK` premise; `actualOddFiniteField` supplies its `hfinite` premise. -/
theorem exists_native_dyadic_secondMoment_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      ‖dyadicObservable D (actualOddFiniteField D E hradius) n‖ ^ 2 ≤ K := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨K, hKpos, hK⟩ :=
    coherent_exists_uniform_originalEvenMoment_allLevels_bound
      D E hradius hcross S 1
  refine ⟨K, hKpos, fun n => ?_⟩
  apply dyadic_norm_sq_le_of_originalSecondMoment_bound
  intro x
  simpa only [mul_one] using (hK n x).2

/-- The actual nonperiodic spectral measure and transverse trace, with no
additional spectral-measure, covariance-range or band-second-moment premise.
The constructed measure has a density, hence no atom at zero; the last identity
is the literal zero-mass transverse projection trace used in `celwide`. -/
theorem exists_native_regularizedCutoff_spectralTrace
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (N A : ℕ) (hI : ∀ n ∈ I, n ≤ N)
    (hs : ∀ n ∈ I, ∀ a ∈ s n, lInfinityDist a 0 ≤ A)
    (hη : ∀ n ∈ I, ∀ a ∈ s n, 0 ≤ η n a)
    (hsum : ∀ n ∈ I, ∑ a ∈ s n, η n a = 1) :
    ∃ K : ℝ, 0 < K ∧
      let hfinite := actualOddFiniteField D E hradius
      let R := 2 ^ N + 2 * A
      let V := regularizedCutoff D hfinite I s η
      let P := covariancePolynomial (frequencyBox R) (covarianceCoefficient D V)
      ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
        ν = volume.withDensity (fun x => ENNReal.ofReal (P x).re) ∧
        (∀ x, (volume : Measure Torus) {x} = 0 → ν {x} = 0) ∧
        (∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ) ∧
        (∀ x, 0 ≤ (P x).re ∧
          (P x).re ≤ (((2 * R + 1) ^ 2 : ℕ) : ℝ) * ((I.card : ℝ) * K)) ∧
        (‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentOne D V)‖ ^ 2 +
         ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentTwo D V)‖ ^ 2 = ∫ x, transverseSymbol x ∂ν) := by
  obtain ⟨K, hKpos, hK⟩ :=
    exists_native_dyadic_secondMoment_bound D E hradius hcross S
  let hfinite := actualOddFiniteField D E hradius
  refine ⟨K, hKpos, ?_⟩
  exact exists_regularizedCutoff_spectralTrace S hfinite I s η N A hI hs hη hsum K
    (fun n _hn => hK n)

/-- The manuscript's transverse-energy sandwich for the same actual spectral
measure. The lower term is the literal integrated Dirichlet symbol; the upper
bound identifies the total spectral mass with the physical second moment. -/
theorem exists_native_regularizedCutoff_transverseSandwich
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (N A : ℕ) (hI : ∀ n ∈ I, n ≤ N)
    (hs : ∀ n ∈ I, ∀ a ∈ s n, lInfinityDist a 0 ≤ A)
    (hη : ∀ n ∈ I, ∀ a ∈ s n, 0 ≤ η n a)
    (hsum : ∀ n ∈ I, ∑ a ∈ s n, η n a = 1) :
    let V := regularizedCutoff D (actualOddFiniteField D E hradius) I s η
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ) ∧
      4 * ‖V‖ ^ 2 - (∫ x, lambda x ∂ν) / 2 ≤
        ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentOne D V)‖ ^ 2 +
          ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentTwo D V)‖ ^ 2 ∧
      ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentOne D V)‖ ^ 2 +
          ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentTwo D V)‖ ^ 2 ≤ 4 * ‖V‖ ^ 2 := by
  dsimp only
  obtain ⟨K, _hKpos, ν, hνfin, _hνdensity, hAC, hchar, _hbounds, htrace⟩ :=
    exists_native_regularizedCutoff_spectralTrace D E hradius hcross S I s η N A
      hI hs hη hsum
  let _ : IsFiniteMeasure ν := hνfin
  let V := regularizedCutoff D (actualOddFiniteField D E hradius) I s η
  have hmass : ν.real Set.univ = ‖V‖ ^ 2 := by
    have hre := congrArg (RCLike.re : ℂ → ℝ) (hchar (0 : Lattice))
    simpa only [character_zero, translateLp_zero, integral_const,
      Complex.real_smul, mul_one, RCLike.re_to_complex, Complex.ofReal_re,
      inner_self_eq_norm_sq, V] using hre
  have hzero : ν {0} = 0 := hAC 0 (torus_volume_singleton 0)
  have hb := integral_transverseSymbol_bounds ν hzero
  rw [← htrace, hmass] at hb
  exact ⟨ν, hνfin, hchar, hb.1, hb.2⟩

/-- The two massive approximation errors of the literal nonperiodic
comparison fields, after discharging the native finite-component and uniform
band-moment inputs. The error is linear in `μ` and retains both the covariance
support loss and the number of retained bands. -/
theorem exists_native_regularizedCutoff_projectionErrors
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (N A : ℕ) (hI : ∀ n ∈ I, n ≤ N)
    (hs : ∀ n ∈ I, ∀ a ∈ s n, lInfinityDist a 0 ≤ A)
    (hη : ∀ n ∈ I, ∀ a ∈ s n, 0 ≤ η n a)
    (hsum : ∀ n ∈ I, ∑ a ∈ s n, η n a = 1)
    {μ : ℝ} (hμ : 0 < μ) (a b : ℂ) :
    ∃ K : ℝ, 0 < K ∧
      let ψ := regularizedCutoff D (actualOddFiniteField D E hradius) I s η
      let Y := streamCurrent D ψ a b
      let B := (forwardGradient D).range.topologicalClosure.starProjection Y
      ‖B - forwardGradient D
          (walkResolvent D 2 μ ((forwardGradient D).adjoint Y))‖ ^ 2 +
        ‖Y - B - curlGradient D
          (walkResolvent D 2 μ ((curlGradient D).adjoint Y))‖ ^ 2 ≤
        32 * μ * (((2 * (2 ^ N + 2 * A) + 1) ^ 2 : ℕ) : ℝ) *
          ((I.card : ℝ) * K) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  obtain ⟨K, hKpos, hK⟩ :=
    exists_native_dyadic_secondMoment_bound D E hradius hcross S
  let hfinite := actualOddFiniteField D E hradius
  refine ⟨K, hKpos, ?_⟩
  exact regularizedCutoff_projection_errors S hfinite I s η N A hI hs hη hsum K
    (fun n _hn => hK n) hμ a b

end

end SquareIce.Analysis.O2NativeCelwideSpectral
