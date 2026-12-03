import SquareIce.Analysis.O2NativeCelwideSpectral
import SquareIce.Components.CoherentWindowChangingBand

/-!
# Native wide-scale variance bounds on the actual nonperiodic field

This module keeps two genuinely different estimates separate.  For every
finite regularized dyadic cutoff, the constructed nonperiodic spectral measure
has the exact covariance trace and its transverse energy is at most four times
the additive physical second moment.  For the *unregularized* initial dyadic
window, the native component-radius/circuit estimate gives a lower bound on
that physical moment after averaging over the two checkerboard phases.

The second theorem is not the fixed-ratio `celwide` logarithmic lower bound.
In particular, no positive lower bound is asserted after deleting the actual
Dirichlet integral from the transverse sandwich.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2NativeCelwideVariance

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentWindowChangingBand
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.CumulativeQaddUpper
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open SquareIce.Analysis.O2ActualSpectralExistence
open SquareIce.Analysis.O2NativeCelwideSpectral

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Point mass at zero is the identity averaging operator on the actual
stationary Hilbert space. -/
theorem regularizedBand_zeroAverage (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) :
    regularizedBand D hfinite (fun _ => {0}) (fun _ _ => 1) n =
      dyadicObservable D hfinite n := by
  simp [regularizedBand, averageObservable, translateLp_zero]

/-- The intact initial dyadic window is the unregularized sum of its actual
native bands. -/
theorem regularizedCutoff_zeroAverage (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) :
    regularizedCutoff D hfinite I (fun _ => {0}) (fun _ _ => 1) =
      ∑ n ∈ I, dyadicObservable D hfinite n := by
  simp [regularizedCutoff, regularizedBand_zeroAverage]

/-- The odd phase-one anchor at which the native rooted-circuit estimate is
stated. -/
def phaseOneRoot : OddFaceIndex :=
  ⟨0 - phaseAnchor (1 : Phase), by
    norm_num [phaseOneAnchor, OddFace, Int.odd_iff]⟩

@[simp] theorem phaseOneRoot_val :
    (phaseOneRoot : Lattice) = 0 - phaseAnchor (1 : Phase) := rfl

/-- One original-phase second moment is bounded by twice the exact
phase-averaged Hilbert-space mass.  The other phase is not discarding a
negative term: its integral of a square is nonnegative. -/
theorem originalSecondMoment_le_two_mul_dyadic_norm_sq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (i : OddFaceIndex)
    (hi : i.1 = 0 - phaseAnchor (1 : Phase)) :
    (∫ ω, (AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) i.1 ω) ^ 2 ∂D.π) ≤
        2 * ‖dyadicObservable D hfinite n‖ ^ 2 := by
  rw [hi, dyadic_norm_sq_eq_originalPhaseAverage]
  have hzero : 0 ≤ ∫ ω, (AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand D hfinite n)
        (0 - phaseAnchor (0 : Phase)) ω) ^ 2 ∂D.π :=
    integral_nonneg (fun ω => sq_nonneg _)
  linarith

/-- **Actual native circuit/window lower bound on the augmented initial
cutoff.**  The left side is the literal supplied crossing-arm radius tail.
The estimate uses the whole initial window and retains its exact zero-average
averaging convention. -/
theorem native_initialWindow_secondMoment_circuit_lower
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (S : CoherentE3Input D)
    (N : ℕ) (hN : 6 ≤ N) :
    (1 - (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta)) / 2 ≤
      ‖regularizedCutoff D (actualOddFiniteField D E hradius)
        (Finset.range (N + 1)) (fun _ => {0}) (fun _ _ => 1)‖ ^ 2 := by
  let hfinite := actualOddFiniteField D E hradius
  let q : ℝ := 1 - (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta)
  have hcircuit : q ≤ ∑ n ∈ Finset.range (N + 1),
      ∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) phaseOneRoot.1 ω) ^ 2 ∂D.π := by
    exact one_sub_radiusTail_le_sum_integral_normalizedValue_sq
      S hfinite E hradius phaseOneRoot N hN
  have hsum : (∑ n ∈ Finset.range (N + 1),
      ∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) phaseOneRoot.1 ω) ^ 2 ∂D.π) ≤
      2 * ∑ n ∈ Finset.range (N + 1), ‖dyadicObservable D hfinite n‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun n _hn =>
      originalSecondMoment_le_two_mul_dyadic_norm_sq D hfinite n phaseOneRoot rfl)
  have hnorm : ‖regularizedCutoff D hfinite (Finset.range (N + 1))
      (fun _ => {0}) (fun _ _ => 1)‖ ^ 2 =
      ∑ n ∈ Finset.range (N + 1), ‖dyadicObservable D hfinite n‖ ^ 2 := by
    rw [norm_regularizedCutoff_sq_eq_sum S hfinite]
    apply Finset.sum_congr rfl
    intro n _hn
    rw [regularizedBand_zeroAverage]
  change q / 2 ≤ _
  rw [hnorm]
  dsimp only [q] at hcircuit
  linarith

/-- The actual nonperiodic density and covariance trace, with the transverse
energy bounded above by the additive finite-component second moment.  No
spectral measure, product-law or periodic approximation is introduced. -/
theorem exists_native_regularizedCutoff_transverseVarianceUpper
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
    let hfinite := actualOddFiniteField D E hradius
    let R := 2 ^ N + 2 * A
    let V := regularizedCutoff D hfinite I s η
    let P := covariancePolynomial (frequencyBox R) (covarianceCoefficient D V)
    ∃ K : ℝ, 0 < K ∧ ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      ν = volume.withDensity (fun x => ENNReal.ofReal (P x).re) ∧
      (∀ x, (volume : Measure Torus) {x} = 0 → ν {x} = 0) ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ) ∧
      (∀ x, 0 ≤ (P x).re ∧
        (P x).re ≤ (((2 * R + 1) ^ 2 : ℕ) : ℝ) * ((I.card : ℝ) * K)) ∧
      4 * ‖V‖ ^ 2 - (∫ x, lambda x ∂ν) / 2 ≤
        ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentOne D V)‖ ^ 2 +
          ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentTwo D V)‖ ^ 2 ∧
      ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentOne D V)‖ ^ 2 +
          ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentTwo D V)‖ ^ 2 ≤ 4 * ((I.card : ℝ) * K) := by
  dsimp only
  obtain ⟨K, hKpos, hK⟩ := exists_native_dyadic_secondMoment_bound
    D E hradius hcross S
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨ν, hνfin, hνdensity, hAC, hchar, hbounds, htrace⟩ :=
    exists_regularizedCutoff_spectralTrace S hfinite I s η N A hI hs hη hsum K
      (fun n _hn => hK n)
  let _ : IsFiniteMeasure ν := hνfin
  let V := regularizedCutoff D hfinite I s η
  have hmass : ν.real Set.univ = ‖V‖ ^ 2 := by
    have hre := congrArg (RCLike.re : ℂ → ℝ) (hchar (0 : Lattice))
    simpa only [character_zero, translateLp_zero, integral_const,
      Complex.real_smul, mul_one, RCLike.re_to_complex, Complex.ofReal_re,
      inner_self_eq_norm_sq, V] using hre
  have hzero : ν {0} = 0 := hAC 0 (torus_volume_singleton 0)
  have hb := integral_transverseSymbol_bounds ν hzero
  rw [← htrace, hmass] at hb
  have hmoment : ‖V‖ ^ 2 ≤ (I.card : ℝ) * K := by
    exact norm_regularizedCutoff_sq_le S hfinite I s η hη hsum K (fun n _hn => hK n)
  have hupper : 4 * ‖V‖ ^ 2 ≤ 4 * ((I.card : ℝ) * K) :=
    mul_le_mul_of_nonneg_left hmoment (by norm_num)
  exact ⟨K, hKpos, ν, hνfin, hνdensity, hAC, hchar, hbounds,
    hb.1, hb.2.trans hupper⟩

end

end SquareIce.Analysis.O2NativeCelwideVariance
