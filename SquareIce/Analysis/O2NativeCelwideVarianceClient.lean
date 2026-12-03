import SquareIce.Analysis.O2NativeCelwideVariance

set_option maxHeartbeats 800000

/-! Native consumers of the actual wide-scale variance stages. -/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2NativeCelwideVarianceClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2RegularizedHigherMoments
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open SquareIce.Analysis.O2NativeCelwideSpectral
open SquareIce.Analysis.O2NativeCelwideVariance

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The exact nonperiodic spectral client for the intact initial window.  The
lower line is deliberately `2*q - lambda/2`, not an unsupported positive `ch`
bound.  The upper line is the actual finite-component moment budget. -/
theorem native_initialWindow_transverse_spectral_client
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (N : ℕ) (hN : 6 ≤ N) :
    let hfinite := actualOddFiniteField D E hradius
    let q : ℝ := 1 - (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta)
    let V := regularizedCutoff D hfinite (Finset.range (N + 1))
      (fun _ => {0}) (fun _ _ => 1)
    ∃ K : ℝ, 0 < K ∧ ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ) ∧
      q / 2 ≤ ν.real Set.univ ∧
      2 * q - (∫ x, lambda x ∂ν) / 2 ≤
        ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentOne D V)‖ ^ 2 +
          ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentTwo D V)‖ ^ 2 ∧
      ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentOne D V)‖ ^ 2 +
          ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentTwo D V)‖ ^ 2 ≤ 4 * ((N + 1 : ℕ) * K) := by
  dsimp only
  let hfinite := actualOddFiniteField D E hradius
  let q : ℝ := 1 - (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta)
  let V := regularizedCutoff D hfinite (Finset.range (N + 1))
    (fun _ => {0}) (fun _ _ => 1)
  have hI : ∀ n ∈ Finset.range (N + 1), n ≤ N := by
    intro n hn
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have hs : ∀ n ∈ Finset.range (N + 1), ∀ a ∈ ({0} : Finset Lattice),
      lInfinityDist a 0 ≤ (0 : ℕ) := by
    intro n _hn a ha
    rw [Finset.mem_singleton.mp ha]
    norm_num [lInfinityDist]
  have hη : ∀ n ∈ Finset.range (N + 1), ∀ a ∈ ({0} : Finset Lattice),
      0 ≤ (fun _ _ => (1 : ℝ)) n a := by
    intro n _hn a _ha
    exact zero_le_one
  have hsum : ∀ n ∈ Finset.range (N + 1),
      ∑ a ∈ ({0} : Finset Lattice), (fun _ _ => (1 : ℝ)) n a = 1 := by
    intro n _hn
    simp
  obtain ⟨K, hKpos, ν, hνfin, _hνdensity, _hAC, hchar, _hbounds, hlow, hupp⟩ :=
    exists_native_regularizedCutoff_transverseVarianceUpper D E hradius hcross S
      (Finset.range (N + 1)) (fun _ => {0}) (fun _ _ => 1) N 0 hI hs hη hsum
  let _ : IsFiniteMeasure ν := hνfin
  have hraw : q / 2 ≤ ‖V‖ ^ 2 := by
    exact native_initialWindow_secondMoment_circuit_lower D E hradius S N hN
  have hmass : ν.real Set.univ = ‖V‖ ^ 2 := by
    have hre := congrArg (RCLike.re : ℂ → ℝ) (hchar (0 : Lattice))
    simpa only [character_zero, translateLp_zero, integral_const,
      Complex.real_smul, mul_one, RCLike.re_to_complex, Complex.ofReal_re,
      inner_self_eq_norm_sq, V] using hre
  have hraw' : q ≤ 2 * ‖V‖ ^ 2 := by linarith
  have hupper : ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentOne D V)‖ ^ 2 +
      ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentTwo D V)‖ ^ 2 ≤ 4 * ((N + 1 : ℕ) * K) := by
    simpa only [Finset.card_range, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, Nat.cast_zero, mul_zero, add_zero] using hupp
  refine ⟨K, hKpos, ν, hνfin, hchar, ?_, ?_, hupper⟩
  · rw [hmass]
    exact hraw
  · linarith

/-- The actual regularized finite-component observable has the manuscript's
`sqrt |I|` normalization at every prescribed even exponent. -/
theorem native_regularizedCutoff_evenMoment_client
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (q : ℕ) (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hI : ∀ n ∈ I, 2 ≤ n)
    (hη : ∀ n ∈ I, ∀ a ∈ s n, 0 ≤ η n a)
    (hsum : ∀ n ∈ I, ∑ a ∈ s n, η n a = 1) :
    ∃ C : ℝ, 0 < C ∧
      (eLpNorm (regularizedCutoff D (actualOddFiniteField D E hradius) I s η)
        (((2 * (q + 1) : ℕ) : ℝ≥0∞)) (law D)).toReal ≤
        C * Real.sqrt (I.card : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := exists_regularizedCutoff_eLpNorm_bound
    D S E hcross (actualOddFiniteField D E hradius) q
  exact ⟨C, hCpos, hC I s η (((2 * (q + 1) : ℕ) : ℝ≥0∞)) le_rfl hI hη hsum⟩

end

end SquareIce.Analysis.O2NativeCelwideVarianceClient
