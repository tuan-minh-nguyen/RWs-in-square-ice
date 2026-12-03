import SquareIce.Analysis.O2NativeCelwideLogAssembly

/-!
# Native consumer of the fixed-ratio logarithmic spectral assembly

The final implication discharges the large-window linear growth estimate only
when the stated combined regularization/Dirichlet budget is supplied.  No
probability, geometry, or smallness premise is manufactured in this client.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2NativeCelwideLogAssemblyClient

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
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open SquareIce.Analysis.O2NativeCelwideLogAssembly

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Full downstream client of the native shell and spectral stages.  After
constructing the actual spectral measure, the last implication may be used
with any explicit constant `Cerr` dominating `2δ+(∫λdν)/4` and any window
wide enough to absorb that constant.  The conclusion is literally the scalar
`c' * L ≤ P/2 ≤ C' * L` estimate; the theorem does not assert that `Cerr` or
the required window is available. -/
theorem exists_native_fixedRatio_transverse_linear_client
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (n m N A : ℕ) (hnm : n ≤ m)
    (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hI : ∀ M ∈ Finset.Ico n m, M ≤ N)
    (hs : ∀ M ∈ Finset.Ico n m, ∀ a ∈ s M, lInfinityDist a 0 ≤ A)
    (hη : ∀ M ∈ Finset.Ico n m, ∀ a ∈ s M, 0 ≤ η M a)
    (hsum : ∀ M ∈ Finset.Ico n m, ∑ a ∈ s M, η M a = 1)
    (c δ : ℝ) (hc : 0 < c)
    (hshell : ∀ j < (m - n) / 7, c ≤
      ‖∑ k ∈ fixedRatioBlock n j,
        dyadicObservable D (actualOddFiniteField D E hradius) k‖ ^ 2)
    (hclose : ‖(∑ k ∈ Finset.Ico n m,
        dyadicObservable D (actualOddFiniteField D E hradius) k) -
      regularizedCutoff D (actualOddFiniteField D E hradius)
        (Finset.Ico n m) s η‖ ^ 2 ≤ δ) :
    let hfinite := actualOddFiniteField D E hradius
    let V := regularizedCutoff D hfinite (Finset.Ico n m) s η
    let P := ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentOne D V)‖ ^ 2 +
      ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentTwo D V)‖ ^ 2
    let L := Real.log (dyadicScale m / dyadicScale n)
    ∃ K : ℝ, 0 < K ∧ ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ) ∧
      4 * ‖V‖ ^ 2 - (∫ x, lambda x ∂ν) / 2 ≤ P ∧
      (c / Real.log 128 * L - c) - 2 * δ - (∫ x, lambda x ∂ν) / 4 ≤ P / 2 ∧
      P / 2 ≤ (2 * K / Real.log 2) * L ∧
      (∀ {Cerr : ℝ}, 2 * δ + (∫ x, lambda x ∂ν) / 4 ≤ Cerr →
        2 * (c + Cerr) ≤ (c / Real.log 128) * L →
        (c / (2 * Real.log 128)) * L ≤ P / 2) := by
  dsimp only
  let hfinite := actualOddFiniteField D E hradius
  let V := regularizedCutoff D hfinite (Finset.Ico n m) s η
  let P := ‖(forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentOne D V)‖ ^ 2 +
    ‖(forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentTwo D V)‖ ^ 2
  let L := Real.log (dyadicScale m / dyadicScale n)
  obtain ⟨K, hK, ν, hνfin, hchar, hlow, hloglower, hlogupper⟩ :=
    exists_native_fixedRatio_transverse_log_sandwich D E hradius hcross S n m N A
      hnm s η hI hs hη hsum c δ hc.le hshell hclose
  let _ : IsFiniteMeasure ν := hνfin
  refine ⟨K, hK, ν, hνfin, hchar, hlow, hloglower, hlogupper, ?_⟩
  intro Cerr herrors hlarge
  have hlinear := transverse_linear_growth_of_error_budget (P := P / 2) (L := L)
    hc hloglower hlogupper herrors hlarge
  exact hlinear.2.1

end

end SquareIce.Analysis.O2NativeCelwideLogAssemblyClient
