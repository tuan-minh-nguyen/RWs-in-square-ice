import SquareIce.Analysis.O3CelwideConditionalProjectionOrthogonality
import SquareIce.Analysis.O2NativeCelwideSpectral

/-!
# Native disjoint-shell orthogonality and massive defect client

The shells below are built from the literal `actualOddFiniteField`, not from a
finite sign model.  The two cancellation conclusions are new consequences of
the parent module.  The quantitative field/stream defect statement is the
previously proved regularized-cutoff budget, retained with its actual native
moment and geometric hypotheses.  No `celref` or full `celstationary` claim
is made.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory InnerProductSpace RCLike Filter
open Classical

namespace SquareIce.Analysis.O3CelwideConditionalProjectionOrthogonalityClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2HodgeProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2NativeCelwideSpectral
open SquareIce.Analysis.O3CelwideConditionalProjectionOrthogonality

noncomputable section

/-- On any two disjoint shells of the actual native full-plane field, both
manuscript projected currents are orthogonal in the zero-mass limit.  On the
first shell, the genuine massive field/stream defect has the source-backed
linear-mass bound.  The constants retain the physical covariance support,
band count and unaveraged-band second-moment cap. -/
theorem actual_disjoint_shell_projected_orthogonality_and_massive_defect
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (I J : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hIJ : ∀ m ∈ I, ∀ n ∈ J, m ≠ n)
    (N A : ℕ) (hI : ∀ n ∈ I, n ≤ N)
    (hs : ∀ n ∈ I, ∀ a ∈ s n, lInfinityDist a 0 ≤ A)
    (hη : ∀ n ∈ I, ∀ a ∈ s n, 0 ≤ η n a)
    (hsum : ∀ n ∈ I, ∑ a ∈ s n, η n a = 1)
    (mass : ℕ → ℝ) (hmass : ∀ n, 0 < mass n) (hmass0 : Tendsto mass atTop (𝓝 0))
    (a b : ℂ) :
    let hfinite := actualOddFiniteField D E hradius
    (⟪(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentOne D (regularizedCutoff D hfinite I s η)),
      (forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentOne D (regularizedCutoff D hfinite J s η))⟫_ℂ = 0 ∧
     ⟪(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentTwo D (regularizedCutoff D hfinite I s η)),
      (forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentTwo D (regularizedCutoff D hfinite J s η))⟫_ℂ = 0) ∧
    ∃ K : ℝ, 0 < K ∧
      let ψ := regularizedCutoff D hfinite I s η
      let Y := streamCurrent D ψ a b
      let B := (forwardGradient D).range.topologicalClosure.starProjection Y
      let μ := mass 0
      0 < μ ∧
      ‖B - forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint Y))‖ ^ 2 +
        ‖Y - B - curlGradient D (walkResolvent D 2 μ ((curlGradient D).adjoint Y))‖ ^ 2 ≤
        32 * μ * (((2 * (2 ^ N + 2 * A) + 1) ^ 2 : ℕ) : ℝ) *
          ((I.card : ℝ) * K) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  dsimp only
  constructor
  · exact ⟨inner_starProjection_streamCurrentOne_regularizedCutoff_eq_zero_of_disjoint
      S (actualOddFiniteField D E hradius) I J s η hIJ mass hmass hmass0,
    inner_starProjection_streamCurrentTwo_regularizedCutoff_eq_zero_of_disjoint
      S (actualOddFiniteField D E hradius) I J s η hIJ mass hmass hmass0⟩
  · obtain ⟨K, hKpos, hbound⟩ := exists_native_regularizedCutoff_projectionErrors
      D E hradius hcross S I s η N A hI hs hη hsum (hmass 0) a b
    exact ⟨K, hKpos, hmass 0, hbound⟩

end
end SquareIce.Analysis.O3CelwideConditionalProjectionOrthogonalityClient
