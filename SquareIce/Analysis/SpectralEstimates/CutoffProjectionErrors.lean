import SquareIce.Analysis.SpectralEstimates.RegularizedCutoff
import SquareIce.Analysis.SpectralEstimates.ProjectionErrors

/-! Quantitative mass errors for the actual regularized cutoff. -/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory InnerProductSpace ComplexConjugate RCLike
open Classical

namespace SquareIce.Analysis.O2RegularizedCutoff

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.O2CoherentBandMoments
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativeQaddUpper
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2HodgeProjection
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ProjectionErrors

noncomputable section

/-- The actual regularized comparison fields satisfy the quantitative
projection-error bound, using only the physical band
covariance and a uniform second moment of the unaveraged bands. -/
theorem regularizedCutoff_projection_errors
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (N A : ℕ) (hI : ∀ n ∈ I, n ≤ N)
    (hs : ∀ n ∈ I, ∀ a ∈ s n, lInfinityDist a 0 ≤ A)
    (hη : ∀ n ∈ I, ∀ a ∈ s n, 0 ≤ η n a)
    (hsum : ∀ n ∈ I, ∑ a ∈ s n, η n a = 1)
    (K : ℝ) (hK : ∀ n ∈ I, ‖dyadicObservable D hfinite n‖ ^ 2 ≤ K)
    {μ : ℝ} (hμ : 0 < μ) (a b : ℂ) :
    let ψ := regularizedCutoff D hfinite I s η
    let Y := streamCurrent D ψ a b
    let B := (forwardGradient D).range.topologicalClosure.starProjection Y
    ‖B - forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint Y))‖ ^ 2 +
      ‖Y - B - curlGradient D (walkResolvent D 2 μ ((curlGradient D).adjoint Y))‖ ^ 2 ≤
      32 * μ * (((2 * (2 ^ N + 2 * A) + 1) ^ 2 : ℕ) : ℝ) *
        ((I.card : ℝ) * K) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  dsimp only
  have h := projection_errors_sq_le_linear_mass D hμ
    (regularizedCutoff D hfinite I s η) (2 ^ N + 2 * A)
    (regularizedCutoff_covarianceRange S hfinite I s η N A hI hs) a b
  dsimp only at h
  apply h.trans
  have hm := norm_regularizedCutoff_sq_le S hfinite I s η hη hsum K hK
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left hm (by positivity)


end

end SquareIce.Analysis.O2RegularizedCutoff
