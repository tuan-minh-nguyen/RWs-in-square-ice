import SquareIce.Analysis.PlanarDyadicTransfer
import SquareIce.Analysis.PlanarCovariance
import SquareIce.Probability.QuenchedJ1Annealing

/-! # Returning to the arrow environment in Theorem 1.1

We project the dyadic convergence off the two auxiliary coordinates.
The law of the scaled walk only depends on the arrows. We integrate the
quenched convergence and combine both path limits with Corollary 1.2.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

open MeasureTheory Filter
open scoped NNReal
open SquareIce.CellGrid SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.TorusLimit SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.FullPlaneWalk QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

theorem qip_of_ae_dyadic {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    (T₀ : ℝ) (M : StandardPlanarBrownianModel) (U : ℕ → Rect)
    (hd : ∀ᵐ w ∂commonLaw plane.model U, ∀ H : ℝ≥0, TendstoInDistribution
      (fun (n : ℕ) z => scaledSquareIcePath H (2^n) (planarSpatialScale plane.model T₀ (2^n)) 0 z)
      atTop (M.path H) (fun _ => independentQuenchedLaw w.1.1 0) M.P) :
    qip plane.model (planarAmplitude plane.model T₀) := by
  have hq : ∀ᵐ ω ∂plane.model.π,
      QuenchedLocalJ1Convergence plane.model (planarAmplitude plane.model T₀) M ω 0 := by
    unfold commonLaw at hd
    filter_upwards [Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hd)] with ω hω
    obtain ⟨_, hτ⟩ := hω.exists
    obtain ⟨_, hθ⟩ := hτ.exists
    exact quenchedLocalJ1_of_dyadic plane S hS P hmix T₀ M ω 0 hθ
  exact ⟨M, hq, annealedLocalJ1Convergence_of_ae_quenched plane.model _ M
    (fun H T => stronglyMeasurable_scaledSquareIcePath H T _ 0) hq,
    planar_normalized_identity_covariance plane S hS P hmix T₀⟩

end SquareIce.FiniteCell.ShortInterval
