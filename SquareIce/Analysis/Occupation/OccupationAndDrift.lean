import SquareIce.Analysis.Occupation.OccupationEstimate
import SquareIce.Analysis.Occupation.OccupationSimultaneous
import SquareIce.Analysis.Drift.DriftEstimate

/-! # Common parameters for Propositions 6.9 and 6.13 and Lemma 6.14 -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Filter MeasureTheory Set
open scoped ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- We fix the cutoff in Proposition 6.9 before choosing the occupation
exponents. Both bounds hold on the same sequence of independent grid offsets. -/
def PlanarOccupationAndDrift (D : StationaryModel) : Prop :=
  ∃ x : ℕ, 1 ≤ x ∧ ∃ C₀ a α : ℝ, 1 ≤ C₀ ∧ 0 < a ∧ 0 < α ∧
    (∃ M ≥ (1 : ℝ), PlanarRateOne D x M C₀ a) ∧
    (∃ β C K : ℝ, 0 < β ∧ 1 ≤ C ∧ 0 < K ∧ PlanarOccupationParameters D β x C C₀ a K) ∧
    (∀ A : ℝ, 0 < A → Summable (fun n => occupationScale D A n ^ (-12 : ℝ))) ∧
    ∀ γ : ℝ, 0 < γ → γ < min α 1 →
      PlanarOccupationEstimate D x C₀ a γ ∧ PlanarDriftEstimate D x C₀ γ

theorem planar_occupation_and_drift {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model) :
    PlanarOccupationAndDrift plane.model := by
  obtain ⟨x, _, hx, C, C₀, a, K, hC, hC₀, ha, hK, hrate, h⟩ :=
    exists_planar_occupation_parameters plane S hS P hmix
  refine ⟨x, hx, C₀, a, hmix.choose, hC₀, ha, hmix.choose_spec.1, hrate,
    ⟨S.beta, C, K, S.beta_pos, hC, hK, h⟩,
    fun _ hA => summable_occupationScale_neg_twelve plane S hS P hmix hA, ?_⟩
  intro γ hγ hγ'
  obtain ⟨hα, h₁⟩ := lt_min_iff.mp hγ'
  exact ⟨planar_occupation_estimate hmix hC h hγ h₁ hα,
    planar_drift_estimate plane S hS ha hK h hγ h₁⟩

end
end SquareIce.FiniteCell.ShortInterval
