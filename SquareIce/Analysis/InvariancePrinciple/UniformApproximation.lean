import SquareIce.Analysis.Drift.DriftQuenched
import SquareIce.Analysis.Martingale.CompensatedMaximum

/-! # Uniform approximation of the original walk by its compensated sum -/

set_option autoImplicit false
set_option maxHeartbeats 600000

open Filter MeasureTheory Set
open scoped NNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.TorusLimit SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    {C C₀ a K γ A δ : ℝ} {x : ℕ}
    (hC : 1 ≤ C) (hK : 0 < K)
    (hparam : PlanarOccupationParameters plane.model S.beta x C C₀ a K)
    (hocc : PlanarOccupationEstimate plane.model x C₀ a γ)
    (hd : PlanarDriftEstimate plane.model x C₀ γ)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hA : 100 < γ * (A - x))
    (hδ : 0 < δ) (hδa : δ < a) (hδ' : δ < 1 / 8)

include S hS P hmix hC hK hparam hocc hd hγ hγ₁ hA hδ hδa hδ'

/-- Uniform approximation in quenched probability on every compact interval.
We control the maximum of the compensated walk directly, before invoking
any functional limit theorem. -/
theorem ae_planar_uniform_approximation (T₀ : ℝ) :
    let D := plane.model
    let U := occupationCells D A
    let b (n : ℕ) := planarSpatialScale D T₀ (2 ^ n)
    ∀ᵐ w ∂commonLaw D U,
      let μ := independentQuenchedLaw w.1.1 0
      let M n := commonVectorCompensatedSum U n (occupationCutoff D x C₀ A n) (occupationScale D A n) w
      ∀ H ε : ℝ, 0 < ε → Tendsto (fun n => μ.real
        {z | ∃ t ∈ Icc 0 (H*2^n), ε*b n < ‖euclideanEmbed (commonWalkPosition t z) - M n t z‖})
          atTop (𝓝 0) := by
  intro D U b
  filter_upwards [ae_planar_remove_corrector plane S hS P hmix hparam hγ hγ₁ hA hδ hδa hδ' T₀,
    ae_planar_compensated_maximum plane S hS P hmix hC hparam hocc hγ hγ₁ hA hδ hδa hδ' T₀,
    ae_summable_planar_drift plane S hS P hmix hC hK hparam hocc hd hγ hγ₁ hA hδ hδa hδ' T₀]
    with w hr hm hd'
  intro μ M H ε hε
  obtain ⟨m,h⟩ := exists_nat_gt (max H 0)
  obtain ⟨hmH,hm₀⟩ := max_lt_iff.mp h
  have hp : 0 < m := by exact_mod_cast hm₀
  let L (n : ℕ) : ℝ≥0 := ⟨(m:ℝ)*2^n, by positivity⟩
  have ht := hr L (hm m hp) (fun η hη => (hd' m η hm₀ hη).tendsto_atTop_zero) ε hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_) ht
  rintro z ⟨t, ht, hx⟩
  exact ⟨t, ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_right hmH.le (by positivity))⟩, hx⟩

end
end SquareIce.FiniteCell.ShortInterval
