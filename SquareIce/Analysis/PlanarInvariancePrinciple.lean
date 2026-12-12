import SquareIce.Analysis.PlanarCorrectorRemoval
import SquareIce.Analysis.PlanarMartingaleFCLT
import SquareIce.Analysis.PlanarScaledMartingale
import SquareIce.Analysis.PlanarPredictable
import SquareIce.Analysis.PlanarOccupationAndDrift

/-! # The quenched invariance principle on the limiting plane -/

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

include S hS P hmix

/-- The application of Whitt's Theorem 2.1(ii) is on the original clock
and choice space for each fixed augmented environment. Both components and
all four compensated products are martingales for the same filtration. -/
theorem ae_compensated_brownian_limit {C C₀ a K γ A δ : ℝ} {x : ℕ}
    (hC : 1 ≤ C) (hparam : PlanarOccupationParameters plane.model S.beta x C C₀ a K)
    (hocc : PlanarOccupationEstimate plane.model x C₀ a γ)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hA : 100 < γ * (A - x))
    (hδ : 0 < δ) (hδa : δ < a) (hδ' : δ < 1 / 8) (T₀ : ℝ)
    (M : StandardPlanarBrownianModel) (whitt : WhittPlanarFCLT M) :
    let D := plane.model
    ∀ᵐ w ∂commonLaw D (occupationCells D A), ∀ H : ℝ≥0,
      TendstoInDistribution (dyadicCompensatedPath D x C₀ A T₀ w H)
        atTop (M.path H) (fun _ => independentQuenchedLaw w.1.1 0) M.P := by
  intro D
  filter_upwards [ae_dyadicCovariation_convergence plane S hS P hmix hC hparam hocc
    hγ hγ₁ hA hδ hδa hδ' T₀, ae_dyadic_jump_limit_all plane S hS P hmix hC hparam
      hγ hγ₁ hA hδ hδa hδ' T₀] with w hB hJ
  intro H
  have hj := dyadicCovariation_jump_condition D x C₀ A T₀ w
  refine whitt (independentQuenchedLaw w.1.1 0) dyadicFiltration
    (dyadicMartingale D x C₀ A T₀ w) (dyadicCovariation D x C₀ A T₀ w)
    (dyadicMartingale_zero D x C₀ A T₀ w) (dyadicMartingale_cadlag D x C₀ A T₀ w)
    (martingale_dyadicMartingale D x C₀ A T₀ w) (memLp_dyadicMartingale D x C₀ A T₀ w)
    ?_ hj.1 hj.2 hB hJ H (dyadicCompensatedPath D x C₀ A T₀ w H) ?_ ?_
  · intro n i j
    have hc := continuous_dyadicCovariation D x C₀ A T₀ w n i j
    exact ⟨integrable_dyadicCovariation D x C₀ A T₀ w n i j,
      isStronglyPredictable_of_continuous (stronglyAdapted_dyadicCovariation D x C₀ A T₀ w n i j) hc,
      variation_dyadicCovariation D x C₀ A T₀ w n i j, hc,
      dyadicCovariation_zero D x C₀ A T₀ w n i j,
      martingale_dyadicMartingale_mul_sub D x C₀ A T₀ w n i j⟩
  · intro n z t
    exact scaledCompensatedPath_apply (occupationCells D A) n (occupationCutoff D x C₀ A n)
      (occupationScale D A n) (planarSpatialScale D T₀ (2 ^ n)) w H z t
  · intro n
    exact stronglyMeasurable_scaledCompensatedPath (occupationCells D A) n
      (occupationCutoff D x C₀ A n) (occupationScale D A n)
      (planarSpatialScale D T₀ (2 ^ n)) w H

/-- We choose the exponents in Section 6 once, for the drift, jumps,
quadratic covariations and spatial corrector. -/
theorem planar_invariance_principle (M : StandardPlanarBrownianModel)
    (whitt : WhittPlanarFCLT M) (T₀ : ℝ) :
    qip plane.model (planarAmplitude plane.model T₀) := by
  obtain ⟨x, _, _, C, C₀, a, K, hC, _, ha, hK, _, hparam⟩ :=
    exists_planar_occupation_parameters plane S hS P hmix
  obtain ⟨γ, hγ, hγ'⟩ := exists_between (lt_min hmix.choose_spec.1 zero_lt_one)
  obtain ⟨hγα,hγ₁⟩ := lt_min_iff.mp hγ'
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min ha (by norm_num : (0:ℝ) < 1/8))
  obtain ⟨hδa,hδ₁⟩ := lt_min_iff.mp hδ'
  let A := (x:ℝ) + 101/γ
  have hA : 100 < γ * (A - x) := by
    rw [show A - x = 101/γ by unfold A; ring, mul_div_cancel₀ _ hγ.ne']
    norm_num
  have hocc : PlanarOccupationEstimate plane.model x C₀ a γ :=
    planar_occupation_estimate hmix hC hparam hγ hγ₁ hγα
  have hd : PlanarDriftEstimate plane.model x C₀ γ :=
    planar_drift_estimate plane S hS ha hK hparam hγ hγ₁
  exact qip_of_compensated_limit plane S hS P hmix hC hK hparam hocc hd hγ hγ₁ hA
    hδ hδa hδ₁ T₀ M (ae_compensated_brownian_limit plane S hS P hmix hC hparam hocc
      hγ hγ₁ hA hδ hδa hδ₁ T₀ M whitt)

end
end SquareIce.FiniteCell.ShortInterval
