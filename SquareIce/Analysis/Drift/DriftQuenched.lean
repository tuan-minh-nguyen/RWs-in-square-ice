import SquareIce.Analysis.Drift.DriftSummability
import SquareIce.Analysis.InvariancePrinciple.CorrectorComparison
import SquareIce.Analysis.Martingale.BracketQuenched

/-! # Quenched summability of the integrated drift -/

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

/-- Estimate (qerrsum) in the Euclidean norm on the common probability space. -/
theorem summable_planar_vector_drift {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (T₀ : ℝ) :
    let D := plane.model
    let U := occupationCells D A
    Summable (fun n : ℕ =>
      let T := (2:ℝ)^n
      let V := commonVectorDrift U n (occupationCutoff D x C₀ A n) (occupationScale D A n)
      (commonQuenchedLaw D U 0).real {q | ∃ t ∈ Icc 0 (m*T),
        ε * planarSpatialScale D T₀ T < ‖V q.1 t q.2‖}) := by
  intro D U
  have hs := summable_planar_drift plane S hS P hmix hC hK hparam hocc hd
    hγ hγ₁ hA hδ hδa hδ' hm (show 0 < ε/2 by positivity) T₀
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ ((hs 0).add (hs 1))
  intro n
  let T := (2:ℝ)^n
  let b := planarSpatialScale D T₀ T
  let V := commonVectorDrift U n (occupationCutoff D x C₀ A n) (occupationScale D A n)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  rintro q ⟨t, ht, hx⟩
  let w := V q.1 t q.2
  by_cases h : ε/2*b < |w.fst|
  · exact Or.inl ⟨t, ht, h⟩
  refine Or.inr ⟨t, ht, ?_⟩
  change ε/2*b < |w.snd|
  by_contra! h'
  apply hx.not_ge
  change ‖w‖ ≤ ε * b
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
    Real.norm_eq_abs, Real.norm_eq_abs]
  refine (add_le_add (pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt h) 2)
    (pow_le_pow_left₀ (abs_nonneg _) h' 2)).trans ?_
  nlinarith only [sq_nonneg (ε*b)]

/-- We take one exceptional set for all positive horizons and tolerances. -/
theorem ae_summable_planar_drift (T₀ : ℝ) :
    let D := plane.model
    let U := occupationCells D A
    ∀ᵐ w ∂commonLaw D U, ∀ m ε : ℝ, 0 < m → 0 < ε →
      Summable (fun n : ℕ =>
        let T := (2:ℝ)^n
        let V := commonVectorDrift U n (occupationCutoff D x C₀ A n) (occupationScale D A n)
        (independentQuenchedLaw w.1.1 0).real {z | ∃ t ∈ Icc 0 (m*T),
          ε * planarSpatialScale D T₀ T < ‖V w t z‖}) := by
  intro D U
  have hs (j k : ℕ) := ae_summable_commonQuenchedLaw
    (summable_planar_vector_drift plane S hS P hmix hC hK hparam hocc hd hγ hγ₁ hA hδ hδa hδ'
      (show 0 < (j:ℝ)+1 by positivity) (show 0 < 1/((k:ℝ)+1) by positivity) T₀)
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hs j)] with w hw
  intro m ε _ hε
  obtain ⟨j, hj⟩ := exists_nat_gt m
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ (hw j k)
  intro n
  have hb : 0 ≤ planarSpatialScale D T₀ (2 ^ n) := Real.sqrt_nonneg _
  refine measureReal_mono ?_
  rintro z ⟨t, ht, hx⟩
  exact ⟨t, ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_right
    (show m ≤ (j:ℝ)+1 by linarith only [hj]) (by positivity))⟩,
    (mul_le_mul_of_nonneg_right hk.le hb).trans_lt hx⟩

end
end SquareIce.FiniteCell.ShortInterval
